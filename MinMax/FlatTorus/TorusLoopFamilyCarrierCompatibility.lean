import MinMax.FlatTorus.TorusCountableCarrierParity
import MinMax.FlatTorus.TorusLoopFamilyAmbientSum
import MinMax.FlatTorus.TorusSimplePathCarrierCompatibility

/-! # Compatibility of countable loop sums with rectifiable carrier classes -/

namespace MinMax.FlatTorus.SupportedLoopFamily

open Function MeasureTheory Set
open scoped ENNReal

variable {basis : LatticeBasis} {H : Set (Torus basis)}

attribute [local instance] torusAmbientPolyhedralFlatGroup

/-- The Hausdorff length of a component trace equals the component's length. -/
theorem hausdorffMeasure_range_loop_eq_length (D : SupportedLoopFamily H) (j : D.Index) :
    (μH[1] : Measure (Torus basis)) (range (D.loop j)) = ENNReal.ofReal (D.length j) := by
  rw [← Measure.restrict_apply_univ, ← variation_torusPathVectorMeasure_eq_hausdorffMeasure
    (D.initialLift j) (D.loop j) (D.initialLift_coe j) (D.lipschitz j) (D.simple j)]
  change (D.loopMeasure j).variation univ = ENNReal.ofReal (D.length j)
  calc
    (D.loopMeasure j).variation univ = ENNReal.ofReal ((D.loopMeasure j).variation univ).toReal :=
      (ENNReal.ofReal_toReal (D.variation_loopMeasure_lt_top j).ne).symm
    _ = _ := congrArg (ENNReal.ofReal ∘ ENNReal.toReal) (D.variation_loopMeasure_univ j)

/-- The existing ambient sum of a loop family agrees with a rectifiable
carrier class supported in the union of its component traces. -/
theorem exists_rectifiableCarrierClass_ambientLoopSum (D : SupportedLoopFamily H) :
    ∃ S : Set (Torus basis), MeasurableSet S ∧ S ⊆ (⋃ j, range (D.loop j)) ∧
      (μH[1] : Measure (Torus basis)) S < ∞ ∧ HasTorusRectifiableCarrierClass S D.ambientLoopSum ∧
      (Pairwise (AEDisjoint (μH[1] : Measure (Torus basis)) on fun j => range (D.loop j)) →
        S =ᵐ[(μH[1] : Measure (Torus basis))] ⋃ j, range (D.loop j)) ∧
      (∀ p, {j | p ∈ range (D.loop j)}.Finite → (p ∈ S ↔ Odd {j | p ∈ range (D.loop j)}.ncard)) := by
  let S (j : D.Index) := range (D.loop j)
  let z (j : D.Index) := torusArcGeneratedInAmbientCompletion basis (D.loopArcChain j)
  have hMeas (j : D.Index) : MeasurableSet (S j) := (isCompact_range (D.loop j).continuous).isClosed.measurableSet
  have hClass (j : D.Index) : HasTorusRectifiableCarrierClass (S j) (z j) :=
    hasTorusRectifiableCarrierClass_of_simple_torusPath (D.initialLift j) (D.loop j) (D.initialLift_coe j)
      (D.lipschitz j) (D.simple j) (D.loopArcChain j) rfl
  have hLength : (∑' j, (μH[1] : Measure (Torus basis)) (S j)) < ∞ := by
    simp_rw [S, D.hausdorffMeasure_range_loop_eq_length]
    rw [← ENNReal.ofReal_tsum_of_nonneg D.length_nonneg D.summableLength]
    exact ENNReal.ofReal_lt_top
  exact exists_rectifiableCarrierClass_of_countable_sum S hMeas z hClass hLength

/-- For a loop family with pairwise length-null overlap, the flat sum is
represented by the union of its traces. -/
theorem rectifiableCarrierClass_iUnion_of_pairwise (D : SupportedLoopFamily H)
    (hDis : Pairwise (AEDisjoint (μH[1] : Measure (Torus basis)) on fun j => range (D.loop j))) :
    HasTorusRectifiableCarrierClass (⋃ j, range (D.loop j)) D.ambientLoopSum := by
  obtain ⟨_, _, _, _, hClass, hEq, _⟩ := D.exists_rectifiableCarrierClass_ambientLoopSum
  exact hClass.of_ae_eq (MeasurableSet.iUnion fun j =>
    (isCompact_range (D.loop j).continuous).isClosed.measurableSet) (hEq hDis)

end MinMax.FlatTorus.SupportedLoopFamily
