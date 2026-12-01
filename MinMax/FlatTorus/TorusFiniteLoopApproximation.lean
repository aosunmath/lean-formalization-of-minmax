import MinMax.FlatTorus.LoopFamilyFilling
import MinMax.FlatTorus.Systole
import MinMax.FlatTorus.TorusLatticeReference

/-!
# Finite truncations of summable torus loop families

The positive systole bounds the length of each loop of nonzero winding.
Consequently a finite truncation can retain every nonzero winding while
leaving arbitrarily little length in the omitted loops.
-/

namespace MinMax.FlatTorus.SupportedLoopFamily

open Filter MeasureTheory Set Topology
open scoped ENNReal

variable {basis : LatticeBasis} {H : Set (Torus basis)}

/-- Retain exactly the loops in a finite index set. -/
def finiteSubfamily (D : SupportedLoopFamily H) (s : Finset D.Index) : SupportedLoopFamily H where
  Index := {j : D.Index // j ∈ s}
  countable := inferInstance
  base j := D.base j
  loop j := D.loop j
  lipschitzBound j := D.lipschitzBound j
  lipschitz j := D.lipschitz j
  simple j := D.simple j
  supported j := D.supported j
  summableLength := D.summableLength.subtype _

private theorem finset_sum_loopMeasure_apply (D : SupportedLoopFamily H) (s : Finset D.Index)
    (E : Set (Torus basis)) :
    (∑ j ∈ s, D.loopMeasure j) E = ∑ j ∈ s, D.loopMeasure j E := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert j s hj ih => simp [Finset.sum_insert hj, add_apply, ih]

theorem finiteSubfamily_represents (D : SupportedLoopFamily H) (s : Finset D.Index) :
    (D.finiteSubfamily s).Represents (∑ j ∈ s, D.loopMeasure j) := by
  classical
  intro E _
  change HasSum (fun j : {j : D.Index // j ∈ s} => D.loopMeasure j E)
    ((∑ j ∈ s, D.loopMeasure j) E)
  rw [D.finset_sum_loopMeasure_apply]
  exact s.hasSum _

theorem isFiniteMeasure_finset_sum_loopMeasure_variation (D : SupportedLoopFamily H) (s : Finset D.Index) :
    IsFiniteMeasure (∑ j ∈ s, D.loopMeasure j).variation := by
  classical
  have h := SupportedLoopFamily.variation_le_sum_of_represents (D.finiteSubfamily_represents s) univ
  refine ⟨h.trans_lt ?_⟩
  change Measure.sum (fun j : {j : D.Index // j ∈ s} => (D.loopMeasure j).variation) univ < ∞
  rw [Measure.sum_apply _ MeasurableSet.univ, tsum_fintype]
  exact ENNReal.sum_lt_top.2 fun j _ => D.variation_loopMeasure_lt_top j

theorem loopMeasure_univ_mem_lattice (D : SupportedLoopFamily H) (j : D.Index) :
    D.loopMeasure j univ ∈ lattice basis := by
  unfold loopMeasure
  rw [torusPathVectorMeasure_univ _ _ _ (D.lipschitz j)]
  change liftTorusPath basis (D.initialLift j) (D.loop j) (D.initialLift_coe j) 1 -
    D.initialLift j ∈ (lattice basis).toAddSubgroup
  apply (QuotientAddGroup.eq_zero_iff _).mp
  rw [QuotientAddGroup.mk_sub, coe_liftTorusPath_one, D.initialLift_coe, sub_self]

theorem finite_nonzeroLoopWinding (D : SupportedLoopFamily H) :
    {j | D.loopMeasure j univ ≠ 0}.Finite := by
  obtain ⟨z, hz, hS⟩ := exists_latticeSystole_eq basis
  have hPos : 0 < ‖(z : Plane)‖ := norm_pos_iff.mpr (fun h => hz (Subtype.ext h))
  have hSmall : ∀ᶠ j in cofinite, D.length j < ‖(z : Plane)‖ :=
    D.summableLength.tendsto_cofinite_zero.eventually_lt_const hPos
  apply (eventually_cofinite.mp hSmall).subset
  intro j hj
  change D.loopMeasure j univ ≠ 0 at hj
  let w : lattice basis := ⟨D.loopMeasure j univ, D.loopMeasure_univ_mem_lattice j⟩
  have hw : w ≠ 0 := fun he => hj (congrArg Subtype.val he)
  have hWeight : ENNReal.ofReal ‖(w : Plane)‖ ≤ (D.loopMeasure j).variation univ := by
    rw [ofReal_norm]
    exact (D.loopMeasure j).enorm_measure_le_variation univ
  have h := (latticeSystole_le_norm hw).trans hWeight
  rw [hS, D.variation_loopMeasure_univ] at h
  have hTop : eVariationOn (D.loop j) univ ≠ ∞ := by
    rw [← D.variation_loopMeasure_univ]
    exact (D.variation_loopMeasure_lt_top j).ne
  exact not_lt_of_ge (by
    simpa only [ENNReal.toReal_ofReal (norm_nonneg _), length] using ENNReal.toReal_mono hTop h)

/-- A finite subfamily contains all nonzero winding components and
omits less length than any prescribed positive tolerance. -/
theorem exists_finite_truncation_with_winding (D : SupportedLoopFamily H)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ s : Finset D.Index, (∀ j, D.loopMeasure j univ ≠ 0 → j ∈ s) ∧
      D.totalLength - ∑ j ∈ s, D.length j < ε := by
  classical
  let s₀ := D.finite_nonzeroLoopWinding.toFinset
  have hSum : Tendsto (fun s : Finset D.Index => ∑ j ∈ s, D.length j) atTop
      (𝓝 D.totalLength) := D.summableLength.hasSum
  have hNear := hSum.eventually_const_lt (sub_lt_self D.totalLength hε)
  obtain ⟨s, hSub, hs⟩ := ((eventually_ge_atTop s₀).and hNear).exists
  refine ⟨s, fun j hj => hSub (D.finite_nonzeroLoopWinding.mem_toFinset.mpr hj), ?_⟩
  linarith only [hs]

/-- A finite subfamily approximates the represented measure in total
variation and preserves its total winding exactly. -/
theorem exists_finite_truncation_variation_lt {D : SupportedLoopFamily H}
    {U : VectorMeasure (Torus basis) Plane} (hD : D.Represents U) {ε : ℝ} (hε : 0 < ε) :
    ∃ s : Finset D.Index, (∑ j ∈ s, D.loopMeasure j) univ = U univ ∧
      (U - ∑ j ∈ s, D.loopMeasure j).variation univ < ENNReal.ofReal ε := by
  classical
  obtain ⟨s, hWinding, hLength⟩ := D.exists_finite_truncation_with_winding hε
  let R := U - ∑ j ∈ s, D.loopMeasure j
  have hRest (E : Set (Torus basis)) (hE : MeasurableSet E) :
      HasSum (fun j : {j // j ∉ s} => D.loopMeasure j E) (R E) := by
    change HasSum _ ((U - ∑ j ∈ s, D.loopMeasure j) E)
    rw [sub_apply, D.finset_sum_loopMeasure_apply]
    exact s.hasSum_iff_compl.mp (hD E hE)
  have hVar := variation_le_sum_of_vectorMeasure_hasSum
    (fun j : {j // j ∉ s} => D.loopMeasure j) R hRest
  have hTail : (∑' j : {j // j ∉ s}, D.length j) < ε := by
    have h := D.summableLength.sum_add_tsum_subtype_compl s
    change (∑ j ∈ s, D.length j) + (∑' j : {j // j ∉ s}, D.length j) = D.totalLength at h
    linarith only [h, hLength]
  have hVarTail : Measure.sum (fun j : {j // j ∉ s} => (D.loopMeasure j).variation) univ =
      ENNReal.ofReal (∑' j : {j // j ∉ s}, D.length j) := by
    have hSummable : Summable (fun j : {j // j ∉ s} => D.length j) :=
      D.summableLength.subtype _
    rw [Measure.sum_apply _ MeasurableSet.univ, ENNReal.ofReal_tsum_of_nonneg
      (fun j : {j // j ∉ s} => D.length_nonneg j) hSummable]
    apply tsum_congr
    intro j
    rw [length, ← D.variation_loopMeasure_univ]
    exact (ENNReal.ofReal_toReal (D.variation_loopMeasure_lt_top j).ne).symm
  refine ⟨s, ?_, (hVar univ).trans_lt ?_⟩
  · rw [D.finset_sum_loopMeasure_apply]
    exact (hasSum_sum_of_ne_finset_zero (fun j hj => by
      by_contra hn
      exact hj (hWinding j hn))).unique (hD univ MeasurableSet.univ)
  · rw [hVarTail]
    exact (ENNReal.ofReal_lt_ofReal_iff hε).mpr hTail

/-- The total length of a finite subfamily is its finite sum of lengths. -/
theorem finiteSubfamily_totalLength (D : SupportedLoopFamily H) (s : Finset D.Index) :
    (D.finiteSubfamily s).totalLength = ∑ j ∈ s, D.length j := by
  change (∑' j : {j : D.Index // j ∈ s}, D.length j) = ∑ j ∈ s, D.length j
  exact s.tsum_subtype _

set_option maxHeartbeats 1300000 in
/-- Once a truncation retains every loop of nonzero winding, its omitted
loops bound an integer density with a quadratic bound in the omitted length. -/
theorem exists_tail_integerDensity {D : SupportedLoopFamily H}
    {U : VectorMeasure (Torus basis) Plane} (hD : D.Represents U) (s : Finset D.Index)
    (hs : ∀ j, D.loopMeasure j univ ≠ 0 → j ∈ s) :
    ∃ u : Lp ℝ 1 (latticeArea basis), (∀ᵐ q ∂latticeArea basis, ∃ k : ℤ, u q = k) ∧
      ‖u‖ ≤ (D.totalLength - ∑ j ∈ s, D.length j)^2 / (4 * Real.pi) ∧
      ∀ (ω : ContinuousOneForm basis) (hω : ContDiff ℝ 1 (fun p : Plane => ω (p : Torus basis))),
        areaDensityBoundary ω hω u = vectorMeasureOneFormEval (U - ∑ j ∈ s, D.loopMeasure j) ω := by
  classical
  let E : SupportedLoopFamily H := {
    Index := {j : D.Index // j ∉ s}
    countable := inferInstance
    base := fun j => D.base j
    loop := fun j => D.loop j
    lipschitzBound := fun j => D.lipschitzBound j
    lipschitz := fun j => D.lipschitz j
    simple := fun j => D.simple j
    supported := fun j => D.supported j
    summableLength := D.summableLength.subtype _ }
  have hMeasure (j : E.Index) : E.loopMeasure j = D.loopMeasure j := by
    apply torusPathVectorMeasure_eq_of_same_source
  have hRest : E.Represents (U - ∑ j ∈ s, D.loopMeasure j) := by
    intro B hB
    simp only [hMeasure, sub_apply, D.finset_sum_loopMeasure_apply]
    exact s.hasSum_iff_compl.mp (hD B hB)
  have hClosed (j : E.Index) :
      liftTorusPath basis (E.initialLift j) (E.loop j) (E.initialLift_coe j) 0 =
      liftTorusPath basis (E.initialLift j) (E.loop j) (E.initialLift_coe j) 1 := by
    have hw : E.loopMeasure j univ = 0 := by
      rw [hMeasure]
      by_contra h
      exact j.property (hs j h)
    unfold loopMeasure at hw
    rw [torusPathVectorMeasure_univ _ _ _ (E.lipschitz j)] at hw
    rw [liftTorusPath_zero]
    exact (sub_eq_zero.mp hw).symm
  let v (j : E.Index) := projectedLoopFilling (E.initialLift j) (E.loop j) (E.initialLift_coe j)
    (E.lipschitz j) (hClosed j)
  have hSpec (j : E.Index) := projectedLoopFilling_spec (E.initialLift j) (E.loop j)
    (E.initialLift_coe j) (E.lipschitz j) (hClosed j)
  have hv : Summable (fun j => ‖v j‖) :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun j => (hSpec j).2.1)
      (E.summable_sq_length.div_const _)
  have hSum : HasSum v (∑' j, v j) := (Summable.of_norm hv).hasSum
  have hLength : E.totalLength = D.totalLength - ∑ j ∈ s, D.length j := by
    have h := D.summableLength.sum_add_tsum_subtype_compl s
    change (∑ j ∈ s, D.length j) + E.totalLength = D.totalLength at h
    linarith only [h]
  refine ⟨∑' j, v j, ae_integer_of_hasSum_L1 (fun j => (hSpec j).1) hSum, ?_, ?_⟩
  · rw [← hLength]
    exact E.norm_tsum_le_of_component_filling_bounds _ fun j => (hSpec j).2.1
  · intro ω hω
    have hVar : Summable fun j => (E.loopMeasure j).variation.real univ := by
      simpa only [Measure.real_def, E.variation_loopMeasure_univ] using E.summableLength
    have hEval := hasSum_vectorMeasureOneFormEval E.loopMeasure _ E.variation_loopMeasure_lt_top hVar hRest
      ω.continuous.measurable ω.norm_coe_le_norm
    have hTerm (j : E.Index) : areaDensityBoundary ω hω (v j) =
        vectorMeasureOneFormEval (E.loopMeasure j) ω := by
      exact (hSpec j).2.2 ω hω
    exact (hSum.mapL (areaDensityBoundary ω hω)).unique (by simpa only [hTerm] using hEval)

end MinMax.FlatTorus.SupportedLoopFamily
