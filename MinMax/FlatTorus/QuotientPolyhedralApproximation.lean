import MinMax.FlatTorus.AffinePolyhedralApproximation
import MinMax.FlatTorus.QuotientFillingDescent
import MinMax.FlatTorus.QuotientIndicatorCompactness
import MinMax.FlatTorus.QuotientIndicatorFlatMetric

/-! # Polyhedral approximation of finite affine quotient fillings -/

namespace MinMax.FlatTorus

open Filter Function MeasureTheory Metric Set Topology
open scoped ENNReal NNReal

section QuotientCompleteness

variable {G : Type*} [Group G] [Finite G] {basis : LatticeBasis} [MulAction G (Torus basis)]

/-- The normalized lift metric is complete because its image in the torus
flat space is closed and the lift rescales distances by the group order. -/
theorem completeSpace_quotientLiftedIndicatorFlatMetric :
    letI := quotientLiftedIndicatorFlatMetric (G := G) (basis := basis)
    CompleteSpace (IndicatorFilling.ComplementQuotient (torusOrbitArea G basis)) := by
  let _ := quotientLiftedIndicatorFlatMetric (G := G) (basis := basis)
  let _ := torusIndicatorFlatMetric (basis := basis)
  let _ := completeSpace_torusIndicatorFlatMetric (basis := basis)
  let F := liftTorusOrbitFillingClass (G := G) (basis := basis)
  let N : ℝ≥0 := Nat.card G
  have hN : 0 < (N : ℝ) := by
    simpa only [N, NNReal.coe_natCast, Nat.cast_pos] using Nat.card_pos (α := G)
  have hD (a b : IndicatorFilling.ComplementQuotient (torusOrbitArea G basis)) :
      dist (F a) (F b) = (N : ℝ) * dist a b := by
    change torusIndicatorFlatDist (F a) (F b) = (N : ℝ) *
      (torusIndicatorFlatDist (F a) (F b) / (N : ℝ))
    rw [mul_div_cancel₀ _ hN.ne']
  have hLip : LipschitzWith N F := LipschitzWith.of_dist_le_mul fun a b => (hD a b).le
  have hAnti : AntilipschitzWith N⁻¹ F := by
    apply AntilipschitzWith.of_le_mul_dist
    intro a b
    rw [hD, NNReal.coe_inv, ← mul_assoc, inv_mul_cancel₀ hN.ne', one_mul]
  exact (hAnti.isUniformInducing hLip.uniformContinuous).completeSpace
    (isClosed_range_liftTorusOrbitFillingClass (G := G) (basis := basis)).isComplete

end QuotientCompleteness

namespace AffineTorusAction

variable {G : Type*} [Group G] [Fintype G] {basis : LatticeBasis} (A : AffineTorusAction G basis)

/-- A quotient filling can be approximated in `L¹` by fillings whose lifts
are projected polyhedral indicators, with no increase in lifted perimeter. -/
theorem exists_quotientPolyhedralFilling_approximation :
    letI := A.torusMulAction
    ∀ (f : IndicatorFilling (torusOrbitArea G basis)) {ε : ℝ}, 0 < ε →
      ∃ q : IndicatorFilling (torusOrbitArea G basis),
        (liftTorusOrbitFilling q).val ∈ torusPolyhedralDensities basis ∧
        dist f q < ε ∧ torusAreaDensityPerimeter (liftTorusOrbitFilling q).val ≤
          torusAreaDensityPerimeter (liftTorusOrbitFilling f).val := by
  let _ := A.torusMulAction
  intro f ε hε
  let F := liftTorusOrbitFilling f
  have hF (g : G) : A.transportIndicatorFilling g F = F := by
    apply Subtype.ext
    apply Lp.ext
    filter_upwards [A.ae_transportDensity g 1 F.val, A.ae_affineInvariant_liftTorusOrbitFilling g f]
      with x hx hInv
    change A.transportDensity g 1 F.val x = F.val x
    rw [hx, one_mul]
    exact hInv
  let N : ℝ := Nat.card G
  have hN : 0 < N := Nat.cast_pos.mpr (Nat.card_pos (α := G))
  obtain ⟨v, hv, hV, hClose, hPer⟩ := A.exists_invariantPolyhedralIndicator_approximation F hF (mul_pos hε hN)
  have hInv (g : G) : ∀ᵐ x ∂latticeArea basis, v.val (A.smulHomeomorph g⁻¹ x) = v.val x := by
    have hd := A.ae_transportDensity g 1 v.val
    rw [show A.transportDensity g 1 v.val = v.val from congrArg Subtype.val (hV g)] at hd
    exact hd.mono fun _ hx => by simpa only [one_mul] using hx.symm
  obtain ⟨q, hq, _⟩ := A.existsUnique_quotientFilling_of_ae_affineInvariant v hInv
  refine ⟨q, by rwa [hq], ?_, by rwa [hq]⟩
  have hClose' : dist F (liftTorusOrbitFilling q) < ε * N := by
    rw [hq, Subtype.dist_eq, dist_eq_norm]
    exact hClose
  rw [show F = liftTorusOrbitFilling f from rfl, dist_liftTorusOrbitFilling] at hClose'
  exact (mul_lt_mul_iff_of_pos_left hN).mp (by simpa only [mul_comm ε N] using hClose')

/-- The quotient classes admitting a projected polyhedral indicator lift. -/
def quotientPolyhedralClasses : letI := A.torusMulAction
    Set (IndicatorFilling.ComplementQuotient (torusOrbitArea G basis)) := by
  let _ := A.torusMulAction
  exact {c | ∃ q : IndicatorFilling (torusOrbitArea G basis),
    (liftTorusOrbitFilling q).val ∈ torusPolyhedralDensities basis ∧ IndicatorFilling.project _ q = c}

/-- The closure of each quotient polyhedral lifted-perimeter sublevel is
the corresponding full sublevel in the normalized lifted flat metric. -/
theorem closure_quotientPolyhedralClasses_liftedPerimeter_le (B : ℝ≥0∞) :
    letI := A.torusMulAction
    letI := quotientLiftedIndicatorFlatMetric (G := G) (basis := basis)
    closure {c | c ∈ A.quotientPolyhedralClasses ∧ torusIndicatorClassPerimeter (liftTorusOrbitFillingClass c) ≤ B} =
      {c | torusIndicatorClassPerimeter (liftTorusOrbitFillingClass c) ≤ B} := by
  let _ := A.torusMulAction
  let _ := quotientLiftedIndicatorFlatMetric (G := G) (basis := basis)
  have hLS := (lowerSemicontinuous_torusIndicatorClassPerimeter (basis := basis)).comp
    (isEmbedding_liftTorusOrbitFillingClass (G := G) (basis := basis)).continuous
  apply Subset.antisymm (closure_minimal (fun _ hc => hc.2) (hLS.isClosed_preimage B))
  intro c hc
  obtain ⟨f, rfl⟩ := Quotient.mk''_surjective c
  apply Metric.mem_closure_iff.mpr
  intro ε hε
  obtain ⟨q, hq, hD, hPer⟩ := A.exists_quotientPolyhedralFilling_approximation f hε
  have hP : torusAreaDensityPerimeter (liftTorusOrbitFilling f).val ≤ B := hc
  refine ⟨IndicatorFilling.project _ q, ⟨⟨q, hq, rfl⟩, hPer.trans hP⟩, ?_⟩
  have hBound := (quotientLiftedIndicatorFlatDist_comparison f q).1
  exact (hBound.trans (min_le_left _ _)).trans_lt hD

/-- Quotient filling classes are the completion of the dense subspace
whose lifts are projected polyhedral indicators. -/
noncomputable def quotientPolyhedralFlatCompletion :
    letI := A.torusMulAction
    letI := quotientLiftedIndicatorFlatMetric (G := G) (basis := basis)
    AbstractCompletion A.quotientPolyhedralClasses := by
  let _ := A.torusMulAction
  let _ := quotientLiftedIndicatorFlatMetric (G := G) (basis := basis)
  have hClosure : closure A.quotientPolyhedralClasses = univ := by
    simpa only [le_top, and_true, ofPred_mem_eq, ofPred_true] using A.closure_quotientPolyhedralClasses_liftedPerimeter_le ∞
  have hDense : Dense A.quotientPolyhedralClasses := dense_iff_closure_eq.mpr hClosure
  exact ⟨IndicatorFilling.ComplementQuotient (torusOrbitArea G basis), Subtype.val,
    inferInstance, completeSpace_quotientLiftedIndicatorFlatMetric, inferInstance,
    isUniformEmbedding_subtype_val.isUniformInducing,
    hDense.mono (fun x hx => ⟨⟨x, hx⟩, rfl⟩)⟩

end AffineTorusAction

end MinMax.FlatTorus
