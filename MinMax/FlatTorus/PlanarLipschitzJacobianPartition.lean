import MinMax.FlatTorus.PlanarMetricAreaCurrent
import Mathlib.MeasureTheory.Function.Jacobian

/-! # Injective Borel pieces of the noncritical planar Jacobian set -/

namespace MinMax.MetricCurrent

open FlatTorus Function MeasureTheory Set
open scoped ENNReal NNReal

/-- The nonzero-Jacobian part of a measurable planar set can be partitioned
into measurable pieces on which the map is injective. -/
theorem exists_injective_borel_partition_of_nonzero_planar_jacobian
    (φ : Plane → Plane) (S : Set Plane) (hS : MeasurableSet S) :
    ∃ D : ℕ → Set Plane, (∀ n, MeasurableSet (D n)) ∧ Pairwise (Disjoint on D) ∧
      (⋃ n, D n) = S ∩ {x | (fderiv ℝ φ x).det ≠ 0} ∧ (∀ n, InjOn φ (D n)) := by
  classical
  let V := S ∩ {x | (fderiv ℝ φ x).det ≠ 0}
  have hV : MeasurableSet V := hS.inter
    (measurableSet_eq_fun (ContinuousLinearMap.continuous_det.measurable.comp
      (measurable_fderiv ℝ φ)) measurable_const).compl
  have hDerivative (x : Plane) (hx : x ∈ V) : HasFDerivWithinAt φ (fderiv ℝ φ x) V x := by
    have hDiff : DifferentiableAt ℝ φ x := by
      by_contra h
      exact hx.2 (by simp [fderiv_zero_of_not_differentiableAt h, ContinuousLinearMap.det, LinearMap.det_zero])
    exact hDiff.hasFDerivAt.hasFDerivWithinAt
  let L (A : Plane →L[ℝ] Plane) (h : A.det ≠ 0) : Plane ≃L[ℝ] Plane :=
    (LinearMap.equivOfIsUnitDet (f := A.toLinearMap) (isUnit_iff_ne_zero.mpr h)).toContinuousLinearEquiv
  have hL (A : Plane →L[ℝ] Plane) (h : A.det ≠ 0) : (L A h : Plane →L[ℝ] Plane) = A := by
    apply ContinuousLinearMap.ext
    intro x
    exact LinearMap.equivOfIsUnitDet_apply _ x
  have hNorm (A : Plane →L[ℝ] Plane) (h : A.det ≠ 0) :
      ‖((L A h).symm : Plane →L[ℝ] Plane)‖₊ ≠ 0 := by
    intro h0
    have he : ((L A h).symm : Plane →L[ℝ] Plane) = 0 := nnnorm_eq_zero.mp h0
    have hC : coordinateVector (0 : Fin 2) = 0 := (L A h).symm.injective (by
      simpa only [ContinuousLinearEquiv.coe_coe, map_zero, zero_apply] using
        congrArg (fun B : Plane →L[ℝ] Plane => B (coordinateVector 0)) he)
    have hC0 := congrArg (fun p : Plane => p (0 : Fin 2)) hC
    simp [coordinateVector] at hC0
  let ε (A : Plane →L[ℝ] Plane) : ℝ≥0 :=
    if h : A.det ≠ 0 then ‖((L A h).symm : Plane →L[ℝ] Plane)‖₊⁻¹ / 2 else 1
  have hε (A : Plane →L[ℝ] Plane) : ε A ≠ 0 := by
    by_cases h : A.det ≠ 0
    · dsimp only [ε]
      rw [dite_eq_left h]
      exact (half_pos (inv_pos.mpr (pos_iff_ne_zero.mpr (hNorm A h)))).ne'
    · dsimp only [ε]
      rw [dite_eq_right h]
      exact one_ne_zero
  obtain ⟨C, B, hCD, hCM, hCV, hApprox, hB⟩ :=
    exists_partition_approximatesLinearOn_of_hasFDerivWithinAt φ V (fderiv ℝ φ) hDerivative ε hε
  let D (n : ℕ) := V ∩ C n
  refine ⟨D, fun n => hV.inter (hCM n), hCD.mono (fun _ _ h => h.mono inter_subset_right inter_subset_right), ?_, ?_⟩
  · change (⋃ n, V ∩ C n) = V
    rw [← inter_iUnion, inter_eq_left.mpr hCV]
  · intro n
    by_cases h : V.Nonempty
    · obtain ⟨x, hx, hEq⟩ := hB h n
      have hDet : (B n).det ≠ 0 := hEq ▸ hx.2
      have hAp : ApproximatesLinearOn φ (L (B n) hDet : Plane →L[ℝ] Plane) (D n) (ε (B n)) := by
        rw [hL (B n) hDet]
        exact hApprox n
      apply hAp.injOn
      right
      dsimp only [ε]
      rw [dite_eq_left hDet]
      exact half_lt_self (inv_pos.mpr (pos_iff_ne_zero.mpr (hNorm (B n) hDet)))
    · have hEmpty : D n = ∅ := by simp [D, not_nonempty_iff_eq_empty.mp h]
      exact hEmpty.symm ▸ injOn_empty φ

end MinMax.MetricCurrent
