import MinMax.FlatTorus.PlanarMetricAreaCurrent
import MinMax.FlatTorus.AffineAreaTrace
import Mathlib.Analysis.Calculus.Deriv.Slope

/-! # Degenerate directions in Lipschitz coordinate pullbacks -/

namespace MinMax.MetricCurrent

open Filter FlatTorus Function
open scoped NNReal

/-- If a Lipschitz coordinate is differentiable after precomposition, its
directional derivative is controlled by the derivative of the inner map.
The outer coordinate itself may fail to be differentiable at the image. -/
theorem norm_fderiv_lipschitz_comp_apply_le
    (φ : Plane → Plane) (π : LipschitzTest Plane) {x : Plane}
    (hφ : DifferentiableAt ℝ φ x) (hπ : DifferentiableAt ℝ (π ∘ φ) x) (v : Plane) :
    ‖fderiv ℝ (π ∘ φ) x v‖ ≤ (π.lipschitzConstant : ℝ) * ‖fderiv ℝ φ x v‖ := by
  let line (t : ℝ) := x + t • v
  have hLine : HasDerivAt line v 0 := by
    simpa only [line, id, one_smul] using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add x
  have hBase : x = line 0 := by simp [line]
  have hInner := hφ.hasFDerivAt.comp_hasDerivAt_of_eq 0 hLine hBase
  have hOuter := hπ.hasFDerivAt.comp_hasDerivAt_of_eq 0 hLine hBase
  apply le_of_tendsto_of_tendsto hOuter.tendsto_slope_zero.norm
    (tendsto_const_nhds.mul hInner.tendsto_slope_zero.norm)
  filter_upwards [] with t
  simp only [zero_add, Function.comp_apply, norm_smul]
  rw [mul_left_comm (π.lipschitzConstant : ℝ)]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  simpa only [dist_eq_norm] using π.lipschitzWith.dist_le_mul (φ (line t)) (φ (line 0))

private theorem planeCovector_eval (L : Plane →L[ℝ] ℝ) (v : Plane) :
    L v = v 0 * L (coordinateVector 0) + v 1 * L (coordinateVector 1) := by
  have hBasis : v 0 • coordinateVector 0 + v 1 • coordinateVector 1 = v := by
    ext i
    fin_cases i <;> simp [coordinateVector]
  exact (congrArg L hBasis.symm).trans (by simp only [map_add, map_smul, smul_eq_mul])

/-- The exterior product of two covectors transforms by the determinant of
the planar linear map used to precompose them. -/
theorem planeWedge_comp_eq_det_mul (α β : Plane →L[ℝ] ℝ) (L : Plane →L[ℝ] Plane) :
    planeWedge (α.comp L) (β.comp L) = L.det * planeWedge α β := by
  have hDet : parallelogramDet (L (coordinateVector 0)) (L (coordinateVector 1)) = L.det :=
    AffineTorusAction.parallelogramDet_of_linear_images L.toLinearMap
  unfold planeWedge
  simp only [ContinuousLinearMap.comp_apply]
  rw [planeCovector_eval α (L (coordinateVector 0)), planeCovector_eval β (L (coordinateVector 1)),
    planeCovector_eval α (L (coordinateVector 1)), planeCovector_eval β (L (coordinateVector 0)), ← hDet]
  simp only [parallelogramDet]
  ring

private theorem planeWedge_eq_zero_of_common_kernel (α β : Plane →L[ℝ] ℝ)
    (v : Plane) (hv : v ≠ 0) (hα : α v = 0) (hβ : β v = 0) : planeWedge α β = 0 := by
  rw [planeCovector_eval] at hα hβ
  by_cases h0 : v 0 = 0
  · have h1 : v 1 ≠ 0 := by
      intro h
      apply hv
      ext i
      fin_cases i
      · exact h0
      · exact h
    rw [h0, zero_mul, zero_add] at hα hβ
    simp only [planeWedge, (mul_eq_zero.mp hα).resolve_left h1, (mul_eq_zero.mp hβ).resolve_left h1,
      mul_zero, zero_mul, sub_self]
  · have hProd : v 0 * planeWedge α β = 0 := by
      unfold planeWedge
      linear_combination (β (coordinateVector 1)) * hα - (α (coordinateVector 1)) * hβ
    exact (mul_eq_zero.mp hProd).resolve_left h0

/-- Degenerate differentials of the planar map contribute no area to the
pullback of two Lipschitz coordinates. -/
theorem planeWedge_fderiv_lipschitz_comp_eq_zero_of_det_eq_zero
    (φ : Plane → Plane) (π ρ : LipschitzTest Plane) {x : Plane}
    (hφ : DifferentiableAt ℝ φ x) (hDet : (fderiv ℝ φ x).det = 0) :
    planeWedge (fderiv ℝ (π ∘ φ) x) (fderiv ℝ (ρ ∘ φ) x) = 0 := by
  have hKer : LinearMap.ker (fderiv ℝ φ x).toLinearMap ≠ ⊥ :=
    LinearMap.det_eq_zero_iff_ker_ne_bot.mp hDet
  obtain ⟨v, hv, hv₀⟩ := (LinearMap.ker (fderiv ℝ φ x).toLinearMap).ne_bot_iff.mp hKer
  have hNull : fderiv ℝ φ x v = 0 := LinearMap.mem_ker.mp hv
  have hCoord (g : LipschitzTest Plane) : fderiv ℝ (g ∘ φ) x v = 0 := by
    by_cases h : DifferentiableAt ℝ (g ∘ φ) x
    · have hBound := norm_fderiv_lipschitz_comp_apply_le φ g hφ h v
      rw [hNull, norm_zero, mul_zero] at hBound
      exact norm_eq_zero.mp (le_antisymm hBound (norm_nonneg _))
    · rw [fderiv_zero_of_not_differentiableAt h, zero_apply]
  exact planeWedge_eq_zero_of_common_kernel _ _ v hv₀ (hCoord π) (hCoord ρ)

/-- The absolute planar Jacobian of a Lipschitz map is bounded by the
square of its Lipschitz constant. -/
theorem abs_det_fderiv_planar_le (φ : Plane → Plane) {K : ℝ≥0}
    (hφ : LipschitzWith K φ) (x : Plane) : |(fderiv ℝ φ x).det| ≤ (K : ℝ) ^ 2 := by
  let L := fderiv ℝ φ x
  have hDet : parallelogramDet (L (coordinateVector 0)) (L (coordinateVector 1)) = L.det :=
    AffineTorusAction.parallelogramDet_of_linear_images L.toLinearMap
  have hNorm (i : Fin 2) : ‖L (coordinateVector i)‖ ≤ (K : ℝ) := by
    have h := (L.le_opNorm (coordinateVector i)).trans
      (mul_le_mul_of_nonneg_right (norm_fderiv_le_of_lipschitz ℝ hφ) (norm_nonneg _))
    simpa [coordinateVector] using h
  change |L.det| ≤ _
  rw [← hDet, pow_two]
  exact (abs_parallelogramDet_le _ _).trans
    (mul_le_mul (hNorm 0) (hNorm 1) (norm_nonneg _) K.coe_nonneg)

end MinMax.MetricCurrent
