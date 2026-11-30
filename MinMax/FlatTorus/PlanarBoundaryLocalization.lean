import MinMax.FlatTorus.PlanarRelativeBoundaryLift

/-!
# Localizing a finite boundary in the plane

Multiplication by a smooth cutoff supported in a chart preserves
finiteness of the distributional boundary. The product rule bounds
the extra term using the density's integrability and the cutoff derivative.
-/

namespace MinMax.FlatTorus

open Filter MeasureTheory Set

/-- The exterior derivative product rule for a scalar times a planar one-form. -/
theorem planarExteriorDerivativeCoefficient_smul
    (χ : Plane → ℝ) (hχ : ContDiff ℝ 1 χ) (ω : Plane → Plane →L[ℝ] ℝ) (hω : ContDiff ℝ 1 ω)
    (x : Plane) : planarExteriorDerivativeCoefficient (fun y => χ y • ω y) x =
      χ x * planarExteriorDerivativeCoefficient ω x +
        (fderiv ℝ χ x (coordinateVector 0) * ω x (coordinateVector 1) -
          fderiv ℝ χ x (coordinateVector 1) * ω x (coordinateVector 0)) := by
  have he (v : Plane) : fderiv ℝ (fun y => χ y • ω y) x v =
      χ x • fderiv ℝ ω x v + fderiv ℝ χ x v • ω x := by
    have h := ((hχ.differentiable one_ne_zero x).hasFDerivAt.smul
      (hω.differentiable one_ne_zero x).hasFDerivAt).fderiv
    have hFun : χ • ω = (fun y => χ y • ω y) := rfl
    rw [hFun] at h
    simpa only [add_apply, ContinuousLinearMap.smulRight_apply, smul_apply] using
      congrArg (fun L : Plane →L[ℝ] Plane →L[ℝ] ℝ => L v) h
  simp only [planarExteriorDerivativeCoefficient, he, smul_apply, smul_eq_mul, add_apply]
  ring

set_option maxHeartbeats 950000 in
/-- Cutting off inside a region of bounded variation costs at most the
original test bound plus an interface term proportional to the density norm. -/
theorem exists_planarDensityBoundary_of_local_test_bound_mul_cutoff_le
    (u : Plane → ℝ) (hu : Integrable u volume) (V : Set Plane) (B : ℝ)
    (hLocal : ∀ ω : Plane → Plane →L[ℝ] ℝ, ContDiff ℝ 1 ω → HasCompactSupport ω →
      tsupport ω ⊆ V → (∀ x, ‖ω x‖ ≤ 1) → |∫ x, u x * planarExteriorDerivativeCoefficient ω x| ≤ B)
    (χ : Plane → ℝ) (hχ : ContDiff ℝ 1 χ)
    (hχSupport : tsupport χ ⊆ V) (hχNorm : ∀ x, |χ x| ≤ 1)
    (L : ℝ) (hL : ∀ x, ‖fderiv ℝ χ x‖ ≤ L) :
    ∃ (v : Lp ℝ 1 (volume : Measure Plane)) (W : VectorMeasure Plane Plane),
      (∀ᵐ x ∂(volume : Measure Plane), v x = u x * χ x) ∧
      IsFiniteMeasure W.variation ∧ HasPlanarDensityBoundary v W ∧
      W.variation.real univ ≤ B + (2 * max L 0) * ∫ x, |u x| := by
  let f (x : Plane) := u x * χ x
  have hχB : ∀ x, ‖χ x‖ ≤ 1 := fun x => by simpa only [Real.norm_eq_abs] using hχNorm x
  have hf : Integrable f (volume : Measure Plane) :=
    hu.mul_bdd hχ.continuous.aestronglyMeasurable (Eventually.of_forall hχB)
  let hfLp := memLp_one_iff_integrable.mpr hf
  let v := hfLp.toLp f
  have hv : (⇑v : Plane → ℝ) =ᵐ[volume] f := hfLp.coeFn_toLp
  let A := 2 * max L 0
  have hA : 0 ≤ A := mul_nonneg two_pos.le (le_max_right _ _)
  have hTest (ω : Plane → Plane →L[ℝ] ℝ) (hω : ContDiff ℝ 1 ω) (hωC : HasCompactSupport ω)
      (hωNorm : ∀ x, ‖ω x‖ ≤ 1) : |∫ x, v x * planarExteriorDerivativeCoefficient ω x| ≤
        B + A * ∫ x, |u x| := by
    let η (x : Plane) := χ x • ω x
    have hη : ContDiff ℝ 1 η := hχ.smul hω
    have hηC : HasCompactSupport η := hωC.smul_left (f := χ)
    have hηSupport : tsupport η ⊆ V := by
      apply (closure_mono ?_).trans hχSupport
      intro x hx hzero
      apply hx
      change χ x • ω x = 0
      rw [hzero, zero_smul]
    have hηNorm (x : Plane) : ‖η x‖ ≤ 1 := by
      change ‖χ x • ω x‖ ≤ 1
      rw [norm_smul, Real.norm_eq_abs]
      exact (mul_le_mul_of_nonneg_right (hχNorm x) (norm_nonneg _)).trans
        (by simpa only [one_mul] using hωNorm x)
    let E (x : Plane) := fderiv ℝ χ x (coordinateVector 0) * ω x (coordinateVector 1) -
      fderiv ℝ χ x (coordinateVector 1) * ω x (coordinateVector 0)
    have hECont : Continuous E := by
      dsimp only [E]
      fun_prop (disch := exact hχ.continuous_fderiv one_ne_zero)
    have hENorm (x : Plane) : ‖E x‖ ≤ A := by
      have hVec (i : Fin 2) : ‖coordinateVector i‖ = 1 := by simp [coordinateVector, PiLp.norm_single]
      have hPair (i k : Fin 2) : ‖fderiv ℝ χ x (coordinateVector i) * ω x (coordinateVector k)‖ ≤ max L 0 := by
        have h₁ : ‖fderiv ℝ χ x (coordinateVector i)‖ ≤ max L 0 := by
          have he := (fderiv ℝ χ x).le_opNorm (coordinateVector i)
          rw [hVec, mul_one] at he
          exact he.trans ((hL x).trans (le_max_left _ _))
        have h₂ : ‖ω x (coordinateVector k)‖ ≤ 1 := by
          have he := (ω x).le_opNorm (coordinateVector k)
          rw [hVec, mul_one] at he
          exact he.trans (hωNorm x)
        rw [norm_mul]
        exact (mul_le_mul h₁ h₂ (norm_nonneg _) (le_max_right _ _)).trans_eq (mul_one _)
      rw [show A = max L 0 + max L 0 by dsimp [A]; ring]
      exact (norm_sub_le _ _).trans (add_le_add (hPair 0 1) (hPair 1 0))
    have hEI : Integrable (fun x => u x * E x) (volume : Measure Plane) :=
      hu.mul_bdd hECont.aestronglyMeasurable (Eventually.of_forall hENorm)
    have hηI : Integrable (fun x => u x * planarExteriorDerivativeCoefficient η x) (volume : Measure Plane) := by
      have hC := continuous_planarExteriorDerivativeCoefficient hη
      obtain ⟨M, hM⟩ := (hasCompactSupport_planarExteriorDerivativeCoefficient hηC).exists_bound_of_continuous hC
      exact hu.mul_bdd hC.aestronglyMeasurable (Eventually.of_forall hM)
    have hEval : (∫ x, v x * planarExteriorDerivativeCoefficient ω x) =
        (∫ x, u x * planarExteriorDerivativeCoefficient η x) - ∫ x, u x * E x := by
      rw [← integral_sub hηI hEI]
      apply integral_congr_ae
      filter_upwards [hv] with x hx
      rw [hx]
      change u x * χ x * planarExteriorDerivativeCoefficient ω x =
        u x * planarExteriorDerivativeCoefficient η x - u x * E x
      rw [planarExteriorDerivativeCoefficient_smul χ hχ ω hω]
      dsimp only [E]
      ring
    have hErr : |∫ x, u x * E x| ≤ A * ∫ x, |u x| := by
      refine abs_integral_le_integral_abs.trans ?_
      rw [← integral_const_mul]
      apply integral_mono_ae hEI.abs (hu.abs.const_mul A)
      filter_upwards with x
      rw [abs_mul, mul_comm A]
      exact mul_le_mul_of_nonneg_left (by simpa only [Real.norm_eq_abs] using hENorm x) (abs_nonneg _)
    rw [hEval]
    have hSub : |(∫ x, u x * planarExteriorDerivativeCoefficient η x) - ∫ x, u x * E x| ≤
        |∫ x, u x * planarExteriorDerivativeCoefficient η x| + |∫ x, u x * E x| := by
      simpa only [Real.norm_eq_abs] using
        norm_sub_le (∫ x, u x * planarExteriorDerivativeCoefficient η x) (∫ x, u x * E x)
    exact hSub.trans (add_le_add (hLocal η hη hηC hηSupport hηNorm) hErr)
  obtain ⟨W, hFin, hW⟩ := exists_planarDensityBoundary_of_boundary_test_bound v hTest
  let _ := hFin
  refine ⟨v, W, hv, hFin, hW, planeVectorMeasure_variation_le_of_smooth_tests W fun ω hω hC hUnit => ?_⟩
  rw [← hW ω hω hC]
  exact hTest ω hω hC hUnit

/-- If a planar density has uniformly bounded tests supported in a region,
cutting it off smoothly inside that region gives a finite boundary measure. -/
theorem exists_planarDensityBoundary_of_local_test_bound_mul_cutoff
    (u : Plane → ℝ) (hu : Integrable u volume) (V : Set Plane) (B : ℝ)
    (hLocal : ∀ ω : Plane → Plane →L[ℝ] ℝ, ContDiff ℝ 1 ω → HasCompactSupport ω →
      tsupport ω ⊆ V → (∀ x, ‖ω x‖ ≤ 1) → |∫ x, u x * planarExteriorDerivativeCoefficient ω x| ≤ B)
    (χ : Plane → ℝ) (hχ : ContDiff ℝ 1 χ) (hχC : HasCompactSupport χ)
    (hχSupport : tsupport χ ⊆ V) (hχNorm : ∀ x, |χ x| ≤ 1) :
    ∃ (v : Lp ℝ 1 (volume : Measure Plane)) (W : VectorMeasure Plane Plane),
      (∀ᵐ x ∂(volume : Measure Plane), v x = u x * χ x) ∧
      IsFiniteMeasure W.variation ∧ HasPlanarDensityBoundary v W := by
  obtain ⟨L, hL⟩ := (hχC.fderiv ℝ).exists_bound_of_continuous (hχ.continuous_fderiv one_ne_zero)
  obtain ⟨v, W, hv, hFin, hW, _⟩ := exists_planarDensityBoundary_of_local_test_bound_mul_cutoff_le
    u hu V B hLocal χ hχ hχSupport hχNorm L hL
  exact ⟨v, W, hv, hFin, hW⟩

end MinMax.FlatTorus
