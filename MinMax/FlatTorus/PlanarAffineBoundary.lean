import MinMax.FlatTorus.AffineAreaTrace
import MinMax.FlatTorus.PlanarArcLengthParametrization
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# Affine coordinates for a planar path boundary

An affine isometry transports a planar filling with the determinant sign.
A nonconstant Lipschitz path has a regular parameter at which such
coordinates can put its velocity along the first coordinate axis.
-/

namespace MinMax.FlatTorus

open Filter Function MeasureTheory Metric Set
open scoped NNReal ENNReal

private noncomputable def affinePlanarCovector (L : Plane →L[ℝ] Plane) :
    (Plane →L[ℝ] ℝ) →L[ℝ] Plane →L[ℝ] ℝ :=
  (ContinuousLinearMap.compL ℝ Plane Plane ℝ).flip L

/-- Pull a plane one-form back along an affine map. -/
noncomputable def affinePlanarPullback (L : Plane →L[ℝ] Plane) (b : Plane)
    (ω : Plane → Plane →L[ℝ] ℝ) (x : Plane) : Plane →L[ℝ] ℝ :=
  affinePlanarCovector L (ω (L x + b))

theorem contDiff_affinePlanarPullback (L : Plane →L[ℝ] Plane) (b : Plane)
    {ω : Plane → Plane →L[ℝ] ℝ} (hω : ContDiff ℝ 1 ω) :
    ContDiff ℝ 1 (affinePlanarPullback L b ω) :=
  (affinePlanarCovector L).contDiff.comp (hω.comp (L.contDiff.add contDiff_const))

theorem planarExteriorDerivativeCoefficient_affinePlanarPullback (L : Plane →L[ℝ] Plane)
    (b x : Plane) {ω : Plane → Plane →L[ℝ] ℝ} (hω : ContDiff ℝ 1 ω) :
    planarExteriorDerivativeCoefficient (affinePlanarPullback L b ω) x =
      LinearMap.det L.toLinearMap * planarExteriorDerivativeCoefficient ω (L x + b) := by
  have hD : fderiv ℝ (affinePlanarPullback L b ω) x =
      (affinePlanarCovector L).comp ((fderiv ℝ ω (L x + b)).comp L) := by
    have h := (affinePlanarCovector L).hasFDerivAt.comp x
      (((hω.differentiable one_ne_zero (L x + b)).hasFDerivAt).comp x (L.hasFDerivAt.add_const b))
    exact h.fderiv
  simp only [planarExteriorDerivativeCoefficient, hD, ContinuousLinearMap.comp_apply]
  change fderiv ℝ ω (L x + b) (L (coordinateVector 0)) (L (coordinateVector 1)) -
      fderiv ℝ ω (L x + b) (L (coordinateVector 1)) (L (coordinateVector 0)) = _
  rw [alternating_apply_eq_det]
  exact congrArg (fun d : ℝ => d * _) (AffineTorusAction.parallelogramDet_of_linear_images L.toLinearMap)

/-- The oriented boundary identity survives an affine isometry of the plane. -/
theorem planarBoundary_affineIsometry
    {F v : ℝ → Plane} {u : Plane → ℝ}
    (hBoundary : ∀ ω : Plane → Plane →L[ℝ] ℝ, ContDiff ℝ 1 ω →
      (∫ x, u x * planarExteriorDerivativeCoefficient ω x) = ∫ t in (0 : ℝ)..1, ω (F t) (v t))
    (L : Plane ≃ₗᵢ[ℝ] Plane) (b : Plane) :
    let e := L.toHomeomorph.trans (Homeomorph.addLeft b)
    let δ := LinearMap.det L.toLinearEquiv.toLinearMap
    ∀ ω : Plane → Plane →L[ℝ] ℝ, ContDiff ℝ 1 ω →
      (∫ x, (δ * u (e.symm x)) * planarExteriorDerivativeCoefficient ω x) =
        ∫ t in (0 : ℝ)..1, ω (e (F t)) (L (v t)) := by
  intro e δ ω hω
  let L' := L.toContinuousLinearEquiv.toContinuousLinearMap
  have hmp : MeasurePreserving e.toMeasurableEquiv (volume : Measure Plane) volume := by
    change MeasurePreserving ((fun x => b + x) ∘ L) volume volume
    exact (measurePreserving_add_left volume b).comp L.measurePreserving
  rw [← hmp.integral_comp' (fun x => (δ * u (e.symm x)) * planarExteriorDerivativeCoefficient ω x)]
  have he (x : Plane) : e x = L x + b := add_comm _ _
  calc
    _ = ∫ x, u x * planarExteriorDerivativeCoefficient (affinePlanarPullback L' b ω) x := by
      congr 1
      funext x
      change δ * u (e.symm (e x)) * planarExteriorDerivativeCoefficient ω (e x) = _
      rw [e.symm_apply_apply, he, planarExteriorDerivativeCoefficient_affinePlanarPullback L' b x hω]
      change δ * u x * planarExteriorDerivativeCoefficient ω (L x + b) =
        u x * (δ * planarExteriorDerivativeCoefficient ω (L x + b))
      ring
    _ = ∫ t in (0 : ℝ)..1, ω (e (F t)) (L (v t)) := by
      rw [hBoundary _ (contDiff_affinePlanarPullback L' b hω)]
      apply intervalIntegral.integral_congr
      intro t _
      change ω (L (F t) + b) (L (v t)) = ω (e (F t)) (L (v t))
      rw [he]

/-- A Lipschitz path of positive length has a nonzero derivative at an
interior parameter. -/
theorem exists_hasDerivAt_ne_zero_of_planarPath_length_pos {F : ℝ → Plane} {K : ℝ≥0}
    (hF : LipschitzWith K F) (hLen : eVariationOn F (Icc 0 1) ≠ 0) :
    ∃ t ∈ Ioo (0 : ℝ) 1, HasDerivAt F (deriv F t) t ∧ deriv F t ≠ 0 := by
  by_contra! h
  have hAE : ∀ᵐ t ∂(volume : Measure ℝ), HasDerivAt F (deriv F t) t :=
    (hF.ae_differentiableAt (μ := volume)).mono fun _ ht => ht.hasDerivAt
  have hZero : (fun t => ‖deriv F t‖) =ᵐ[(volume : Measure ℝ).restrict (Ioc (0 : ℝ) 1)] 0 := by
    rw [← Measure.restrict_congr_set Ioo_ae_eq_Ioc]
    filter_upwards [ae_mono Measure.restrict_le_self hAE, ae_restrict_mem measurableSet_Ioo]
      with t ht hIn
    rw [h t hIn ht, norm_zero, Pi.zero_apply]
  have hSpeed := ofReal_integral_speed_eq_variation hF zero_le_one hAE
    (intervalIntegrable_deriv_of_lipschitz hF 0 1)
  rw [intervalIntegral.integral_of_le zero_le_one, integral_congr_ae hZero] at hSpeed
  exact hLen (by simpa only [Pi.zero_apply, integral_zero, ENNReal.ofReal_zero] using hSpeed.symm)

/-- A nonzero planar vector can be aligned with the positive first axis. -/
theorem exists_linearIsometryEquiv_map_planarVelocity {v : Plane} (hv : v ≠ 0) :
    ∃ L : Plane ≃ₗᵢ[ℝ] Plane, L v = ‖v‖ • coordinateVector 0 := by
  let e := Complex.orthonormalBasisOneI.repr
  let z := e.symm v
  have hz : z ≠ 0 := fun hz => hv (e.symm.injective (hz.trans e.symm.map_zero.symm))
  let c : ℂ := (‖v‖ : ℂ) / z
  have hc : c ≠ 0 := div_ne_zero (by exact_mod_cast norm_ne_zero_iff.mpr hv) hz
  have hc₁ : ‖c‖ = 1 := by
    rw [show c = (‖v‖ : ℂ) / z from rfl, norm_div, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg v),
      show ‖z‖ = ‖v‖ from e.symm.norm_map v, div_self (norm_ne_zero_iff.mpr hv)]
  let M₀ : ℂ ≃L[ℝ] ℂ := ContinuousLinearEquiv.smulLeft (Units.mk0 c hc)
  let M : ℂ ≃ₗᵢ[ℝ] ℂ :=
    { M₀.toLinearEquiv with
      norm_map' := fun w => by
        change ‖c * w‖ = ‖w‖
        rw [norm_mul, hc₁, one_mul] }
  refine ⟨e.symm.trans (M.trans e), ?_⟩
  change e (c * z) = _
  rw [show c * z = (‖v‖ : ℂ) from div_mul_cancel₀ _ hz]
  rw [show ((‖v‖ : ℝ) : ℂ) = ‖v‖ • (1 : ℂ) by simp [Complex.real_smul], map_smul]
  congr 1
  ext i
  fin_cases i <;> simp [e, Complex.orthonormalBasisOneI_repr_apply, coordinateVector]

end MinMax.FlatTorus
