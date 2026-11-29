import MinMax.FlatTorus.TorusAreaTrace
import MinMax.FlatTorus.TorusLatticeReference

/-!
# Normalizing flat-area densities

Flat area is a positive constant multiple of Haar probability.
Changing the measure keeps the same density almost everywhere and
rescales its integral and boundary trace by the cell area.
-/

namespace MinMax.FlatTorus

open Filter MeasureTheory
open scoped ENNReal

variable {basis : LatticeBasis}

private theorem latticeArea_scale_pos (basis : LatticeBasis) : 0 < |signedLatticeArea basis| :=
  abs_pos.mpr (signedLatticeArea_ne_zero basis)

/-- Flat area and normalized Haar area have the same null sets. -/
theorem ae_latticeArea_eq_probability (basis : LatticeBasis) :
    ae (latticeArea basis) = ae (latticeProbability basis) := by
  rw [latticeArea, Measure.ae_ennreal_smul_measure_eq (ENNReal.ofReal_pos.mpr (latticeArea_scale_pos basis)).ne']

private theorem integrable_probability_of_latticeArea {f : Torus basis → ℝ} (hf : Integrable f (latticeArea basis)) :
    Integrable f (latticeProbability basis) :=
  (integrable_smul_measure (ENNReal.ofReal_pos.mpr (latticeArea_scale_pos basis)).ne' ENNReal.ofReal_ne_top).mp hf

private noncomputable def areaProbabilityDensityFun (u : Lp ℝ 1 (latticeArea basis)) :
    Lp ℝ 1 (latticeProbability basis) :=
  (memLp_one_iff_integrable.mpr (integrable_probability_of_latticeArea (L1.integrable_coeFn u))).toLp u

private theorem areaProbabilityDensityFun_ae (u : Lp ℝ 1 (latticeArea basis)) :
    (⇑(areaProbabilityDensityFun u) : Torus basis → ℝ) =ᵐ[latticeProbability basis] u :=
  MemLp.coeFn_toLp _

/-- Regard a flat-area density as a normalized Haar density without
changing its values. -/
noncomputable def areaProbabilityDensity (basis : LatticeBasis) :
    Lp ℝ 1 (latticeArea basis) →ₗ[ℝ] Lp ℝ 1 (latticeProbability basis) where
  toFun := areaProbabilityDensityFun
  map_add' u v := by
    have hArea := Lp.coeFn_add u v
    rw [ae_latticeArea_eq_probability] at hArea
    apply Lp.ext
    filter_upwards [areaProbabilityDensityFun_ae (u + v), areaProbabilityDensityFun_ae u,
      areaProbabilityDensityFun_ae v, Lp.coeFn_add (areaProbabilityDensityFun u) (areaProbabilityDensityFun v),
      hArea] with x hx hu hv hSum hA
    calc
      _ = (u + v) x := hx
      _ = u x + v x := hA
      _ = areaProbabilityDensityFun u x + areaProbabilityDensityFun v x := by rw [hu, hv]
      _ = _ := hSum.symm
  map_smul' r u := by
    have hArea := Lp.coeFn_smul r u
    rw [ae_latticeArea_eq_probability] at hArea
    apply Lp.ext
    filter_upwards [areaProbabilityDensityFun_ae (r • u), areaProbabilityDensityFun_ae u,
      Lp.coeFn_smul r (areaProbabilityDensityFun u), hArea] with x hx hu hSmul hA
    calc
      _ = (r • u) x := hx
      _ = r • u x := hA
      _ = r • areaProbabilityDensityFun u x := by rw [hu]
      _ = _ := hSmul.symm

theorem coeFn_areaProbabilityDensity (u : Lp ℝ 1 (latticeArea basis)) :
    (⇑(areaProbabilityDensity basis u) : Torus basis → ℝ) =ᵐ[latticeProbability basis] u :=
  areaProbabilityDensityFun_ae u

/-- Regard a normalized Haar density as a flat-area density with the same values. -/
noncomputable def probabilityAreaDensity (v : Lp ℝ 1 (latticeProbability basis)) :
    Lp ℝ 1 (latticeArea basis) :=
  ((Lp.memLp v).smul_measure ENNReal.ofReal_ne_top).toLp v

theorem coeFn_probabilityAreaDensity (v : Lp ℝ 1 (latticeProbability basis)) :
    (⇑(probabilityAreaDensity v) : Torus basis → ℝ) =ᵐ[latticeArea basis] v :=
  MemLp.coeFn_toLp _

@[simp] theorem areaProbabilityDensity_probabilityAreaDensity (v : Lp ℝ 1 (latticeProbability basis)) :
    areaProbabilityDensity basis (probabilityAreaDensity v) = v := by
  apply Lp.ext
  exact (coeFn_areaProbabilityDensity _).trans
    ((coeFn_probabilityAreaDensity v).filter_mono (ae_latticeArea_eq_probability basis).ge)

/-- The transfer to normalized area is injective since both measures have the same null sets. -/
theorem areaProbabilityDensity_injective (basis : LatticeBasis) :
    Function.Injective (areaProbabilityDensity basis) := by
  intro u v h
  apply Lp.ext
  apply Filter.EventuallyEq.filter_mono ?_ (ae_latticeArea_eq_probability basis).le
  exact (coeFn_areaProbabilityDensity u).symm.trans (h ▸ coeFn_areaProbabilityDensity v)

@[simp] theorem probabilityAreaDensity_areaProbabilityDensity (u : Lp ℝ 1 (latticeArea basis)) :
    probabilityAreaDensity (areaProbabilityDensity basis u) = u :=
  areaProbabilityDensity_injective basis (areaProbabilityDensity_probabilityAreaDensity _)

@[simp] theorem probabilityAreaDensity_zero :
    probabilityAreaDensity (0 : Lp ℝ 1 (latticeProbability basis)) = 0 := by
  apply areaProbabilityDensity_injective basis
  simp

/-- Taking parity commutes with the change of area normalization. -/
theorem areaProbabilityDensity_densityParity (u : Lp ℝ 1 (latticeArea basis)) :
    areaProbabilityDensity basis (densityParity u) = densityParity (areaProbabilityDensity basis u) := by
  have hA := coeFn_densityParity u
  rw [ae_latticeArea_eq_probability] at hA
  apply Lp.ext
  filter_upwards [coeFn_areaProbabilityDensity (densityParity u), hA,
    coeFn_densityParity (areaProbabilityDensity basis u), coeFn_areaProbabilityDensity u] with x hx hu hv hy
  exact hx.trans (hu.trans ((congrArg densityParityValue hy).symm.trans hv.symm))

private theorem integral_latticeArea_pairing_eq (u : Lp ℝ 1 (latticeArea basis)) (d : Torus basis → ℝ) :
    (∫ x, u x * d x ∂latticeArea basis) =
      |signedLatticeArea basis| * ∫ x, areaProbabilityDensity basis u x * d x ∂latticeProbability basis := by
  change (∫ x, u x * d x ∂(ENNReal.ofReal |signedLatticeArea basis| • latticeProbability basis)) = _
  rw [integral_smul_measure, ENNReal.toReal_ofReal (abs_nonneg _), smul_eq_mul]
  congr 1
  exact integral_congr_ae ((coeFn_areaProbabilityDensity u).mono fun x hx => congrArg (fun r => r * d x) hx.symm)

/-- The normalized integral equals the flat integral divided by the cell area. -/
theorem integral_areaProbabilityDensity (u : Lp ℝ 1 (latticeArea basis)) :
    (∫ x, areaProbabilityDensity basis u x ∂latticeProbability basis) =
      (∫ x, u x ∂latticeArea basis) / |signedLatticeArea basis| := by
  apply (eq_div_iff (latticeArea_scale_pos basis).ne').mpr
  have h := integral_latticeArea_pairing_eq u (fun _ => 1)
  simp only [mul_one] at h
  rw [h, mul_comm]

/-- Normalizing the area rescales the `L¹` norm by the inverse cell area. -/
theorem norm_areaProbabilityDensity (u : Lp ℝ 1 (latticeArea basis)) :
    ‖areaProbabilityDensity basis u‖ = ‖u‖ / |signedLatticeArea basis| := by
  rw [L1.norm_eq_integral_norm, L1.norm_eq_integral_norm]
  apply (eq_div_iff (latticeArea_scale_pos basis).ne').mpr
  have h : (∫ x, ‖u x‖ ∂latticeArea basis) =
      |signedLatticeArea basis| * ∫ x, ‖areaProbabilityDensity basis u x‖ ∂latticeProbability basis := by
    change (∫ x, ‖u x‖ ∂(ENNReal.ofReal |signedLatticeArea basis| • latticeProbability basis)) = _
    rw [integral_smul_measure, ENNReal.toReal_ofReal (abs_nonneg _), smul_eq_mul]
    congr 1
    exact integral_congr_ae ((coeFn_areaProbabilityDensity u).mono fun _ hx => congrArg norm hx.symm)
  rw [h, mul_comm]

/-- Transferring to flat area multiplies distances by the cell area. -/
theorem lipschitzWith_probabilityAreaDensity (basis : LatticeBasis) :
    LipschitzWith ⟨|signedLatticeArea basis|, abs_nonneg _⟩
      (probabilityAreaDensity (basis := basis)) := by
  apply LipschitzWith.of_dist_le_mul
  intro v w
  rw [dist_eq_norm, dist_eq_norm]
  have h := norm_areaProbabilityDensity (probabilityAreaDensity v - probabilityAreaDensity w)
  rw [map_sub, areaProbabilityDensity_probabilityAreaDensity,
    areaProbabilityDensity_probabilityAreaDensity] at h
  have he := (eq_div_iff (latticeArea_scale_pos basis).ne').mp h
  exact le_of_eq (he.symm.trans (mul_comm _ _))

theorem continuous_areaProbabilityDensity (basis : LatticeBasis) : Continuous (areaProbabilityDensity basis) := by
  let N := (areaProbabilityDensity basis).mkContinuous |signedLatticeArea basis|⁻¹ fun u => by
    rw [norm_areaProbabilityDensity, div_eq_mul_inv, mul_comm]
  exact N.continuous

/-- The flat-area boundary trace is the cell area times the normalized trace. -/
theorem areaDensityBoundary_eq_normalized (u : Lp ℝ 1 (latticeArea basis)) (ω : SmoothTorusOneForm basis) :
    areaDensityBoundary ω.val ω.property u =
      |signedLatticeArea basis| * densityBoundaryTrace basis (areaProbabilityDensity basis u) ω :=
  integral_latticeArea_pairing_eq u (exteriorDerivativeCoefficient ω.val)

/-- Scaling the density scales its normalized distributional boundary pairing. -/
theorem densityBoundaryTrace_smul (c : ℝ) (u : Lp ℝ 1 (latticeProbability basis))
    (ω : SmoothTorusOneForm basis) : densityBoundaryTrace basis (c • u) ω = c * densityBoundaryTrace basis u ω := by
  let μ := latticeProbability basis
  let d := exteriorDerivativeCoefficient ω.val
  change (∫ q, (c • u) q * d q ∂μ) = c * ∫ q, u q * d q ∂μ
  rw [← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [Lp.coeFn_smul c u] with q hq
  rw [hq, Pi.smul_apply, smul_eq_mul, mul_assoc]

end MinMax.FlatTorus
