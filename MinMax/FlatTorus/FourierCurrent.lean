import MinMax.FlatTorus.FourierDerivative
import Mathlib.Analysis.Calculus.FDeriv.Symmetric

/-!
# Distributional boundaries of Fourier fillings

A torus one-form in the flat trivialization is a field of real continuous
linear functionals on the plane. For a Fourier filling, its distributional
boundary acts by the difference of two directional derivative functionals.
On continuously differentiable one-forms this equals the integral of the
exterior derivative against the filling.
-/

namespace MinMax.FlatTorus

open MeasureTheory

variable {basis : LatticeBasis}

/-- A standard orthonormal coordinate vector of the covering plane. -/
noncomputable abbrev coordinateVector (i : Fin 2) : Plane := EuclideanSpace.single i 1

/-- Exterior multiplication by a suitable constant one-form extracts a
prescribed directional derivative, with the same operator norm. -/
theorem exists_exterior_contraction_with_norm (v : Plane) :
    ∃ ℓ : Plane →L[ℝ] ℝ, ‖ℓ‖ = ‖v‖ ∧ ∀ D : Plane →L[ℝ] ℝ,
      D (coordinateVector 0) * ℓ (coordinateVector 1) -
        D (coordinateVector 1) * ℓ (coordinateVector 0) = D v := by
  let w : Plane := WithLp.toLp 2 ![-v 1, v 0]
  let ℓ : Plane →L[ℝ] ℝ := innerSL ℝ w
  have hw : ‖ℓ‖ = ‖v‖ := by
    rw [innerSL_apply_norm, ← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)]
    simp only [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
    change (-v 1) ^ 2 + (v 0) ^ 2 = (v 0) ^ 2 + (v 1) ^ 2
    ring
  refine ⟨ℓ, hw, fun D => ?_⟩
  have h₀ : ℓ (coordinateVector 0) = -v 1 := by
    simp [ℓ, w, coordinateVector, innerSL_apply_apply, EuclideanSpace.inner_single_right]
  have h₁ : ℓ (coordinateVector 1) = v 0 := by
    simp [ℓ, w, coordinateVector, innerSL_apply_apply, EuclideanSpace.inner_single_right]
  have hv : v 0 • coordinateVector 0 + v 1 • coordinateVector 1 = v := by
    ext i
    fin_cases i <;> simp [coordinateVector]
  have he : D v = v 0 * D (coordinateVector 0) + v 1 * D (coordinateVector 1) := by
    simpa only [map_add, map_smul, smul_eq_mul] using congrArg D hv.symm
  rw [h₀, h₁, he]
  ring

/-- Exterior multiplication by a constant one-form extracts a prescribed
directional derivative from a scalar differential. -/
theorem exists_exterior_contraction (v : Plane) :
    ∃ ℓ : Plane →L[ℝ] ℝ, ∀ D : Plane →L[ℝ] ℝ,
      D (coordinateVector 0) * ℓ (coordinateVector 1) -
        D (coordinateVector 1) * ℓ (coordinateVector 0) = D v := by
  obtain ⟨ℓ, _, hℓ⟩ := exists_exterior_contraction_with_norm v
  exact ⟨ℓ, hℓ⟩

/-- The continuous one-forms in the flat trivialization. -/
abbrev ContinuousOneForm (basis : LatticeBasis) := C(Torus basis, Plane →L[ℝ] ℝ)

noncomputable def formComponent (i : Fin 2) :
    ContinuousOneForm basis →L[ℝ] C(Torus basis, ℝ) :=
  ContinuousLinearMap.compLeftContinuous ℝ (Torus basis)
    (ContinuousLinearMap.apply ℝ ℝ (coordinateVector i))

/-- The oriented exterior-derivative coefficient in the flat orthonormal coordinates. -/
noncomputable def exteriorDerivativeCoefficient (ω : ContinuousOneForm basis) (x : Torus basis) : ℝ :=
  testDerivative ω x (coordinateVector 0) (coordinateVector 1) -
    testDerivative ω x (coordinateVector 1) (coordinateVector 0)

/-- Differentiating a component of a one-form evaluates its derivative on the
corresponding coordinate vector. -/
theorem testDerivative_formComponent (i : Fin 2) (ω : ContinuousOneForm basis)
    (hω : ContDiff ℝ 1 (fun y : Plane => ω (y : Torus basis)))
    (x : Torus basis) (v : Plane) :
    testDerivative (formComponent i ω) x v = testDerivative ω x v (coordinateVector i) := by
  obtain ⟨y, rfl⟩ : ∃ y : Plane, (y : Torus basis) = x := QuotientAddGroup.mk_surjective x
  rw [testDerivative_coe]
  let eval := ContinuousLinearMap.apply ℝ ℝ (coordinateVector i)
  exact congrArg (fun D : Plane →L[ℝ] ℝ => D v)
    (eval.hasFDerivAt.comp y (hasFDerivAt_testDerivative hω y)).fderiv

namespace LatticePolygon

variable (P : LatticePolygon basis)

/-- The distributional boundary of a Fourier sublevel filling as a bounded
functional on continuous one-forms. -/
noncomputable def fourierBoundaryCurrent (f : P.continuousRealFourierSpace) :
    ContinuousOneForm basis →L[ℝ] ℝ :=
  (P.fourierDerivative f (coordinateVector 0)).comp (formComponent 1) -
    (P.fourierDerivative f (coordinateVector 1)).comp (formComponent 0)

/-- Stokes' formula for the real distributional boundary of a Fourier filling. -/
theorem fourierBoundaryCurrent_apply_of_contDiff (f : P.continuousRealFourierSpace)
    (ω : ContinuousOneForm basis)
    (hω : ContDiff ℝ 1 (fun y : Plane => ω (y : Torus basis))) :
    P.fourierBoundaryCurrent f ω =
      ∫ x, negativeIndicator f.val x * exteriorDerivativeCoefficient ω x ∂latticeArea basis := by
  have ht (i : Fin 2) : formComponent i ω ∈ differentiableTestAlgebra basis :=
    (ContinuousLinearMap.apply ℝ ℝ (coordinateVector i)).contDiff.comp hω
  have hint (i j : Fin 2) :
      Integrable (fun x => negativeIndicator f.val x * testDerivative (formComponent i ω) x
        (coordinateVector j)) (latticeArea basis) :=
    integrable_negativeIndicator_mul f.val.continuous
      ((continuous_testDerivative (ht i)).clm_apply continuous_const)
  change P.fourierDerivative f (coordinateVector 0) (formComponent 1 ω) -
    P.fourierDerivative f (coordinateVector 1) (formComponent 0 ω) = _
  rw [P.fourierDerivative_apply_of_contDiff f _ _ (ht 1),
    P.fourierDerivative_apply_of_contDiff f _ _ (ht 0), ← integral_sub (hint 1 0) (hint 0 1)]
  apply integral_congr_ae
  filter_upwards with x
  simp only [testDerivative_formComponent _ ω hω, exteriorDerivativeCoefficient, mul_sub]

theorem continuous_exteriorDerivativeCoefficient (ω : ContinuousOneForm basis)
    (hω : ContDiff ℝ 1 (fun y : Plane => ω (y : Torus basis))) :
    Continuous (exteriorDerivativeCoefficient ω) :=
  (((continuous_testDerivative hω).clm_apply continuous_const).clm_apply continuous_const).sub
    (((continuous_testDerivative hω).clm_apply continuous_const).clm_apply continuous_const)

private theorem negativeFilling_ae_eq_indicator (f : C(Torus basis, ℝ)) :
    negativeFilling (latticeArea basis) f =ᵐ[latticeArea basis] negativeIndicator f := by
  filter_upwards [indicatorConstLp_coeFn (p := 1) (hs := measurableSet_negativeSet f)
    (hμs := measure_ne_top (latticeArea basis) _) (c := (1 : ℝ))] with x hx
  rw [show negativeFilling (latticeArea basis) f x =
    (negativeSet f).indicator (fun _ => (1 : ℝ)) x from hx]
  by_cases h : f x < 0 <;> simp [negativeSet, Set.indicator, negativeIndicator, h]

/-- On one-forms whose exterior derivative has bounded coefficient, boundary
evaluation is Lipschitz in the distance between the two fillings in L¹. -/
theorem abs_fourierBoundaryCurrent_sub_le (f g : P.continuousRealFourierSpace)
    (ω : ContinuousOneForm basis)
    (hω : ContDiff ℝ 1 (fun y : Plane => ω (y : Torus basis))) :
    |P.fourierBoundaryCurrent f ω - P.fourierBoundaryCurrent g ω| ≤
      ‖negativeFilling (latticeArea basis) f.val - negativeFilling (latticeArea basis) g.val‖ *
        ‖(⟨exteriorDerivativeCoefficient ω, continuous_exteriorDerivativeCoefficient ω hω⟩ :
          C(Torus basis, ℝ))‖ := by
  let μ := latticeArea basis
  let φ : C(Torus basis, ℝ) :=
    ⟨exteriorDerivativeCoefficient ω, continuous_exteriorDerivativeCoefficient ω hω⟩
  let u := negativeFilling μ f.val - negativeFilling μ g.val
  have hf : Integrable (fun x => negativeIndicator f.val x * φ x) μ :=
    integrable_negativeIndicator_mul f.val.continuous φ.continuous
  have hg : Integrable (fun x => negativeIndicator g.val x * φ x) μ :=
    integrable_negativeIndicator_mul g.val.continuous φ.continuous
  rw [P.fourierBoundaryCurrent_apply_of_contDiff f ω hω,
    P.fourierBoundaryCurrent_apply_of_contDiff g ω hω]
  change |(∫ x, negativeIndicator f.val x * φ x ∂μ) -
    (∫ x, negativeIndicator g.val x * φ x ∂μ)| ≤ ‖u‖ * ‖φ‖
  rw [← integral_sub hf hg]
  have heq : (fun x => negativeIndicator f.val x * φ x - negativeIndicator g.val x * φ x)
      =ᵐ[μ] fun x => u x * φ x := by
    filter_upwards [negativeFilling_ae_eq_indicator f.val, negativeFilling_ae_eq_indicator g.val,
      Lp.coeFn_sub (negativeFilling μ f.val) (negativeFilling μ g.val)] with x hf' hg' hu'
    change u x = negativeFilling μ f.val x - negativeFilling μ g.val x at hu'
    rw [hu', hf', hg', sub_mul]
  rw [integral_congr_ae heq, ← Real.norm_eq_abs]
  have hI := (L1.integrable_coeFn u).norm.mul_const ‖φ‖
  have hle : ‖∫ x, u x * φ x ∂μ‖ ≤ ∫ x, ‖u x‖ * ‖φ‖ ∂μ := by
    apply norm_integral_le_of_norm_le hI
    filter_upwards with x
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (φ.norm_coe_le_norm x) (norm_nonneg _)
  refine hle.trans_eq ?_
  rw [integral_mul_const, integral_norm_eq_lintegral_enorm (Lp.aestronglyMeasurable u),
    Lp.norm_def, eLpNorm_one_eq_lintegral_enorm (Lp.aestronglyMeasurable u)]

/-- The boundary vanishes on exact one-forms with a twice continuously
differentiable periodic potential. -/
theorem fourierBoundaryCurrent_exact_eq_zero (f : P.continuousRealFourierSpace)
    (ψ : C(Torus basis, ℝ))
    (hψ : ContDiff ℝ 2 (fun y : Plane => ψ (y : Torus basis))) :
    P.fourierBoundaryCurrent f
      ⟨testDerivative ψ, continuous_testDerivative (hψ.of_le (by norm_num))⟩ = 0 := by
  let ω : ContinuousOneForm basis :=
    ⟨testDerivative ψ, continuous_testDerivative (hψ.of_le (by norm_num))⟩
  have hω : ContDiff ℝ 1 (fun y : Plane => ω (y : Torus basis)) := by
    have hf : (fun y : Plane => ω (y : Torus basis)) =
        fderiv ℝ (fun y : Plane => ψ (y : Torus basis)) := funext (testDerivative_coe ψ)
    rw [hf]
    exact hψ.fderiv_right (by norm_num)
  change P.fourierBoundaryCurrent f ω = 0
  rw [P.fourierBoundaryCurrent_apply_of_contDiff f ω hω]
  have hd (x : Torus basis) : exteriorDerivativeCoefficient ω x = 0 := by
    obtain ⟨y, rfl⟩ : ∃ y : Plane, (y : Torus basis) = x := QuotientAddGroup.mk_surjective x
    simp only [exteriorDerivativeCoefficient, testDerivative_coe]
    have hf : (fun z : Plane => ω (z : Torus basis)) =
        fderiv ℝ (fun z : Plane => ψ (z : Torus basis)) := funext (testDerivative_coe ψ)
    rw [hf, sub_eq_zero]
    exact (hψ.contDiffAt.isSymmSndFDerivAt (by norm_num : minSmoothness ℝ 2 ≤ 2)).eq
      (coordinateVector 0) (coordinateVector 1)
  simp only [hd, mul_zero, integral_zero]

end LatticePolygon
end MinMax.FlatTorus
