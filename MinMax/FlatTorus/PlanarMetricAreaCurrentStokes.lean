import MinMax.FlatTorus.PlanarMetricAreaCurrent

/-!
# Smooth Stokes formula for planar metric area currents

For smooth Lipschitz coordinate tests, the boundary test `f dπ` has exterior
derivative `df ∧ dπ`.  Consequently the intrinsic top-degree density action
with coefficient one agrees with the classical distributional boundary
pairing, with the same orientation convention as `fourierBoundaryCurrent`.
-/

namespace MinMax.MetricCurrent

open FlatTorus MeasureTheory

/-- The exterior derivative of a smooth scalar multiple of an exact one-form
is the wedge of the two scalar differentials. -/
theorem planarExteriorDerivativeCoefficient_smul_fderiv
    (f π : Plane → ℝ) (hf : ContDiff ℝ 1 f) (hπ : ContDiff ℝ 2 π) (x : Plane) :
    planarExteriorDerivativeCoefficient (fun y => f y • fderiv ℝ π y) x =
      planeWedge (fderiv ℝ f x) (fderiv ℝ π x) := by
  have hπD : DifferentiableAt ℝ (fun y => fderiv ℝ π y) x :=
    (hπ.fderiv_right (m := 1) (by norm_num)).differentiable one_ne_zero x
  have hderiv :
      fderiv ℝ (fun y => f y • fderiv ℝ π y) x =
        f x • fderiv ℝ (fun y => fderiv ℝ π y) x +
          (fderiv ℝ f x).smulRight (fderiv ℝ π x) := by
    exact fderiv_fun_smul (hf.differentiable one_ne_zero x) hπD
  have hsymm :
      fderiv ℝ (fderiv ℝ π) x (coordinateVector 0) (coordinateVector 1) =
        fderiv ℝ (fderiv ℝ π) x (coordinateVector 1) (coordinateVector 0) :=
    (hπ.contDiffAt.isSymmSndFDerivAt
      (by norm_num : minSmoothness ℝ 2 ≤ 2)).eq
      (coordinateVector 0) (coordinateVector 1)
  rw [planarExteriorDerivativeCoefficient, hderiv, planeWedge]
  simp only [add_apply, smul_apply, ContinuousLinearMap.smulRight_apply, smul_eq_mul]
  rw [hsymm]
  ring

/-- The classical one-form `f dπ` associated to two scalar Lipschitz tests. -/
noncomputable def planeBoundaryOneForm (f π : LipschitzTest Plane) :
    Plane → Plane →L[ℝ] ℝ :=
  fun x => f x • fderiv ℝ π x

/-- For smooth tests, the exterior derivative of `f dπ` is `df ∧ dπ`. -/
theorem planarExteriorDerivativeCoefficient_planeBoundaryOneForm
    (f π : LipschitzTest Plane) (hf : ContDiff ℝ 1 f) (hπ : ContDiff ℝ 2 π)
    (x : Plane) :
    planarExteriorDerivativeCoefficient (planeBoundaryOneForm f π) x =
      planeWedge (fderiv ℝ f x) (fderiv ℝ π x) := by
  exact planarExteriorDerivativeCoefficient_smul_fderiv f π hf hπ x

/-- The degree-two metric density action on `(1, f, π)` is its classical
distributional boundary pairing against the one-form `f dπ`. -/
theorem planeDensityCurrentAction_one_eq_integral_exteriorDerivative
    (u : Plane → ℝ) (f π : LipschitzTest Plane)
    (hf : ContDiff ℝ 1 f) (hπ : ContDiff ℝ 2 π) :
    planeDensityCurrentAction u (LipschitzTest.const 1) f π =
      ∫ x, u x * planarExteriorDerivativeCoefficient (planeBoundaryOneForm f π) x := by
  simp [planeDensityCurrentAction,
    planarExteriorDerivativeCoefficient_planeBoundaryOneForm f π hf hπ]

end MinMax.MetricCurrent

namespace MinMax.FlatTorus

open MeasureTheory

variable {basis : LatticeBasis}

/-- The torus one-form `f dπ`, bundled using the smooth periodic lift of `π`. -/
noncomputable def smoothBoundaryOneForm (f π : C(Torus basis, ℝ))
    (hπ : ContDiff ℝ 2 (fun y : Plane => π (y : Torus basis))) :
    ContinuousOneForm basis :=
  ⟨fun x => f x • testDerivative π x,
    f.continuous.smul (continuous_testDerivative (hπ.of_le (by norm_num)))⟩

/-- The periodic lift of `f dπ` is continuously differentiable. -/
theorem contDiff_smoothBoundaryOneForm (f π : C(Torus basis, ℝ))
    (hf : ContDiff ℝ 1 (fun y : Plane => f (y : Torus basis)))
    (hπ : ContDiff ℝ 2 (fun y : Plane => π (y : Torus basis))) :
    ContDiff ℝ 1 (fun y : Plane => smoothBoundaryOneForm f π hπ (y : Torus basis)) := by
  have hform :
      (fun y : Plane => smoothBoundaryOneForm f π hπ (y : Torus basis)) =
        fun y : Plane =>
          f (y : Torus basis) • fderiv ℝ (fun z : Plane => π (z : Torus basis)) y := by
    funext y
    change f (y : Torus basis) • testDerivative π (y : Torus basis) = _
    rw [testDerivative_coe]
  rw [hform]
  exact hf.smul (hπ.fderiv_right (m := 1) (by norm_num))

/-- In an oriented plane chart, the torus exterior derivative of `f dπ`
has coefficient `df ∧ dπ`. -/
theorem exteriorDerivativeCoefficient_smoothBoundaryOneForm
    (f π : C(Torus basis, ℝ))
    (hf : ContDiff ℝ 1 (fun y : Plane => f (y : Torus basis)))
    (hπ : ContDiff ℝ 2 (fun y : Plane => π (y : Torus basis)))
    (x : Torus basis) :
    exteriorDerivativeCoefficient (smoothBoundaryOneForm f π hπ) x =
      MetricCurrent.planeWedge (testDerivative f x) (testDerivative π x) := by
  obtain ⟨y, rfl⟩ : ∃ y : Plane, (y : Torus basis) = x := QuotientAddGroup.mk_surjective x
  rw [exteriorDerivativeCoefficient]
  simp only [testDerivative_coe]
  have hform :
      (fun z : Plane => smoothBoundaryOneForm f π hπ (z : Torus basis)) =
        fun z : Plane =>
          f (z : Torus basis) • fderiv ℝ (fun w : Plane => π (w : Torus basis)) z := by
    funext z
    change f (z : Torus basis) • testDerivative π (z : Torus basis) = _
    rw [testDerivative_coe]
  rw [hform]
  exact MetricCurrent.planarExteriorDerivativeCoefficient_smul_fderiv
    (fun z : Plane => f (z : Torus basis)) (fun z : Plane => π (z : Torus basis)) hf hπ y

namespace LatticePolygon

variable (P : LatticePolygon basis)

/-- The Fourier boundary current has the same signed `df ∧ dπ` chart
formula as the intrinsic planar metric-current boundary. -/
theorem fourierBoundaryCurrent_apply_smoothBoundaryOneForm
    (q : P.continuousRealFourierSpace) (f π : C(Torus basis, ℝ))
    (hf : ContDiff ℝ 1 (fun y : Plane => f (y : Torus basis)))
    (hπ : ContDiff ℝ 2 (fun y : Plane => π (y : Torus basis))) :
    P.fourierBoundaryCurrent q (smoothBoundaryOneForm f π hπ) =
      ∫ x, negativeIndicator q.val x *
        MetricCurrent.planeWedge (testDerivative f x) (testDerivative π x)
          ∂latticeArea basis := by
  rw [P.fourierBoundaryCurrent_apply_of_contDiff q _
    (contDiff_smoothBoundaryOneForm f π hf hπ)]
  apply integral_congr_ae
  filter_upwards with x
  rw [exteriorDerivativeCoefficient_smoothBoundaryOneForm f π hf hπ x]

end LatticePolygon
end MinMax.FlatTorus
