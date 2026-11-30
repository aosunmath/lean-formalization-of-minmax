import MinMax.FlatTorus.DensitySplice
import MinMax.FlatTorus.PlanarBoundaryLocalization
import MinMax.FlatTorus.TorusDensityPerimeter

/-!
# Perimeter of hard splices on a flat torus

The perimeter of a splice is bounded by the variations on the two
regions and the mismatch during a smooth transition.
-/

namespace MinMax.FlatTorus

open Filter MeasureTheory Set
open scoped ENNReal Topology

variable {basis : LatticeBasis}

private def weightTorusOneForm (χ : C(Torus basis, ℝ))
    (hχ : χ ∈ differentiableTestAlgebra basis) (ω : SmoothTorusOneForm basis) :
    SmoothTorusOneForm basis :=
  ⟨⟨fun x => χ x • ω.val x, χ.continuous.smul ω.val.continuous⟩,
    (show ContDiff ℝ 1 (fun p : Plane => χ (p : Torus basis)) from hχ).smul ω.property⟩

private noncomputable def spliceCurlTerm (χ : C(Torus basis, ℝ)) (ω : ContinuousOneForm basis)
    (x : Torus basis) : ℝ :=
  testDerivative χ x (coordinateVector 0) * ω x (coordinateVector 1) -
    testDerivative χ x (coordinateVector 1) * ω x (coordinateVector 0)

private theorem continuous_spliceCurlTerm (χ : C(Torus basis, ℝ))
    (hχ : χ ∈ differentiableTestAlgebra basis) (ω : ContinuousOneForm basis) :
    Continuous (spliceCurlTerm χ ω) := by
  have h := continuous_testDerivative (show ContDiff ℝ 1 (fun p : Plane => χ (p : Torus basis)) from hχ)
  exact ((h.clm_apply continuous_const).mul (ω.continuous.clm_apply continuous_const)).sub
    ((h.clm_apply continuous_const).mul (ω.continuous.clm_apply continuous_const))

private theorem exteriorDerivativeCoefficient_weightTorusOneForm (χ : C(Torus basis, ℝ))
    (hχ : χ ∈ differentiableTestAlgebra basis) (ω : SmoothTorusOneForm basis) (x : Torus basis) :
    exteriorDerivativeCoefficient (weightTorusOneForm χ hχ ω).val x =
      χ x * exteriorDerivativeCoefficient ω.val x + spliceCurlTerm χ ω.val x := by
  obtain ⟨p, rfl⟩ := QuotientAddGroup.mk_surjective x
  have hWeight : (fun y : Plane => (weightTorusOneForm χ hχ ω).val (y : Torus basis)) =
      fun y : Plane => χ (y : Torus basis) • ω.val (y : Torus basis) :=
    rfl
  simpa only [exteriorDerivativeCoefficient, spliceCurlTerm, testDerivative_coe,
    hWeight, planarExteriorDerivativeCoefficient] using
    planarExteriorDerivativeCoefficient_smul (fun q : Plane => χ (q : Torus basis)) hχ
      (fun q : Plane => ω.val (q : Torus basis)) ω.property p

private theorem spliceCurlTerm_one_sub (χ : C(Torus basis, ℝ))
    (hχ : χ ∈ differentiableTestAlgebra basis) (ω : ContinuousOneForm basis) (x : Torus basis) :
    spliceCurlTerm (1 - χ) ω x = -spliceCurlTerm χ ω x := by
  obtain ⟨p, rfl⟩ := QuotientAddGroup.mk_surjective x
  have hD : testDerivative (⇑(1 - χ) : Torus basis → ℝ) (p : Torus basis) =
      -(testDerivative χ (p : Torus basis)) := by
    rw [testDerivative_coe, testDerivative_coe]
    change fderiv ℝ (fun q : Plane => 1 - χ (q : Torus basis)) p = _
    rw [show (fun q : Plane => 1 - χ (q : Torus basis)) =
      (fun _ : Plane => (1 : ℝ)) - (fun q : Plane => χ (q : Torus basis)) from rfl,
      fderiv_sub (differentiableAt_const _)
        ((show ContDiff ℝ 1 (fun q : Plane => χ (q : Torus basis)) from hχ).differentiable one_ne_zero p),
      fderiv_const_apply, zero_sub]
  simp only [spliceCurlTerm, hD, neg_apply]
  ring

private theorem abs_spliceCurlTerm_le (χ : C(Torus basis, ℝ)) (ω : ContinuousOneForm basis)
    (hω : ∀ x, ‖ω x‖ ≤ 1) (x : Torus basis) :
    |spliceCurlTerm χ ω x| ≤ 2 * ‖testDerivative χ x‖ := by
  rw [← Real.norm_eq_abs]
  exact norm_covector_wedge_le_two_mul _ _ (hω x)

/-- If a test form bounds the cutoff gradient through its oriented wedge
with the cutoff derivative, the interface cost is bounded by the variation
and the L¹ norm of a nonnegative density. -/
theorem integral_mul_cutoffGradient_le_of_wedge
    (u : Lp ℝ 1 (latticeArea basis)) (hu : ∀ᵐ x ∂latticeArea basis, 0 ≤ u x)
    (U : VectorMeasure (Torus basis) Plane) [IsFiniteMeasure U.variation]
    (hU : ∀ ω : SmoothTorusOneForm basis, areaDensityBoundary ω.val ω.property u =
      vectorMeasureOneFormEval U ω.val)
    (χ : C(Torus basis, ℝ)) (hχ : χ ∈ differentiableTestAlgebra basis)
    (hRange : ∀ x, ‖χ x‖ ≤ 1) (η : SmoothTorusOneForm basis)
    {K M : ℝ} (hK : 0 ≤ K)
    (hM : ∀ x, |exteriorDerivativeCoefficient η.val x| ≤ M)
    (hWedge : ∀ x, ‖testDerivative χ x‖ ≤ K *
      (testDerivative χ x (coordinateVector 0) * η.val x (coordinateVector 1) -
        testDerivative χ x (coordinateVector 1) * η.val x (coordinateVector 0))) :
    (∫ x, u x * ‖testDerivative χ x‖ ∂latticeArea basis) ≤
      K * (‖η.val‖ * U.variation.real univ + M * ‖u‖) := by
  let μ := latticeArea basis
  let Q := weightTorusOneForm χ hχ η
  let D : C(Torus basis, ℝ) := ⟨exteriorDerivativeCoefficient η.val,
    LatticePolygon.continuous_exteriorDerivativeCoefficient η.val η.property⟩
  let W : C(Torus basis, ℝ) := ⟨spliceCurlTerm χ η.val, continuous_spliceCurlTerm χ hχ η.val⟩
  let G : C(Torus basis, ℝ) := ⟨fun x => ‖testDerivative χ x‖,
    (continuous_testDerivative
      (show ContDiff ℝ 1 (fun p : Plane => χ (p : Torus basis)) from hχ)).norm⟩
  have hInt := L1.integrable_coeFn u
  have hIW : Integrable (fun x => u x * W x) μ :=
    integral_mul_continuousMap_integrable hInt W
  have hID : Integrable (fun x => u x * (χ * D) x) μ :=
    integral_mul_continuousMap_integrable hInt (χ * D)
  have hEq : (∫ x, u x * W x ∂μ) =
      vectorMeasureOneFormEval U Q.val - ∫ x, u x * (χ * D) x ∂μ := by
    rw [← hU Q, areaDensityBoundary_apply, eq_sub_iff_add_eq, ← integral_add hIW hID]
    apply integral_congr_ae
    filter_upwards with x
    rw [exteriorDerivativeCoefficient_weightTorusOneForm χ hχ η]
    change u x * W x + u x * (χ x * D x) = u x * (χ x * D x + W x)
    ring
  have hEval : |vectorMeasureOneFormEval U Q.val| ≤ ‖η.val‖ * U.variation.real univ := by
    apply abs_vectorMeasureOneFormEval_le U Q.val.continuous.measurable
    intro x
    change ‖χ x • η.val x‖ ≤ ‖η.val‖
    rw [norm_smul]
    exact (mul_le_of_le_one_left (norm_nonneg _) (hRange x)).trans (η.val.norm_coe_le_norm x)
  have hError : |(∫ x, u x * (χ * D) x ∂μ)| ≤ M * ‖u‖ := by
    refine abs_integral_le_integral_abs.trans ?_
    rw [L1.norm_eq_integral_norm, ← integral_const_mul]
    apply integral_mono_ae hID.abs (hInt.norm.const_mul M)
    filter_upwards with x
    change |u x * (χ x * D x)| ≤ M * ‖u x‖
    rw [abs_mul, abs_mul, Real.norm_eq_abs, mul_comm M]
    exact mul_le_mul_of_nonneg_left
      ((mul_le_of_le_one_left (abs_nonneg _) (hRange x)).trans (hM x)) (abs_nonneg _)
  calc
    _ ≤ K * ∫ x, u x * W x ∂μ := by
      rw [← integral_const_mul]
      apply integral_mono_ae (integral_mul_continuousMap_integrable hInt G) (hIW.const_mul K)
      filter_upwards [hu] with x hux
      rw [mul_left_comm K]
      exact mul_le_mul_of_nonneg_left (hWedge x) hux
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ hK
      rw [hEq]
      exact (sub_le_sub (le_abs_self _) (neg_abs_le _)).trans (by
        rw [sub_neg_eq_add]
        exact add_le_add hEval hError)

set_option maxHeartbeats 900000 in
/-- Smooth transitions with bounded weighted gradients give a sharp
regional perimeter bound for the hard splice, plus the transition cost. -/
theorem torusAreaDensityPerimeter_densitySplice_le
    (u v : Lp ℝ 1 (latticeArea basis)) (U V : VectorMeasure (Torus basis) Plane)
    [IsFiniteMeasure U.variation] [IsFiniteMeasure V.variation]
    (hU : ∀ ω : SmoothTorusOneForm basis, areaDensityBoundary ω.val ω.property u =
      vectorMeasureOneFormEval U ω.val)
    (hV : ∀ ω : SmoothTorusOneForm basis, areaDensityBoundary ω.val ω.property v =
      vectorMeasureOneFormEval V ω.val)
    (S : Set (Torus basis)) (hS : MeasurableSet S)
    (χ : ℕ → C(Torus basis, ℝ)) (hχ : ∀ n, χ n ∈ differentiableTestAlgebra basis)
    (hRange : ∀ n x, χ n x ∈ Icc (0 : ℝ) 1)
    (hLim : ∀ x, Tendsto (fun n => χ n x) atTop (𝓝 ((S.indicator fun _ => (1 : ℝ)) x)))
    {J : ℝ} (hErr : ∃ᶠ n in atTop,
      (∫ x, |v x - u x| * ‖testDerivative (χ n) x‖ ∂latticeArea basis) ≤ J) :
    torusAreaDensityPerimeter (densitySplice S hS u v) ≤
      ENNReal.ofReal (U.variation.real Sᶜ + V.variation.real S + 2 * J) := by
  apply iSup_le
  rintro ⟨ω, hUnit⟩
  rw [areaDensityBoundary_apply]
  apply ENNReal.ofReal_le_ofReal
  let D : C(Torus basis, ℝ) := ⟨exteriorDerivativeCoefficient ω.val,
    LatticePolygon.continuous_exteriorDerivativeCoefficient ω.val ω.property⟩
  apply abs_integral_densitySplice_le_of_approximation S hS u v U V ω.val
    ω.val.continuous.measurable hUnit D
    (integral_mul_continuousMap_integrable (L1.integrable_coeFn u) D)
    (integral_mul_continuousMap_integrable (L1.integrable_coeFn v) D)
    (fun n => χ n) (fun n => (χ n).continuous.measurable) hRange hLim
  refine hErr.mono fun n hn => ?_
  let μ := latticeArea basis
  let a := χ n
  let P := weightTorusOneForm (1 - a) (Subalgebra.sub_mem _ (Subalgebra.one_mem _) (hχ n)) ω
  let Q := weightTorusOneForm a (hχ n) ω
  let W : C(Torus basis, ℝ) := ⟨spliceCurlTerm a ω.val, continuous_spliceCurlTerm a (hχ n) ω.val⟩
  let K : C(Torus basis, ℝ) := ⟨fun x => ‖testDerivative a x‖,
    (continuous_testDerivative (show ContDiff ℝ 1 (fun p : Plane => a (p : Torus basis)) from hχ n)).norm⟩
  have hP (x : Torus basis) : exteriorDerivativeCoefficient P.val x = (1 - a x) * D x - W x := by
    change exteriorDerivativeCoefficient (weightTorusOneForm (1 - a) _ ω).val x = _
    rw [exteriorDerivativeCoefficient_weightTorusOneForm, spliceCurlTerm_one_sub a (hχ n), sub_eq_add_neg]
    rfl
  have hQ (x : Torus basis) : exteriorDerivativeCoefficient Q.val x = a x * D x + W x :=
    exteriorDerivativeCoefficient_weightTorusOneForm a (hχ n) ω x
  have hPI : Integrable (fun x => u x * exteriorDerivativeCoefficient P.val x) μ :=
    integral_mul_continuousMap_integrable (L1.integrable_coeFn u)
      ⟨_, LatticePolygon.continuous_exteriorDerivativeCoefficient P.val P.property⟩
  have hQI : Integrable (fun x => v x * exteriorDerivativeCoefficient Q.val x) μ :=
    integral_mul_continuousMap_integrable (L1.integrable_coeFn v)
      ⟨_, LatticePolygon.continuous_exteriorDerivativeCoefficient Q.val Q.property⟩
  have hSum : Integrable (fun x => u x * exteriorDerivativeCoefficient P.val x +
      v x * exteriorDerivativeCoefficient Q.val x) μ := hPI.add hQI
  have hDiff := (L1.integrable_coeFn v).sub (L1.integrable_coeFn u)
  have hWI : Integrable (fun x => (v x - u x) * W x) μ :=
    integral_mul_continuousMap_integrable hDiff W
  have hEval :
      (∫ x, (1 - a x) * (u x * D x) + a x * (v x * D x) ∂μ) =
        vectorMeasureOneFormEval U P.val + vectorMeasureOneFormEval V Q.val -
          ∫ x, (v x - u x) * W x ∂μ := by
    rw [← hU P, ← hV Q, areaDensityBoundary_apply, areaDensityBoundary_apply,
      ← integral_add hPI hQI, ← integral_sub hSum hWI]
    apply integral_congr_ae
    filter_upwards with x
    rw [hP x, hQ x]
    ring
  change |(∫ x, (1 - a x) * (u x * D x) + a x * (v x * D x) ∂μ) -
    (vectorMeasureOneFormEval U P.val + vectorMeasureOneFormEval V Q.val)| ≤ 2 * J
  rw [hEval, sub_right_comm, sub_self, zero_sub, abs_neg]
  refine abs_integral_le_integral_abs.trans ?_
  have hGradI : Integrable (fun x => |v x - u x| * K x) μ :=
    integral_mul_continuousMap_integrable hDiff.abs K
  calc
    _ ≤ 2 * ∫ x, |v x - u x| * K x ∂μ := by
      rw [← integral_const_mul]
      apply integral_mono_ae hWI.abs (hGradI.const_mul 2)
      filter_upwards with x
      rw [abs_mul, mul_left_comm 2]
      exact mul_le_mul_of_nonneg_left (abs_spliceCurlTerm_le a ω.val hUnit x) (abs_nonneg _)
    _ ≤ _ := mul_le_mul_of_nonneg_left hn two_pos.le

end MinMax.FlatTorus
