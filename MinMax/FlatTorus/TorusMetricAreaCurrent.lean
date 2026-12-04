import MinMax.FlatTorus.PlanarLipschitzTestSmoothing
import MinMax.FlatTorus.PlanarMetricAreaCurrentStokes
import MinMax.FlatTorus.TorusDensityProjection
import MinMax.FlatTorus.TorusRectifiableMetricCurrent
import MinMax.FlatTorus.TorusLatticeReference
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Top-dimensional metric currents on flat tori

Planar normalized convolution preserves lattice periodicity, so it gives
smooth torus approximants whose derivatives converge almost everywhere.  This
module uses those approximants to define the top-dimensional action of an
arbitrary `L¹` torus density and compare its boundary with an intrinsic metric
one-current.
-/

namespace MinMax.FlatTorus

open Filter Function MeasureTheory Metric Set Topology
open MinMax.MetricCurrent
open scoped Convolution ContDiff ENNReal NNReal RealInnerProductSpace

variable {basis : LatticeBasis}

private noncomputable def torusLipschitzLift
    (f : LipschitzTest (Torus basis)) : LipschitzTest Plane :=
  f.comp (fun p : Plane => (p : Torus basis)) (lipschitzWith_torusProjection basis)

@[simp] private theorem torusLipschitzLift_apply
    (f : LipschitzTest (Torus basis)) (p : Plane) :
    torusLipschitzLift f p = f (p : Torus basis) :=
  rfl

@[simp] private theorem torusLipschitzLift_lipschitzConstant
    (f : LipschitzTest (Torus basis)) :
    (torusLipschitzLift f).lipschitzConstant = f.lipschitzConstant := by
  simp [torusLipschitzLift, LipschitzTest.comp]

private noncomputable def torusSmoothingRadius (n : ℕ) : ℝ :=
  1 / (n + 1 : ℝ)

private theorem torusSmoothingRadius_pos (n : ℕ) : 0 < torusSmoothingRadius n := by
  dsimp [torusSmoothingRadius]
  positivity

private noncomputable def torusSmoothingBump (n : ℕ) : ContDiffBump (0 : Plane) :=
  ⟨torusSmoothingRadius n / 2, torusSmoothingRadius n,
    half_pos (torusSmoothingRadius_pos n), half_lt_self (torusSmoothingRadius_pos n)⟩

private noncomputable def torusSmoothLift
    (f : LipschitzTest (Torus basis)) (n : ℕ) : LipschitzTest Plane :=
  ⟨smoothPlaneLipschitzTest (torusSmoothingBump n) (torusLipschitzLift f),
    f.lipschitzConstant, by
      simpa only [torusLipschitzLift_lipschitzConstant] using
        lipschitzWith_smoothPlaneLipschitzTest
          (torusSmoothingBump n) (torusLipschitzLift f)⟩

@[simp] private theorem torusSmoothLift_lipschitzConstant
    (f : LipschitzTest (Torus basis)) (n : ℕ) :
    (torusSmoothLift f n).lipschitzConstant = f.lipschitzConstant :=
  rfl

private theorem torusSmoothLift_eq_of_coe_eq
    (f : LipschitzTest (Torus basis)) (n : ℕ) {p q : Plane}
    (h : (p : Torus basis) = (q : Torus basis)) :
    torusSmoothLift f n p = torusSmoothLift f n q := by
  change (∫ t, (torusSmoothingBump n).normed volume t •
      f ((p - t : Plane) : Torus basis)) =
    ∫ t, (torusSmoothingBump n).normed volume t •
      f ((q - t : Plane) : Torus basis)
  apply integral_congr_ae
  filter_upwards [] with t
  rw [QuotientAddGroup.mk_sub, QuotientAddGroup.mk_sub, h]

private noncomputable def torusSmoothFunction
    (f : LipschitzTest (Torus basis)) (n : ℕ) : Torus basis → ℝ :=
  Quotient.lift (torusSmoothLift f n)
    (fun _p _q h => torusSmoothLift_eq_of_coe_eq f n (Quotient.sound h))

@[simp] private theorem torusSmoothFunction_coe
    (f : LipschitzTest (Torus basis)) (n : ℕ) (p : Plane) :
    torusSmoothFunction f n (p : Torus basis) = torusSmoothLift f n p :=
  rfl

private theorem continuous_torusSmoothFunction
    (f : LipschitzTest (Torus basis)) (n : ℕ) :
    Continuous (torusSmoothFunction f n) := by
  apply (QuotientAddGroup.isQuotientMap_mk
    (lattice basis).toAddSubgroup).continuous_iff.mpr
  simpa only [Function.comp_def, torusSmoothFunction_coe] using
    (torusSmoothLift f n).lipschitzWith.continuous

/-- The explicit periodic mollification of a torus Lipschitz test. -/
noncomputable def torusSmoothApproximation
    (f : LipschitzTest (Torus basis)) (n : ℕ) : LipschitzTest (Torus basis) where
  toFun := torusSmoothFunction f n
  lipschitzConstant := f.lipschitzConstant
  lipschitzWith := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    by_cases hK : f.lipschitzConstant = 0
    · obtain ⟨p, rfl⟩ := QuotientAddGroup.mk_surjective x
      obtain ⟨q, rfl⟩ := QuotientAddGroup.mk_surjective y
      have hLip := (torusSmoothLift f n).lipschitzWith.dist_le_mul p q
      simpa only [torusSmoothFunction_coe, torusSmoothLift_lipschitzConstant,
        hK, NNReal.coe_zero, zero_mul] using hLip
    · have hK' : 0 < (f.lipschitzConstant : ℝ) := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hK)
      rw [show dist x y = ‖x - y‖ from dist_eq_norm _ _, mul_comm]
      apply (div_le_iff₀ hK').mp
      apply (QuotientAddGroup.le_norm_iff (x := x - y)).mpr
      intro v hv
      apply (div_le_iff₀ hK').mpr
      obtain ⟨p, hp⟩ := QuotientAddGroup.mk_surjective y
      have hpx : ((v + p : Plane) : Torus basis) = x := by
        rw [QuotientAddGroup.mk_add, hv, hp, sub_add_cancel]
      have hLip := (torusSmoothLift f n).lipschitzWith.dist_le_mul (v + p) p
      rw [← hpx, ← hp]
      simpa only [torusSmoothFunction_coe, torusSmoothLift_lipschitzConstant,
        dist_eq_norm, add_sub_cancel_right, mul_comm] using hLip

@[simp] theorem torusSmoothApproximation_coe
    (f : LipschitzTest (Torus basis)) (n : ℕ) (p : Plane) :
    torusSmoothApproximation f n (p : Torus basis) = torusSmoothLift f n p :=
  rfl

theorem contDiff_torusSmoothApproximation
    (f : LipschitzTest (Torus basis)) (n : ℕ) :
    ContDiff ℝ ∞ (fun p : Plane => torusSmoothApproximation f n (p : Torus basis)) := by
  change ContDiff ℝ ∞
    (smoothPlaneLipschitzTest (torusSmoothingBump n) (torusLipschitzLift f))
  exact (torusSmoothingBump n).hasCompactSupport_normed.contDiff_convolution_left _
    (torusSmoothingBump n).contDiff_normed
    (torusLipschitzLift f).lipschitzWith.continuous.locallyIntegrable

private theorem ae_tendsto_fderiv_torusSmoothLift
    (f : LipschitzTest (Torus basis)) :
    ∀ᵐ x ∂(volume : Measure Plane),
      Tendsto (fun n => fderiv ℝ (torusSmoothLift f n) x) atTop
        (𝓝 (fderiv ℝ (torusLipschitzLift f) x)) := by
  let F := torusLipschitzLift f
  have hd : LocallyIntegrable (fderiv ℝ F) volume :=
    (continuous_const (y := (F.lipschitzConstant : ℝ))).locallyIntegrable.mono
      (measurable_fderiv ℝ F).aestronglyMeasurable
      (Eventually.of_forall fun x => by
        simpa only [Real.norm_of_nonneg F.lipschitzConstant.coe_nonneg] using
          norm_fderiv_le_of_lipschitz (x₀ := x) ℝ F.lipschitzWith)
  have hR : Tendsto torusSmoothingRadius atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr
      ⟨tendsto_one_div_add_atTop_nhds_zero_nat,
        Eventually.of_forall torusSmoothingRadius_pos⟩
  filter_upwards [IsUnifLocDoublingMeasure.ae_tendsto_average_norm_sub volume hd 1] with x hx
  have hAvg := hx (fun _ : ℕ => x) torusSmoothingRadius hR
    (Eventually.of_forall fun n =>
      mem_closedBall_self (by linarith [torusSmoothingRadius_pos n]))
  apply tendsto_iff_dist_tendsto_zero.mpr
  refine squeeze_zero (fun _ => dist_nonneg)
    (g := fun n => 2 ^ Module.finrank ℝ Plane *
      ⨍ y in closedBall x (torusSmoothingRadius n),
        ‖fderiv ℝ F y - fderiv ℝ F x‖) (fun n => ?_) ?_
  · rw [dist_eq_norm]
    exact norm_fderiv_smoothPlaneLipschitzTest_sub_le_average
      (torusSmoothingBump n) (by
        dsimp [torusSmoothingBump]
        linarith [torusSmoothingRadius_pos n]) F x
  · simpa only [mul_zero] using
      hAvg.const_mul (2 ^ Module.finrank ℝ Plane)

/-- Every torus Lipschitz scalar test has smooth periodic approximants with
the same recorded Lipschitz constant, uniform convergence, and almost-everywhere
convergence of the derivatives of their periodic lifts. -/
theorem exists_smoothTorusLipschitzTest_approximation_aeDerivative
    (f : LipschitzTest (Torus basis)) :
    ∃ g : ℕ → LipschitzTest (Torus basis),
      (∀ n, ContDiff ℝ ∞ (fun p : Plane => g n (p : Torus basis))) ∧
      (∀ n, (g n).lipschitzConstant = f.lipschitzConstant) ∧
      (∀ᵐ q ∂latticeArea basis,
        Tendsto (fun n => testDerivative (g n) q) atTop
          (𝓝 (testDerivative f q))) ∧
      ∃ ε : ℕ → ℝ, (∀ n, 0 ≤ ε n) ∧ Tendsto ε atTop (𝓝 0) ∧
        ∀ n q, dist (g n q) (f q) ≤ ε n := by
  let g := torusSmoothApproximation f
  refine ⟨g, contDiff_torusSmoothApproximation f, fun _ => rfl, ?_, ?_⟩
  · filter_upwards [ae_torusFractionalLift_all_lattice_translates
      (basis := basis) (ae_tendsto_fderiv_torusSmoothLift f)] with q hq
    have h := hq (0 : lattice basis)
    change Tendsto (fun n => fderiv ℝ (torusSmoothLift f n)
      ((0 : Plane) + torusFractionalLift basis q)) atTop
      (𝓝 (fderiv ℝ (torusLipschitzLift f)
        ((0 : Plane) + torusFractionalLift basis q))) at h
    rw [zero_add] at h
    rw [← coe_torusFractionalLift basis q]
    simp only [g, testDerivative_coe, torusSmoothApproximation_coe]
    change Tendsto (fun n => fderiv ℝ (torusSmoothLift f n)
      (torusFractionalLift basis q)) atTop
      (𝓝 (fderiv ℝ (torusLipschitzLift f)
        (torusFractionalLift basis q)))
    exact h
  · refine ⟨fun n => (f.lipschitzConstant : ℝ) * torusSmoothingRadius n,
      fun n => mul_nonneg f.lipschitzConstant.coe_nonneg
        (torusSmoothingRadius_pos n).le, ?_, ?_⟩
    · simpa [torusSmoothingRadius] using
        tendsto_one_div_add_atTop_nhds_zero_nat.const_mul
          (f.lipschitzConstant : ℝ)
    · intro n q
      obtain ⟨p, rfl⟩ := QuotientAddGroup.mk_surjective q
      simpa [g, torusSmoothApproximation, torusSmoothLift,
        torusSmoothingBump] using
        dist_smoothPlaneLipschitzTest_le
          (torusSmoothingBump n) (torusLipschitzLift f) p

/-- The derivative of the periodic lift of an arbitrary scalar torus function
is measurable when evaluated through the canonical measurable fundamental-domain
lift. -/
theorem measurable_testDerivative (f : Torus basis → ℝ) :
    Measurable (testDerivative f) := by
  rw [show testDerivative f = fun q =>
      fderiv ℝ (fun p : Plane => f (p : Torus basis))
        (torusFractionalLift basis q) by
    funext q
    conv_lhs => rw [← coe_torusFractionalLift basis q]
    rw [testDerivative_coe]]
  exact (measurable_fderiv ℝ (fun p : Plane => f (p : Torus basis))).comp
    (measurable_torusFractionalLift basis)

/-- The derivative of a torus Lipschitz test is bounded everywhere by its
recorded Lipschitz constant. -/
theorem norm_testDerivative_le (f : LipschitzTest (Torus basis)) (q : Torus basis) :
    ‖testDerivative f q‖ ≤ (f.lipschitzConstant : ℝ) := by
  conv_lhs => rw [← coe_torusFractionalLift basis q]
  rw [testDerivative_coe]
  change ‖fderiv ℝ (f.toFun ∘ fun p : Plane => (p : Torus basis))
    (torusFractionalLift basis q)‖ ≤ (f.lipschitzConstant : ℝ)
  simpa only [NNReal.coe_mul, NNReal.coe_one, mul_one] using
    norm_fderiv_le_of_lipschitz (x₀ := torusFractionalLift basis q) ℝ
      (f.lipschitzWith.comp (lipschitzWith_torusProjection basis))

private theorem measurable_torusPlaneWedge
    (π₁ π₂ : LipschitzTest (Torus basis)) :
    Measurable (fun q => planeWedge (testDerivative π₁ q) (testDerivative π₂ q)) := by
  rw [show (fun q => planeWedge (testDerivative π₁ q) (testDerivative π₂ q)) =
      fun q => testDerivative π₁ q (coordinateVector 0) *
          testDerivative π₂ q (coordinateVector 1) -
        testDerivative π₁ q (coordinateVector 1) *
          testDerivative π₂ q (coordinateVector 0) by
    funext q
    rfl]
  have h₁ := measurable_testDerivative (basis := basis) π₁
  have h₂ := measurable_testDerivative (basis := basis) π₂
  exact (((ContinuousLinearMap.apply ℝ ℝ (coordinateVector 0)).measurable.comp h₁).mul
    ((ContinuousLinearMap.apply ℝ ℝ (coordinateVector 1)).measurable.comp h₂)).sub
    (((ContinuousLinearMap.apply ℝ ℝ (coordinateVector 1)).measurable.comp h₁).mul
      ((ContinuousLinearMap.apply ℝ ℝ (coordinateVector 0)).measurable.comp h₂))

private theorem integrable_torusDensity_mul
    (u : Lp ℝ 1 (latticeArea basis)) (f : LipschitzTest (Torus basis)) :
    Integrable (fun q => u q * f q) (latticeArea basis) := by
  let fC : C(Torus basis, ℝ) := ⟨f, f.lipschitzWith.continuous⟩
  exact (L1.integrable_coeFn u).mul_bdd fC.continuous.aestronglyMeasurable
    (Eventually.of_forall fC.norm_coe_le_norm)

/-- The top-degree action of an arbitrary `L¹` torus density on a coefficient
test and two Lipschitz coordinate tests.  All derivatives are taken on the
periodic lifts. -/
noncomputable def torusDensityCurrentAction
    (u : Lp ℝ 1 (latticeArea basis))
    (f π₁ π₂ : LipschitzTest (Torus basis)) : ℝ :=
  ∫ q, u q * f q * planeWedge (testDerivative π₁ q) (testDerivative π₂ q)
    ∂latticeArea basis

/-- The torus top-degree density action satisfies the classical mass estimate. -/
theorem abs_torusDensityCurrentAction_le
    (u : Lp ℝ 1 (latticeArea basis))
    (f π₁ π₂ : LipschitzTest (Torus basis)) :
    |torusDensityCurrentAction u f π₁ π₂| ≤
      (π₁.lipschitzConstant : ℝ) * π₂.lipschitzConstant *
        ∫ q, |u q * f q| ∂latticeArea basis := by
  let K := (π₁.lipschitzConstant : ℝ) * π₂.lipschitzConstant
  have hCoeff := integrable_torusDensity_mul u f
  have hBound (q : Torus basis) :
      |planeWedge (testDerivative π₁ q) (testDerivative π₂ q)| ≤ K :=
    (abs_planeWedge_le _ _).trans (mul_le_mul
      (norm_testDerivative_le π₁ q) (norm_testDerivative_le π₂ q)
      (norm_nonneg _) (by positivity))
  rw [torusDensityCurrentAction, ← integral_const_mul]
  calc
    |∫ q, u q * f q * planeWedge (testDerivative π₁ q) (testDerivative π₂ q)
        ∂latticeArea basis| =
        ‖∫ q, u q * f q * planeWedge (testDerivative π₁ q) (testDerivative π₂ q)
          ∂latticeArea basis‖ := (Real.norm_eq_abs _).symm
    _ ≤ ∫ q, ‖u q * f q *
        planeWedge (testDerivative π₁ q) (testDerivative π₂ q)‖
          ∂latticeArea basis := norm_integral_le_integral_norm _
    _ ≤ ∫ q, K * |u q * f q| ∂latticeArea basis := by
      apply integral_mono_of_nonneg (Eventually.of_forall fun _ => norm_nonneg _)
        (hCoeff.abs.const_mul K)
      filter_upwards [] with q
      rw [Real.norm_eq_abs, abs_mul, mul_comm K]
      exact mul_le_mul_of_nonneg_left (hBound q) (abs_nonneg _)

private theorem continuous_planeWedgePair :
    Continuous (fun p : (Plane →L[ℝ] ℝ) × (Plane →L[ℝ] ℝ) =>
      planeWedge p.1 p.2) := by
  rw [show (fun p : (Plane →L[ℝ] ℝ) × (Plane →L[ℝ] ℝ) =>
      planeWedge p.1 p.2) =
    fun p => p.1 (coordinateVector 0) * p.2 (coordinateVector 1) -
      p.1 (coordinateVector 1) * p.2 (coordinateVector 0) by
    funext p
    rfl]
  fun_prop

private theorem tendsto_planeWedge_left {l : Filter α}
    {a : α → Plane →L[ℝ] ℝ} {A B : Plane →L[ℝ] ℝ}
    (ha : Tendsto a l (𝓝 A)) :
    Tendsto (fun n => planeWedge (a n) B) l (𝓝 (planeWedge A B)) :=
  (continuous_planeWedgePair.tendsto (A, B)).comp
    (ha.prodMk_nhds tendsto_const_nhds)

private theorem tendsto_planeWedge_right {l : Filter α}
    {b : α → Plane →L[ℝ] ℝ} {A B : Plane →L[ℝ] ℝ}
    (hb : Tendsto b l (𝓝 B)) :
    Tendsto (fun n => planeWedge A (b n)) l (𝓝 (planeWedge A B)) :=
  (continuous_planeWedgePair.tendsto (A, B)).comp
    (tendsto_const_nhds.prodMk_nhds hb)

private theorem tendsto_torusDensityCurrentAction_one_left
    (u : Lp ℝ 1 (latticeArea basis))
    (f π : LipschitzTest (Torus basis))
    (g : ℕ → LipschitzTest (Torus basis))
    (hLip : ∀ n, (g n).lipschitzConstant = f.lipschitzConstant)
    (hGrad : ∀ᵐ q ∂latticeArea basis,
      Tendsto (fun n => testDerivative (g n) q) atTop
        (𝓝 (testDerivative f q))) :
    Tendsto (fun n => torusDensityCurrentAction u (LipschitzTest.const 1) (g n) π)
      atTop (𝓝 (torusDensityCurrentAction u (LipschitzTest.const 1) f π)) := by
  rw [show (fun n => torusDensityCurrentAction u (LipschitzTest.const 1) (g n) π) =
      fun n => ∫ q, u q * planeWedge (testDerivative (g n) q) (testDerivative π q)
        ∂latticeArea basis by
    funext n
    simp [torusDensityCurrentAction],
    show torusDensityCurrentAction u (LipschitzTest.const 1) f π =
      ∫ q, u q * planeWedge (testDerivative f q) (testDerivative π q)
        ∂latticeArea basis by simp [torusDensityCurrentAction]]
  apply tendsto_integral_of_dominated_convergence
    (fun q => |u q| * ((f.lipschitzConstant : ℝ) * π.lipschitzConstant))
  · intro n
    exact (L1.integrable_coeFn u).aestronglyMeasurable.mul
      (measurable_torusPlaneWedge (g n) π).aestronglyMeasurable
  · exact (L1.integrable_coeFn u).abs.mul_const _
  · intro n
    filter_upwards [] with q
    rw [Real.norm_eq_abs, abs_mul]
    apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
    exact (abs_planeWedge_le _ _).trans (mul_le_mul
      (by simpa only [hLip n] using norm_testDerivative_le (g n) q)
      (norm_testDerivative_le π q) (norm_nonneg _) (by positivity))
  · filter_upwards [hGrad] with q hq
    exact tendsto_const_nhds.mul (tendsto_planeWedge_left hq)

private theorem tendsto_torusDensityCurrentAction_one_right
    (u : Lp ℝ 1 (latticeArea basis))
    (f π : LipschitzTest (Torus basis))
    (g : ℕ → LipschitzTest (Torus basis))
    (hLip : ∀ n, (g n).lipschitzConstant = π.lipschitzConstant)
    (hGrad : ∀ᵐ q ∂latticeArea basis,
      Tendsto (fun n => testDerivative (g n) q) atTop
        (𝓝 (testDerivative π q))) :
    Tendsto (fun n => torusDensityCurrentAction u (LipschitzTest.const 1) f (g n))
      atTop (𝓝 (torusDensityCurrentAction u (LipschitzTest.const 1) f π)) := by
  rw [show (fun n => torusDensityCurrentAction u (LipschitzTest.const 1) f (g n)) =
      fun n => ∫ q, u q * planeWedge (testDerivative f q) (testDerivative (g n) q)
        ∂latticeArea basis by
    funext n
    simp [torusDensityCurrentAction],
    show torusDensityCurrentAction u (LipschitzTest.const 1) f π =
      ∫ q, u q * planeWedge (testDerivative f q) (testDerivative π q)
        ∂latticeArea basis by simp [torusDensityCurrentAction]]
  apply tendsto_integral_of_dominated_convergence
    (fun q => |u q| * ((f.lipschitzConstant : ℝ) * π.lipschitzConstant))
  · intro n
    exact (L1.integrable_coeFn u).aestronglyMeasurable.mul
      (measurable_torusPlaneWedge f (g n)).aestronglyMeasurable
  · exact (L1.integrable_coeFn u).abs.mul_const _
  · intro n
    filter_upwards [] with q
    rw [Real.norm_eq_abs, abs_mul]
    apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
    exact (abs_planeWedge_le _ _).trans (mul_le_mul
      (norm_testDerivative_le f q)
      (by simpa only [hLip n] using norm_testDerivative_le (g n) q)
      (norm_nonneg _) (by positivity))
  · filter_upwards [hGrad] with q hq
    exact tendsto_const_nhds.mul (tendsto_planeWedge_right hq)

private theorem metricOneCurrent_tendsto_action_of_uniform_coefficient
    (T : MetricOneCurrent (Torus basis))
    (f π : LipschitzTest (Torus basis))
    (g : ℕ → LipschitzTest (Torus basis)) (ε : ℕ → ℝ)
    (hε : Tendsto ε atTop (𝓝 0))
    (hNear : ∀ n q, dist (g n q) (f q) ≤ ε n) :
    Tendsto (fun n => T.action (g n) π) atTop (𝓝 (T.action f π)) := by
  apply tendsto_iff_dist_tendsto_zero.mpr
  apply squeeze_zero (fun _ => dist_nonneg)
    (g := fun n => (π.lipschitzConstant : ℝ) *
      ((T.control : Measure (Torus basis)).real univ * ε n))
  · intro n
    have hEval := T.mass_le ((g n).add (f.smul (-1))) π
    rw [T.add_left, T.smul_left, neg_one_mul, ← sub_eq_add_neg] at hEval
    rw [Real.dist_eq]
    refine hEval.trans (mul_le_mul_of_nonneg_left ?_
      π.lipschitzConstant.coe_nonneg)
    change (∫ q, |(g n).add (f.smul (-1)) q|
      ∂(T.control : Measure (Torus basis))) ≤
        (T.control : Measure (Torus basis)).real univ • ε n
    rw [← integral_const]
    apply integral_mono_of_nonneg (Eventually.of_forall fun _ => abs_nonneg _)
      (integrable_const (ε n))
    filter_upwards [] with q
    change |g n q + -1 * f q| ≤ ε n
    simpa only [Real.dist_eq, neg_one_mul, ← sub_eq_add_neg] using hNear n q
  · simpa only [mul_zero] using
      ((hε.const_mul ((T.control : Measure (Torus basis)).real univ)).const_mul
        (π.lipschitzConstant : ℝ))

/-- For smooth periodic tests, the torus density action on `(1, f, π)` is the
metric one-current represented by its distributional vector-measure boundary. -/
theorem torusDensityCurrentAction_one_eq_of_smooth
    (u : Lp ℝ 1 (latticeArea basis))
    (U : VectorMeasure (Torus basis) Plane) (T : MetricOneCurrent (Torus basis))
    (hU : ∀ (form : SmoothTorusOneForm basis),
      areaDensityBoundary form.val form.property u =
        vectorMeasureOneFormEval U form.val)
    (hT : RepresentsTorusVectorMeasure T U)
    (f π : LipschitzTest (Torus basis))
    (hf : ContDiff ℝ 1 (fun p : Plane => f (p : Torus basis)))
    (hπ : ContDiff ℝ 2 (fun p : Plane => π (p : Torus basis))) :
    torusDensityCurrentAction u (LipschitzTest.const 1) f π = T.action f π := by
  let fC : C(Torus basis, ℝ) := ⟨f, f.lipschitzWith.continuous⟩
  let πC : C(Torus basis, ℝ) := ⟨π, π.lipschitzWith.continuous⟩
  let form : ContinuousOneForm basis := smoothBoundaryOneForm fC πC hπ
  have hform : ContDiff ℝ 1 (fun p : Plane => form (p : Torus basis)) :=
    contDiff_smoothBoundaryOneForm fC πC hf hπ
  calc
    torusDensityCurrentAction u (LipschitzTest.const 1) f π =
        ∫ q, u q * exteriorDerivativeCoefficient form q ∂latticeArea basis := by
      rw [torusDensityCurrentAction]
      apply integral_congr_ae
      filter_upwards [] with q
      rw [exteriorDerivativeCoefficient_smoothBoundaryOneForm fC πC hf hπ q]
      change u q * 1 * planeWedge (testDerivative f q) (testDerivative π q) =
        u q * planeWedge (testDerivative fC q) (testDerivative πC q)
      rw [mul_one]
      change u q * planeWedge (testDerivative f q) (testDerivative π q) =
        u q * planeWedge (testDerivative f q) (testDerivative π q)
      rfl
    _ = areaDensityBoundary form hform u :=
      (areaDensityBoundary_apply form hform u).symm
    _ = vectorMeasureOneFormEval U form := hU ⟨form, hform⟩
    _ = T.action f π := (hT f π hπ).symm

/-- Stokes' identity for the torus density action on arbitrary Lipschitz test
pairs.  The only boundary hypothesis is agreement of the distributional
density boundary with the vector measure represented by the metric current. -/
theorem torusDensityCurrentAction_one_eq_metricOneCurrent
    (u : Lp ℝ 1 (latticeArea basis))
    (U : VectorMeasure (Torus basis) Plane) (T : MetricOneCurrent (Torus basis))
    (hU : ∀ (form : SmoothTorusOneForm basis),
      areaDensityBoundary form.val form.property u =
        vectorMeasureOneFormEval U form.val)
    (hT : RepresentsTorusVectorMeasure T U)
    (f π : LipschitzTest (Torus basis)) :
    torusDensityCurrentAction u (LipschitzTest.const 1) f π = T.action f π := by
  have hSmoothCoordinate (ρ : LipschitzTest (Torus basis))
      (hρ : ContDiff ℝ 2 (fun p : Plane => ρ (p : Torus basis))) :
      torusDensityCurrentAction u (LipschitzTest.const 1) f ρ = T.action f ρ := by
    obtain ⟨g, hgSmooth, hgLip, hgGrad, ε, _, hε, hgNear⟩ :=
      exists_smoothTorusLipschitzTest_approximation_aeDerivative f
    have hArea := tendsto_torusDensityCurrentAction_one_left u f ρ g hgLip hgGrad
    have hCurrent := metricOneCurrent_tendsto_action_of_uniform_coefficient
      T f ρ g ε hε hgNear
    have hEq (n : ℕ) :
        torusDensityCurrentAction u (LipschitzTest.const 1) (g n) ρ =
          T.action (g n) ρ :=
      torusDensityCurrentAction_one_eq_of_smooth u U T hU hT (g n) ρ
        ((hgSmooth n).of_le (by simp)) hρ
    exact tendsto_nhds_unique hArea ((funext hEq) ▸ hCurrent)
  obtain ⟨g, hgSmooth, hgLip, hgGrad, ε, _, hε, hgNear⟩ :=
    exists_smoothTorusLipschitzTest_approximation_aeDerivative π
  have hArea := tendsto_torusDensityCurrentAction_one_right u f π g hgLip hgGrad
  have hPoint (q : Torus basis) : Tendsto (fun n => g n q) atTop (𝓝 (π q)) :=
    tendsto_iff_dist_tendsto_zero.mpr
      (squeeze_zero (fun _ => dist_nonneg) (fun n => hgNear n q) hε)
  have hCurrent := T.coordinate_continuous f g π π.lipschitzConstant
    (fun n => (hgLip n).le) hPoint
  have hEq (n : ℕ) :
      torusDensityCurrentAction u (LipschitzTest.const 1) f (g n) =
        T.action f (g n) :=
    hSmoothCoordinate (g n) ((hgSmooth n).of_le (by simp))
  exact tendsto_nhds_unique hArea ((funext hEq) ▸ hCurrent)

/-- If the distributional boundary of an `L¹` torus density is an integer
rectifiable vector measure, its top-dimensional metric boundary is the
intrinsic rectifiable metric one-current on every Lipschitz test pair. -/
theorem torusDensityCurrentAction_one_eq_rectifiableBoundary
    (u : Lp ℝ 1 (latticeArea basis)) (R : TorusIntegerRectifiableOne basis)
    (hR : ∀ (form : SmoothTorusOneForm basis),
      areaDensityBoundary form.val form.property u =
        vectorMeasureOneFormEval R.toVectorMeasure form.val)
    (f π : LipschitzTest (Torus basis)) :
    torusDensityCurrentAction u (LipschitzTest.const 1) f π =
      R.metricOneCurrent.action f π :=
  torusDensityCurrentAction_one_eq_metricOneCurrent u R.toVectorMeasure
    R.metricOneCurrent hR R.metricOneCurrent_represents f π

end MinMax.FlatTorus
