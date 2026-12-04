import MinMax.FlatTorus.PlanarMetricAreaCurrent
import Mathlib.Analysis.Calculus.BumpFunction.SmoothApprox
import Mathlib.Analysis.Calculus.Rademacher
import Mathlib.MeasureTheory.Covering.DensityTheorem

/-! # Mollification of Lipschitz planar current tests -/

namespace MinMax.MetricCurrent

open Filter FlatTorus MeasureTheory Metric Set Topology
open scoped Convolution ContDiff ENNReal NNReal

/-- Convolution of a scalar planar test with a normalized smooth bump. -/
noncomputable def smoothPlaneLipschitzTest (φ : ContDiffBump (0 : Plane))
    (f : LipschitzTest Plane) : Plane → ℝ :=
  φ.normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] f

private theorem continuous_smoothPlaneLipschitzTest_integrand
    (φ : ContDiffBump (0 : Plane)) (f : LipschitzTest Plane) (x : Plane) :
    Continuous (fun t => φ.normed volume t • f (x - t)) :=
  φ.continuous_normed.smul (f.lipschitzWith.continuous.comp (continuous_const.sub continuous_id))

private theorem integrable_smoothPlaneLipschitzTest_integrand
    (φ : ContDiffBump (0 : Plane)) (f : LipschitzTest Plane) (x : Plane) :
    Integrable (fun t => φ.normed volume t • f (x - t)) := by
  apply (continuous_smoothPlaneLipschitzTest_integrand φ f x).integrable_of_hasCompactSupport
  exact φ.hasCompactSupport_normed.smul_right

/-- Smooth regularization preserves the Lipschitz constant of a test. -/
theorem lipschitzWith_smoothPlaneLipschitzTest
    (φ : ContDiffBump (0 : Plane)) (f : LipschitzTest Plane) :
    LipschitzWith f.lipschitzConstant (smoothPlaneLipschitzTest φ f) := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  change dist (∫ t, φ.normed volume t • f (x - t))
    (∫ t, φ.normed volume t • f (y - t)) ≤ _
  rw [dist_eq_norm, ← integral_sub (integrable_smoothPlaneLipschitzTest_integrand φ f x)
    (integrable_smoothPlaneLipschitzTest_integrand φ f y)]
  let c := (f.lipschitzConstant : ℝ) * dist x y
  have hInt := φ.integrable_normed.mul_const (μ := volume) c
  calc
    _ ≤ ∫ t, φ.normed volume t * c := by
      refine norm_integral_le_of_norm_le hInt (Eventually.of_forall fun t => ?_)
      rw [← smul_sub, norm_smul, Real.norm_of_nonneg (φ.nonneg_normed t), ← dist_eq_norm]
      have h := f.lipschitzWith.dist_le_mul (x - t) (y - t)
      rw [dist_sub_right] at h
      exact mul_le_mul_of_nonneg_left h (φ.nonneg_normed t)
    _ = _ := by rw [integral_mul_const, φ.integral_normed, one_mul]

/-- Smooth regularization changes a Lipschitz test by at most the
product of its Lipschitz constant and the bump radius. -/
theorem dist_smoothPlaneLipschitzTest_le
    (φ : ContDiffBump (0 : Plane)) (f : LipschitzTest Plane) (x : Plane) :
    dist (smoothPlaneLipschitzTest φ f x) (f x) ≤ f.lipschitzConstant * φ.rOut := by
  refine φ.dist_normed_convolution_le f.lipschitzWith.continuous.aestronglyMeasurable
    (μ := volume) (fun y hy => ?_)
  exact (f.lipschitzWith.dist_le_mul y x).trans (mul_le_mul_of_nonneg_left hy.le f.lipschitzConstant.coe_nonneg)

/-- Mollifying a Lipschitz test convolves its almost-everywhere derivative
with the same normalized bump. -/
theorem fderiv_smoothPlaneLipschitzTest
    (φ : ContDiffBump (0 : Plane)) (f : LipschitzTest Plane) (x : Plane) :
    fderiv ℝ (smoothPlaneLipschitzTest φ f) x =
      ∫ t, φ.normed volume t • fderiv ℝ f (x - t) := by
  let κ := φ.normed volume
  let D (t : Plane) := κ t • fderiv ℝ f (x - t)
  change fderiv ℝ (fun y : Plane => ∫ t, κ t • f (y - t)) x = ∫ t, D t
  apply HasFDerivAt.fderiv
  have hMeas : AEStronglyMeasurable D volume := by
    have hd : Measurable (fun t : Plane => fderiv ℝ f (x - t)) :=
      (measurable_fderiv ℝ f).comp (measurable_const.sub measurable_id)
    exact φ.continuous_normed.aestronglyMeasurable.smul hd.aestronglyMeasurable
  have hVel : ∀ᵐ t ∂(volume : Measure Plane), DifferentiableAt ℝ f (x - t) :=
    (volume.measurePreserving_sub_left x).quasiMeasurePreserving.ae
      (f.lipschitzWith.ae_differentiableAt (μ := volume))
  refine (hasFDerivAt_integral_of_dominated_loc_of_lip' (s := univ) (μ := volume)
    (F := fun y t => κ t • f (y - t)) (F' := D)
    (bound := fun t => κ t * (f.lipschitzConstant : ℝ)) univ_mem
    (fun y _ => (continuous_smoothPlaneLipschitzTest_integrand φ f y).aestronglyMeasurable)
    (integrable_smoothPlaneLipschitzTest_integrand φ f x) hMeas ?_
    (φ.integrable_normed.mul_const _) ?_).2
  · filter_upwards [] with t
    intro y _
    rw [← smul_sub, norm_smul, Real.norm_of_nonneg (φ.nonneg_normed t), ← dist_eq_norm,
      ← dist_eq_norm, mul_assoc]
    have hr := f.lipschitzWith.dist_le_mul (y - t) (x - t)
    rw [dist_sub_right] at hr
    exact mul_le_mul_of_nonneg_left hr (φ.nonneg_normed t)
  · filter_upwards [hVel] with t ht
    have h := ht.hasFDerivAt.comp x ((hasFDerivAt_id x).sub_const t)
    have hEq : (κ t • (f.toFun ∘ fun y : Plane => y - t)) =
        (fun y => κ t • f (y - t)) := rfl
    rw [← hEq]
    simpa only [id_eq, ContinuousLinearMap.comp_id] using h.const_smul (κ t)

/-- The derivative error of normalized mollification is controlled by a
fixed multiple of the average oscillation of the original derivative. -/
theorem norm_fderiv_smoothPlaneLipschitzTest_sub_le_average
    (φ : ContDiffBump (0 : Plane)) (hφ : φ.rOut ≤ 2 * φ.rIn)
    (f : LipschitzTest Plane) (x : Plane) :
    ‖fderiv ℝ (smoothPlaneLipschitzTest φ f) x - fderiv ℝ f x‖ ≤
      2 ^ Module.finrank ℝ Plane *
        ⨍ y in closedBall x φ.rOut, ‖fderiv ℝ f y - fderiv ℝ f x‖ := by
  let κ := φ.normed volume
  let D := fderiv ℝ f
  let g (y : Plane) := ‖D y - D x‖
  let C : ℝ := 2 ^ Module.finrank ℝ Plane
  let S := closedBall (0 : Plane) φ.rOut
  have hMeas : Measurable D := measurable_fderiv ℝ f
  have hg : Measurable g := (hMeas.sub measurable_const).norm
  have hDf (y : Plane) : ‖D y‖ ≤ (f.lipschitzConstant : ℝ) :=
    norm_fderiv_le_of_lipschitz ℝ f.lipschitzWith
  have hInt : Integrable (fun t => κ t • D (x - t)) :=
    φ.integrable_normed.smul_bdd (f.lipschitzConstant : ℝ)
      (hMeas.comp (measurable_const.sub measurable_id)).aestronglyMeasurable
      (Eventually.of_forall fun t => hDf (x - t))
  have hConst : Integrable (fun t => κ t • D x) := φ.integrable_normed.smul_const _
  have hMean : (∫ t, κ t • D x) = D x := by
    rw [integral_smul_const, show (∫ t, κ t) = 1 from φ.integral_normed, one_smul]
  have hDiff : fderiv ℝ (smoothPlaneLipschitzTest φ f) x - D x =
      ∫ t, κ t • (D (x - t) - D x) := by
    calc
      _ = (∫ t, κ t • D (x - t)) - (∫ t, κ t • D x) := by
        rw [fderiv_smoothPlaneLipschitzTest, hMean]
      _ = _ := by
        rw [← integral_sub hInt hConst]
        exact integral_congr_ae (Eventually.of_forall fun t => (smul_sub (κ t) (D (x - t)) (D x)).symm)
  have hSupp : ∀ t ∉ S, κ t • (D (x - t) - D x) = 0 := by
    intro t ht
    have ht' : t ∉ Function.support κ := by
      rw [φ.support_normed_eq]
      exact fun hb => ht (ball_subset_closedBall hb)
    rw [Function.notMem_support.mp ht', zero_smul]
  have hgI : IntegrableOn (fun t => g (x - t)) S := by
    have : IsFiniteMeasure ((volume : Measure Plane).restrict S) :=
      ⟨by simp [S, measure_closedBall_lt_top]⟩
    apply Integrable.of_bound (hg.comp (measurable_const.sub measurable_id)).aestronglyMeasurable
      (2 * (f.lipschitzConstant : ℝ))
    exact Eventually.of_forall fun t => by
      change ‖‖D (x - t) - D x‖‖ ≤ _
      rw [Real.norm_of_nonneg (norm_nonneg _)]
      exact (norm_sub_le _ _).trans (by linarith [hDf (x - t), hDf x])
  have hMP := (volume : Measure Plane).measurePreserving_sub_left x
  have hIso : Isometry (fun t : Plane => x - t) := Isometry.of_dist_eq fun y z => by
    rw [dist_eq_norm, dist_eq_norm, show x - y - (x - z) = -(y - z) by abel, norm_neg]
  have hEmb : MeasurableEmbedding (fun t : Plane => x - t) :=
    hIso.isClosedEmbedding.measurableEmbedding
  have hPre : (fun t : Plane => x - t) ⁻¹' closedBall x φ.rOut = S := by
    ext t
    simp [S, dist_eq_norm]
  have hVol : (volume : Measure Plane).real S = volume.real (closedBall x φ.rOut) := by
    rw [← hPre, measureReal_def, measureReal_def,
      ← Measure.map_apply hMP.measurable measurableSet_closedBall, hMP.map_eq]
  rw [hDiff, ← setIntegral_eq_integral_of_forall_compl_eq_zero hSupp]
  calc
    _ ≤ ∫ t in S, (C / volume.real S) * g (x - t) := by
      refine norm_integral_le_of_norm_le (hgI.const_mul _) (Eventually.of_forall fun t => ?_)
      rw [norm_smul, Real.norm_of_nonneg (φ.nonneg_normed t)]
      exact mul_le_mul_of_nonneg_right (φ.normed_le_div_measure_closedBall_rOut volume 2 hφ t)
        (norm_nonneg _)
    _ = _ := by
      rw [integral_const_mul, hVol, ← hPre, hMP.setIntegral_preimage_emb hEmb,
        setAverage_eq, smul_eq_mul, div_eq_mul_inv, mul_assoc]

/-- A planar Lipschitz test has smooth approximants with the same
Lipschitz bound and with derivatives converging almost everywhere. -/
theorem exists_smoothPlanarLipschitzTest_approximation (f : LipschitzTest Plane) :
    ∃ g : ℕ → LipschitzTest Plane, (∀ n, ContDiff ℝ ∞ (g n : Plane → ℝ)) ∧
      (∀ n, (g n).lipschitzConstant = f.lipschitzConstant) ∧
      (∀ᵐ x ∂(volume : Measure Plane),
        Tendsto (fun n => fderiv ℝ (g n) x) atTop (𝓝 (fderiv ℝ f x))) ∧
      ∃ ε : ℕ → ℝ, (∀ n, 0 ≤ ε n) ∧ Tendsto ε atTop (𝓝 0) ∧
        ∀ n x, dist (g n x) (f x) ≤ ε n := by
  let r (n : ℕ) : ℝ := 1 / (n + 1 : ℝ)
  have hr (n : ℕ) : 0 < r n := by dsimp [r]; positivity
  let φ (n : ℕ) : ContDiffBump (0 : Plane) := ⟨r n / 2, r n, half_pos (hr n), half_lt_self (hr n)⟩
  let g (n : ℕ) : LipschitzTest Plane := ⟨smoothPlaneLipschitzTest (φ n) f,
    f.lipschitzConstant, lipschitzWith_smoothPlaneLipschitzTest (φ n) f⟩
  refine ⟨g, fun n => (φ n).hasCompactSupport_normed.contDiff_convolution_left _
    (φ n).contDiff_normed f.lipschitzWith.continuous.locallyIntegrable, fun _ => rfl, ?_, ?_⟩
  · have hd : LocallyIntegrable (fderiv ℝ f) volume :=
      (continuous_const (y := (f.lipschitzConstant : ℝ))).locallyIntegrable.mono
        (measurable_fderiv ℝ f).aestronglyMeasurable (Eventually.of_forall fun x => by
          simpa only [Real.norm_of_nonneg f.lipschitzConstant.coe_nonneg] using
            norm_fderiv_le_of_lipschitz (x₀ := x) ℝ f.lipschitzWith)
    have hR : Tendsto r atTop (𝓝[>] 0) := tendsto_nhdsWithin_iff.mpr
      ⟨tendsto_one_div_add_atTop_nhds_zero_nat, Eventually.of_forall hr⟩
    filter_upwards [IsUnifLocDoublingMeasure.ae_tendsto_average_norm_sub volume hd 1] with x h
    have hAvg := h (fun _ : ℕ => x) r hR
      (Eventually.of_forall fun n => mem_closedBall_self (by linarith [hr n]))
    apply tendsto_iff_dist_tendsto_zero.mpr
    refine squeeze_zero (fun _ => dist_nonneg)
      (g := fun n => 2 ^ Module.finrank ℝ Plane *
        ⨍ y in closedBall x (r n), ‖fderiv ℝ f y - fderiv ℝ f x‖) (fun n => ?_) ?_
    · rw [dist_eq_norm]
      exact norm_fderiv_smoothPlaneLipschitzTest_sub_le_average (φ n) (by dsimp [φ]; linarith) f x
    · simpa only [mul_zero] using hAvg.const_mul (2 ^ Module.finrank ℝ Plane)
  · refine ⟨fun n => (f.lipschitzConstant : ℝ) * r n,
      fun n => mul_nonneg f.lipschitzConstant.coe_nonneg (hr n).le, ?_,
      fun n x => dist_smoothPlaneLipschitzTest_le (φ n) f x⟩
    simpa only [mul_zero] using tendsto_one_div_add_atTop_nhds_zero_nat.const_mul (f.lipschitzConstant : ℝ)

end MinMax.MetricCurrent
