import MinMax.FlatTorus.QuotientRelativeMetricCurrentContinuity
import Mathlib.Analysis.BoundedVariation
import Mathlib.Analysis.Calculus.BumpFunction.SmoothApprox
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.MeasureTheory.Function.ContinuousMapDense

/-! # Metric interval actions with integrable multiplicity -/

namespace MinMax.MetricCurrent

open Filter MeasureTheory Metric Set Topology
open scoped Convolution ContDiff ENNReal NNReal

private theorem exists_lipschitzTest_integral_sub_le {a b : ℝ} {w : ℝ → ℝ}
    (hw : Integrable w (volume.restrict (Ioc a b))) {ε : ℝ} (hε : 0 < ε) :
    ∃ f : LipschitzTest ℝ, (∫ t in Ioc a b, ‖w t - f t‖) ≤ ε := by
  let μ := (volume : Measure ℝ).restrict (Ioc a b)
  let δ := ε / (2 * (μ.real univ + 1))
  have hδ : 0 < δ := by dsimp [δ]; positivity
  obtain ⟨g, hgSupp, hgNear, hg, hgInt⟩ := hw.exists_hasCompactSupport_integral_sub_le (half_pos hε)
  have hgUC := hgSupp.uniformContinuous_of_continuous hg
  obtain ⟨r, hr, hrNear⟩ := Metric.uniformContinuous_iff.mp hgUC δ hδ
  let φ : ContDiffBump (0 : ℝ) := ⟨r / 2, r, half_pos hr, half_lt_self hr⟩
  let h := φ.normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] g
  have hhSupp : HasCompactSupport h :=
    φ.hasCompactSupport_normed.convolution (ContinuousLinearMap.lsmul ℝ ℝ) hgSupp
  have hh : ContDiff ℝ ∞ h :=
    φ.hasCompactSupport_normed.contDiff_convolution_left _ φ.contDiff_normed hg.locallyIntegrable
  obtain ⟨K, hK⟩ := hh.lipschitzWith_of_hasCompactSupport hhSupp (by simp)
  have hNear (x : ℝ) : ‖g x - h x‖ ≤ δ := by
    rw [← dist_eq_norm, dist_comm]
    exact φ.dist_normed_convolution_le hg.aestronglyMeasurable
      (fun y hy => (hrNear hy).le)
  have hInt : Integrable h μ := hh.continuous.integrable_of_hasCompactSupport hhSupp
  have he : (∫ t, ‖g t - h t‖ ∂μ) ≤ μ.real univ * δ := by
    change (∫ t, ‖g t - h t‖ ∂μ) ≤ μ.real univ • δ
    rw [← integral_const]
    exact integral_mono (hgInt.sub hInt).norm (integrable_const δ) hNear
  refine ⟨⟨h, K, hK⟩, ?_⟩
  change (∫ t, ‖w t - h t‖ ∂μ) ≤ ε
  have hsum : (∫ t, ‖w t - h t‖ ∂μ) ≤
      ∫ t, ‖w t - g t‖ + ‖g t - h t‖ ∂μ := by
    apply integral_mono (hw.sub hInt).norm ((hw.sub hgInt).norm.add (hgInt.sub hInt).norm)
    intro t
    change ‖w t - h t‖ ≤ ‖w t - g t‖ + ‖g t - h t‖
    rw [show w t - h t = (w t - g t) + (g t - h t) by ring]
    exact norm_add_le _ _
  have hδBound : μ.real univ * δ ≤ ε / 2 := by
    dsimp [δ]
    rw [← mul_div_assoc, div_le_iff₀ (by positivity : 0 < 2 * (μ.real univ + 1))]
    linarith
  have h₁ : Integrable (fun t => ‖w t - g t‖) μ := (hw.sub hgInt).norm
  have h₂ : Integrable (fun t => ‖g t - h t‖) μ := (hgInt.sub hInt).norm
  rw [integral_add h₁ h₂] at hsum
  exact hsum.trans (by linarith)

private theorem abs_intervalDerivativePairing_sub_le {a b : ℝ} {w v : ℝ → ℝ}
    (hw : Integrable w (volume.restrict (Ioc a b))) (hv : Integrable v (volume.restrict (Ioc a b)))
    (π : LipschitzTest ℝ) :
    |(∫ t in Ioc a b, w t * deriv π t) - ∫ t in Ioc a b, v t * deriv π t| ≤
      (π.lipschitzConstant : ℝ) * ∫ t in Ioc a b, ‖w t - v t‖ := by
  have hMeas := (measurable_deriv (π : ℝ → ℝ)).aestronglyMeasurable
    (μ := volume.restrict (Ioc a b))
  have hBound : ∀ᵐ t ∂volume.restrict (Ioc a b), ‖deriv π t‖ ≤ (π.lipschitzConstant : ℝ) :=
    Eventually.of_forall fun _ => norm_deriv_le_of_lipschitz π.lipschitzWith
  rw [← integral_sub (hw.mul_bdd hMeas hBound) (hv.mul_bdd hMeas hBound)]
  simp_rw [← sub_mul, ← Real.norm_eq_abs, ← integral_const_mul]
  refine norm_integral_le_of_norm_le ((hw.sub hv).norm.const_mul _) ?_
  exact hBound.mono fun t ht => (norm_mul _ _).trans_le
    (mul_comm ‖w t - v t‖ _ ▸ mul_le_mul_of_nonneg_left ht (norm_nonneg _))

/-- Derivatives of pointwise convergent Lipschitz functions with uniformly
bounded Lipschitz constants converge against every integrable interval weight. -/
theorem tendsto_intervalDerivativePairing_of_pointwise
    {a b : ℝ} (hab : a ≤ b) (w : ℝ → ℝ) (hw : Integrable w (volume.restrict (Ioc a b)))
    (π : ℕ → LipschitzTest ℝ) (πlim : LipschitzTest ℝ) (K : ℝ≥0)
    (hK : ∀ n, (π n).lipschitzConstant ≤ K)
    (hπ : ∀ x, Tendsto (fun n => π n x) atTop (𝓝 (πlim x))) :
    Tendsto (fun n => ∫ t in Ioc a b, w t * deriv (π n) t) atTop
      (𝓝 (∫ t in Ioc a b, w t * deriv πlim t)) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  let C := max K πlim.lipschitzConstant
  let δ := ε / (3 * ((C : ℝ) + 1))
  have hδ : 0 < δ := by dsimp [δ]; positivity
  obtain ⟨f, hF⟩ := exists_lipschitzTest_integral_sub_le hw hδ
  have hf : Integrable f (volume.restrict (Ioc a b)) :=
    (f.lipschitzWith.continuous.intervalIntegrable a b).1
  have hApp := tendsto_intervalCurrentAction_of_pointwise_of_lipschitzConstant_le hab f π πlim K hK hπ
  simp only [intervalCurrentAction, intervalIntegral.integral_of_le hab] at hApp
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hApp (ε / 3) (by positivity)
  have hδBound : (C : ℝ) * δ ≤ ε / 3 := by
    dsimp [δ]
    rw [← mul_div_assoc, div_le_iff₀ (by positivity : 0 < 3 * ((C : ℝ) + 1))]
    linarith
  have hBound (p : LipschitzTest ℝ) (hp : p.lipschitzConstant ≤ C) :
      dist (∫ t in Ioc a b, w t * deriv p t) (∫ t in Ioc a b, f t * deriv p t) ≤ ε / 3 := by
    rw [Real.dist_eq]
    exact (abs_intervalDerivativePairing_sub_le hw hf p).trans
      ((mul_le_mul (by exact_mod_cast hp) hF (integral_nonneg fun _ => norm_nonneg _) (by positivity)).trans hδBound)
  refine ⟨N, fun n hn => ?_⟩
  have hFirst := hBound (π n) ((hK n).trans (le_max_left _ _))
  have hLast := (dist_comm _ _).le.trans (hBound πlim (le_max_right _ _))
  calc
    _ ≤ dist (∫ t in Ioc a b, w t * deriv (π n) t) (∫ t in Ioc a b, f t * deriv (π n) t) +
        dist (∫ t in Ioc a b, f t * deriv (π n) t) (∫ t in Ioc a b, w t * deriv πlim t) := dist_triangle _ _ _
    _ ≤ dist (∫ t in Ioc a b, w t * deriv (π n) t) (∫ t in Ioc a b, f t * deriv (π n) t) +
        (dist (∫ t in Ioc a b, f t * deriv (π n) t) (∫ t in Ioc a b, f t * deriv πlim t) +
          dist (∫ t in Ioc a b, f t * deriv πlim t) (∫ t in Ioc a b, w t * deriv πlim t)) :=
      add_le_add (le_refl _) (dist_triangle _ _ _)
    _ < ε := by linarith [hN n hn]

private theorem integrable_weight_mul_lipschitzTest {a b : ℝ} {w : ℝ → ℝ}
    (hw : Integrable w (volume.restrict (Ioc a b))) (f : LipschitzTest ℝ) :
    Integrable (fun t => w t * f t) (volume.restrict (Ioc a b)) := by
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := a) (b := b)).exists_bound_of_continuousOn
    f.lipschitzWith.continuous.continuousOn
  refine hw.mul_bdd (c := C) f.lipschitzWith.continuous.aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioc] with t ht
  exact hC t (Ioc_subset_Icc_self ht)

private theorem integrable_weight_mul_deriv {μ : Measure ℝ} {w : ℝ → ℝ}
    (hw : Integrable w μ) (π : LipschitzTest ℝ) :
    Integrable (fun t => w t * deriv π t) μ :=
  hw.mul_bdd (measurable_deriv (π : ℝ → ℝ)).aestronglyMeasurable
    (Eventually.of_forall fun _ => norm_deriv_le_of_lipschitz π.lipschitzWith)

/-- The interval current with an integrable signed multiplicity on its
parameters. This includes the restriction of an interval to a measurable
set of parameters by using its indicator as multiplicity. -/
noncomputable def weightedIntervalMetricOneCurrent {a b : ℝ} (hab : a ≤ b)
    (w : ℝ → ℝ) (hw : Integrable w (volume.restrict (Ioc a b))) :
    MetricOneCurrent ℝ where
  action f π := ∫ t in Ioc a b, (w t * f t) * deriv π t
  control := ⟨(volume.restrict (Ioc a b)).withDensity (fun t => ENNReal.ofReal |w t|),
    isFiniteMeasure_withDensity_ofReal hw.abs.2⟩
  add_left f g π := by
    simp only [LipschitzTest.coe_add, mul_add, add_mul]
    exact integral_add (integrable_weight_mul_deriv (integrable_weight_mul_lipschitzTest hw f) π)
      (integrable_weight_mul_deriv (integrable_weight_mul_lipschitzTest hw g) π)
  smul_left c f π := by
    rw [← integral_const_mul]
    apply integral_congr_ae
    filter_upwards [] with t
    change w t * (c * f t) * deriv π t = c * (w t * f t * deriv π t)
    ring
  add_right f π ρ := by
    have hπ := π.lipschitzWith.ae_differentiableAt_real.filter_mono
      (ae_mono (Measure.restrict_le_self (s := Ioc a b)))
    have hρ := ρ.lipschitzWith.ae_differentiableAt_real.filter_mono
      (ae_mono (Measure.restrict_le_self (s := Ioc a b)))
    rw [← integral_add (integrable_weight_mul_deriv (integrable_weight_mul_lipschitzTest hw f) π)
      (integrable_weight_mul_deriv (integrable_weight_mul_lipschitzTest hw f) ρ)]
    apply integral_congr_ae
    filter_upwards [hπ, hρ] with t hp hq
    change w t * f t * deriv (π.toFun + ρ.toFun) t =
      w t * f t * deriv π t + w t * f t * deriv ρ t
    rw [deriv_add hp hq, mul_add]
  smul_right c f π := by
    simp only [LipschitzTest.coe_smul, deriv_const_mul_field]
    simp_rw [mul_left_comm (w _ * f _) c, integral_const_mul]
  locality f π c U hU hπ hf := by
    apply integral_eq_zero_of_ae
    filter_upwards [] with t
    by_cases ht : f t = 0
    · simp [ht]
    · have hEq : π =ᶠ[𝓝 t] fun _ => c :=
        (hU.eventually_mem (hf t ht)).mono fun s hs => hπ s hs
      simp [hEq.deriv_eq]
  coordinate_continuous f π πlim K hK hπ :=
    tendsto_intervalDerivativePairing_of_pointwise hab (fun t => w t * f t)
      (integrable_weight_mul_lipschitzTest hw f) π πlim K hK hπ
  mass_le f π := by
    have hEval := abs_intervalDerivativePairing_sub_le (integrable_weight_mul_lipschitzTest hw f)
      (v := fun _ => 0) (integrable_zero _ _ _) π
    simp only [FiniteMeasure.toMeasure_mk]
    rw [integral_withDensity_eq_integral_toReal_smul₀ hw.abs.aemeasurable.ennreal_ofReal
      (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top) (fun t => |f t|)]
    simpa only [zero_mul, integral_zero, sub_zero, ENNReal.toReal_ofReal (abs_nonneg _),
      smul_eq_mul, Real.norm_eq_abs, abs_mul] using hEval

end MinMax.MetricCurrent
