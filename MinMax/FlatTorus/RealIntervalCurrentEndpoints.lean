import MinMax.FlatTorus.RealLipschitzTestSmoothing
import MinMax.FlatTorus.QuotientRelativeMetricCurrentContinuity
import Mathlib.Analysis.Calculus.MeanValue

/-! # Scalar pushforward of an oriented interval current -/

namespace MinMax.MetricCurrent

open Filter Function MeasureTheory Set Topology
open scoped ContDiff NNReal Interval

private theorem intervalCurrentAction_comp_real_of_smooth
    (g : ℝ → ℝ) {K : ℝ≥0} (hg : LipschitzWith K g) (hRange : ∀ t, g t ∈ Icc (0 : ℝ) 1)
    (f π : LipschitzTest ℝ) (hπ : ContDiff ℝ 1 (π : ℝ → ℝ)) :
    intervalCurrentAction 0 1 (f.comp g hg) (π.comp g hg) = intervalCurrentAction (g 0) (g 1) f π := by
  let ψ (t : ℝ) := f t * deriv π t
  let F (x : ℝ) := ∫ t in (0 : ℝ)..x, ψ t
  have hψ : Continuous ψ := f.lipschitzWith.continuous.mul (hπ.continuous_deriv (by norm_num))
  have hF (x : ℝ) : HasDerivAt F (ψ x) x :=
    intervalIntegral.integral_hasDerivAt_right (hψ.intervalIntegrable _ _)
      hψ.aestronglyMeasurable.stronglyMeasurableAtFilter hψ.continuousAt
  obtain ⟨M, hM⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_bound_of_continuousOn hψ.continuousOn
  let C : ℝ≥0 := Real.toNNReal M
  have hMpos : 0 ≤ M := (norm_nonneg _).trans (hM 0 (by norm_num))
  have hFLip : LipschitzOnWith C F (Icc 0 1) := by
    apply (convex_Icc (0 : ℝ) 1).lipschitzOnWith_of_nnnorm_hasDerivWithin_le
      (fun t _ => (hF t).hasDerivWithinAt)
    intro t ht
    rw [← NNReal.coe_le_coe, coe_nnnorm, Real.coe_toNNReal M hMpos]
    exact hM t ht
  have hFGLip : LipschitzOnWith (C * K) (F ∘ g) [[(0 : ℝ), 1]] :=
    hFLip.comp hg.lipschitzOnWith (fun t _ => hRange t)
  have hFTC := hFGLip.absolutelyContinuousOnInterval.integral_deriv_eq_sub
  have hIntegrands : ∀ᵐ t ∂(volume : Measure ℝ),
      (f.comp g hg) t * deriv ((π.comp g hg : LipschitzTest ℝ) : ℝ → ℝ) t = deriv (F ∘ g) t := by
    filter_upwards [hg.ae_differentiableAt_real] with t ht
    have hder := ((hF (g t)).comp t ht.hasDerivAt).deriv
    have hπder := (((hπ.differentiable (by norm_num) (g t)).hasDerivAt).comp t ht.hasDerivAt).deriv
    change f (g t) * deriv ((π : ℝ → ℝ) ∘ g) t = deriv (F ∘ g) t
    rw [hπder, hder]
    dsimp only [ψ]
    ring
  have hPrim : F (g 1) - F (g 0) = ∫ t in g 0..g 1, ψ t := by
    have h := intervalIntegral.integral_add_adjacent_intervals (hψ.intervalIntegrable (μ := volume) 0 (g 0))
      (hψ.intervalIntegrable (μ := volume) (g 0) (g 1))
    change F (g 0) + (∫ t in g 0..g 1, ψ t) = F (g 1) at h
    linarith only [h]
  unfold intervalCurrentAction
  rw [intervalIntegral.integral_congr_ae (hIntegrands.mono fun _ h _ => h), hFTC]
  exact hPrim

/-- Pushing the full oriented interval along a Lipschitz map to the real
line gives the signed interval between the image endpoints. -/
theorem intervalCurrentAction_comp_real
    (g : ℝ → ℝ) {K : ℝ≥0} (hg : LipschitzWith K g) (hRange : ∀ t, g t ∈ Icc (0 : ℝ) 1)
    (f π : LipschitzTest ℝ) :
    intervalCurrentAction 0 1 (f.comp g hg) (π.comp g hg) = intervalCurrentAction (g 0) (g 1) f π := by
  obtain ⟨ρ, hSmooth, hLip, hPoint⟩ := exists_smoothRealLipschitzTest_approximation π
  have hLeft := tendsto_intervalCurrentAction_of_pointwise_of_lipschitzConstant_le zero_le_one
    (f.comp g hg) (fun n => (ρ n).comp g hg) (π.comp g hg) (π.lipschitzConstant * K)
    (fun n => by change (ρ n).lipschitzConstant * K ≤ _; rw [hLip n]) (fun t => hPoint (g t))
  have hRight : Tendsto (fun n => intervalCurrentAction (g 0) (g 1) f (ρ n)) atTop
      (𝓝 (intervalCurrentAction (g 0) (g 1) f π)) := by
    by_cases h : g 0 ≤ g 1
    · exact tendsto_intervalCurrentAction_of_pointwise_of_lipschitzConstant_le h f ρ π
        π.lipschitzConstant (fun n => le_of_eq (hLip n)) hPoint
    · have hLim := tendsto_intervalCurrentAction_of_pointwise_of_lipschitzConstant_le (le_of_not_ge h)
        f ρ π π.lipschitzConstant (fun n => le_of_eq (hLip n)) hPoint
      simpa only [intervalCurrentAction, ← intervalIntegral.integral_symm] using hLim.neg
  exact tendsto_nhds_unique hLeft (hRight.congr fun n =>
    (intervalCurrentAction_comp_real_of_smooth g hg hRange f (ρ n) ((hSmooth n).of_le (by simp))).symm)

end MinMax.MetricCurrent
