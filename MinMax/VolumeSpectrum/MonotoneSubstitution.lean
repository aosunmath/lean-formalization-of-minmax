import MinMax.VolumeSpectrum.LipschitzArcLength
import Mathlib.Analysis.Calculus.FDeriv.Measurable
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.RieszMarkovKakutani.Real

/-!
# Monotone substitution for Lipschitz parameters

A monotone Lipschitz change of parameter takes the measure with density
its derivative to Lebesgue measure on the image interval. Flat intervals
have zero weight.
-/

namespace MinMax

open Filter MeasureTheory Set
open scoped CompactlySupported ENNReal Interval NNReal

/-- The derivative of a Lipschitz curve is integrable on a bounded interval. -/
theorem intervalIntegrable_deriv_of_lipschitz {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] {f : ℝ → E} {K : ℝ≥0} (hf : LipschitzWith K f) (a b : ℝ) :
    IntervalIntegrable (deriv f) volume a b := by
  rw [intervalIntegrable_iff, uIoc]
  apply Integrable.mono' (g := fun _ => (K : ℝ)) (integrable_const _)
    (stronglyMeasurable_deriv f).aestronglyMeasurable
  exact Eventually.of_forall fun _ => norm_deriv_le_of_lipschitz hf

set_option maxHeartbeats 550000 in
/-- A nondecreasing Lipschitz map pushes its derivative-weighted interval
measure to Lebesgue measure on the image interval. -/
theorem map_withDensity_deriv_of_monotone_lipschitz {W : ℝ → ℝ} {K : ℝ≥0}
    (hW : LipschitzWith K W) (hm : Monotone W) {a b : ℝ} (hab : a ≤ b) :
    (((volume : Measure ℝ).restrict (Ioc a b)).withDensity (fun t => ‖deriv W t‖ₑ)).map W =
      (volume : Measure ℝ).restrict (Ioc (W a) (W b)) := by
  let μ := (volume : Measure ℝ).restrict (Ioc a b)
  let ν := μ.withDensity (fun t => ‖deriv W t‖ₑ)
  have hWi : IntervalIntegrable (deriv W) volume a b := intervalIntegrable_deriv_of_lipschitz hW a b
  have : IsFiniteMeasure ν := isFiniteMeasure_withDensity ((hasFiniteIntegral_iff_enorm.mp hWi.1.2).ne)
  change ν.map W = _
  apply Measure.ext_of_integral_eq_on_compactlySupported
  intro q
  let Q (x : ℝ) := ∫ t in (0 : ℝ)..x, q t
  have hq : Continuous q := q.continuous
  have hQ (x : ℝ) : HasDerivAt Q (q x) x :=
    intervalIntegral.integral_hasDerivAt_right (hq.intervalIntegrable 0 x)
      hq.stronglyMeasurable.stronglyMeasurableAtFilter hq.continuousAt
  obtain ⟨B, hB⟩ := q.hasCompactSupport.exists_bound_of_continuous hq
  have hQlip : LipschitzWith B.toNNReal Q := by
    apply lipschitzWith_of_nnnorm_deriv_le (fun x => (hQ x).differentiableAt)
    intro x
    rw [(hQ x).deriv, ← NNReal.coe_le_coe, coe_nnnorm]
    exact (hB x).trans (Real.le_coe_toNNReal _)
  have hcomp (t : ℝ) (ht : DifferentiableAt ℝ W t) :
      HasDerivAt (Q ∘ W) (q (W t) * deriv W t) t :=
    (hQ (W t)).comp t ht.hasDerivAt
  have hcompAE : ∀ᵐ t ∂(volume : Measure ℝ), HasDerivAt (Q ∘ W) (q (W t) * deriv W t) t :=
    (hW.ae_differentiableAt (μ := volume)).mono hcomp
  have hcompI : IntervalIntegrable (fun t => q (W t) * deriv W t) volume a b :=
    ⟨hWi.1.bdd_mul (hq.comp hW.continuous).aestronglyMeasurable (Eventually.of_forall fun _ => hB _),
      hWi.2.bdd_mul (hq.comp hW.continuous).aestronglyMeasurable (Eventually.of_forall fun _ => hB _)⟩
  have hSub := integral_velocity_eq_endpoint_sub (hQlip.comp hW) hcompAE hcompI
  rw [integral_map hW.continuous.measurable.aemeasurable hq.aestronglyMeasurable]
  change (∫ t, q (W t) ∂ν) = _
  have hdens := integral_withDensity_eq_integral_toReal_smul₀ (μ := μ)
    ((stronglyMeasurable_deriv W).aestronglyMeasurable.enorm)
    (Eventually.of_forall fun _ => enorm_lt_top) (fun t => q (W t))
  change (∫ t, q (W t) ∂ν) = _ at hdens
  rw [hdens, ← intervalIntegral.integral_of_le (hm hab)]
  have he (t : ℝ) : (‖deriv W t‖ₑ).toReal • q (W t) = q (W t) * deriv W t := by
    rw [toReal_enorm, Real.norm_eq_abs, abs_of_nonneg hm.deriv_nonneg, smul_eq_mul, mul_comm]
  simp_rw [he]
  change (∫ t, q (W t) * deriv W t ∂μ) = _
  rw [← intervalIntegral.integral_of_le hab, hSub, Function.comp_apply, Function.comp_apply]
  exact intervalIntegral.integral_interval_sub_left (hq.intervalIntegrable 0 _) (hq.intervalIntegrable 0 _)

end MinMax
