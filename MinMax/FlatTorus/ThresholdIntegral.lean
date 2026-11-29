import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Integrating differences of scalar thresholds

The thresholds for which two real numbers give different indicators
form the interval between the two numbers. Tonelli gives the same
identity averaged over a measure space.
-/

namespace MinMax.FlatTorus

open Filter MeasureTheory Set
open scoped ENNReal

/-- The indicator that a real value is strictly above a threshold. -/
noncomputable def thresholdIndicator (a t : ℝ) : ℝ :=
  if t < a then 1 else 0

theorem measurable_thresholdIndicator {X : Type*} [MeasurableSpace X]
    {a t : X → ℝ} (ha : Measurable a) (ht : Measurable t) :
    Measurable (fun x => thresholdIndicator (a x) (t x)) :=
  Measurable.ite (measurableSet_lt ht ha) measurable_const measurable_const

private theorem enorm_thresholdIndicator_sub_eq_interval (a b t : ℝ) :
    ‖thresholdIndicator a t - thresholdIndicator b t‖ₑ =
      (Ico (min a b) (max a b)).indicator (fun _ => (1 : ℝ≥0∞)) t := by
  rcases le_total a b with hab | hba
  · rw [min_eq_left hab, max_eq_right hab]
    by_cases ha : t < a
    · have hb := ha.trans_le hab
      simp [thresholdIndicator, ha, hb, Set.indicator, not_le_of_gt ha]
    · by_cases hb : t < b
      · simp [thresholdIndicator, ha, hb, Set.indicator, le_of_not_gt ha]
      · simp [thresholdIndicator, ha, hb, Set.indicator]
  · rw [min_eq_right hba, max_eq_left hba]
    by_cases hb : t < b
    · have ha := hb.trans_le hba
      simp [thresholdIndicator, ha, hb, Set.indicator, not_le_of_gt hb]
    · by_cases ha : t < a
      · simp [thresholdIndicator, ha, hb, Set.indicator, le_of_not_gt hb]
      · simp [thresholdIndicator, ha, hb, Set.indicator]

/-- The Lebesgue integral of the threshold discrepancy is the absolute
distance of the original pair. -/
theorem lintegral_enorm_thresholdIndicator_sub (a b : ℝ) :
    (∫⁻ t, ‖thresholdIndicator a t - thresholdIndicator b t‖ₑ) = ‖a - b‖ₑ := by
  simp_rw [enorm_thresholdIndicator_sub_eq_interval]
  rw [lintegral_indicator measurableSet_Ico, lintegral_const, one_mul, Measure.restrict_apply MeasurableSet.univ,
    univ_inter, Real.volume_Ico, ← ofReal_norm, Real.norm_eq_abs]
  congr 1
  rcases le_total a b with h | h
  · rw [min_eq_left h, max_eq_right h, abs_of_nonpos (sub_nonpos.mpr h), neg_sub]
  · rw [min_eq_right h, max_eq_left h, abs_of_nonneg (sub_nonneg.mpr h)]

/-- Threshold discrepancy integrates exactly to the original (L¹) discrepancy. -/
theorem lintegral_thresholdDifference {X : Type*} [MeasurableSpace X]
    (μ : Measure X) [SFinite μ] {f g : X → ℝ} (hf : Measurable f) (hg : Measurable g) :
    (∫⁻ t : ℝ, ∫⁻ x, ‖thresholdIndicator (f x) t - thresholdIndicator (g x) t‖ₑ ∂μ) =
      ∫⁻ x, ‖f x - g x‖ₑ ∂μ := by
  have hF : Measurable (fun p : ℝ × X =>
      ‖thresholdIndicator (f p.2) p.1 - thresholdIndicator (g p.2) p.1‖ₑ) :=
    ((measurable_thresholdIndicator (hf.comp measurable_snd) measurable_fst).sub
      (measurable_thresholdIndicator (hg.comp measurable_snd) measurable_fst)).enorm
  rw [lintegral_lintegral_swap hF.aemeasurable]
  simp only [lintegral_enorm_thresholdIndicator_sub]

end MinMax.FlatTorus
