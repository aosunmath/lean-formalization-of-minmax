import Mathlib.MeasureTheory.Function.LpSpace.Indicator
import Mathlib.MeasureTheory.Integral.Lebesgue.DominatedConvergence
import Mathlib.Topology.ContinuousMap.Compact

/-!
# Negative sublevel sets as L¹ fillings

A continuous function with null zero set determines an L¹-continuous filling
by taking the indicator of its negative sublevel set. Negation exchanges the
two complementary fillings.
-/

namespace MinMax

open Filter MeasureTheory Set Topology
open scoped ENNReal symmDiff

variable {X : Type*} [TopologicalSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]

/-- The negative sublevel set of a real continuous function. -/
def negativeSet (f : C(X, ℝ)) : Set X := {x | f x < 0}

theorem measurableSet_negativeSet (f : C(X, ℝ)) : MeasurableSet (negativeSet f) :=
  (isOpen_lt f.continuous continuous_const).measurableSet

variable (μ : Measure X) [IsFiniteMeasure μ]

/-- The indicator of the negative set, considered up to equality almost everywhere. -/
noncomputable def negativeFilling (f : C(X, ℝ)) : Lp ℝ 1 μ :=
  indicatorConstLp 1 (measurableSet_negativeSet f) (measure_ne_top μ _) 1

/-- Negation takes a filling to its complement when the common boundary level
set is null. -/
theorem negativeFilling_neg (f : C(X, ℝ)) (hf : μ {x | f x = 0} = 0) :
    negativeFilling μ (-f) = Lp.const 1 μ (1 : ℝ) - negativeFilling μ f := by
  have hn : ∀ᵐ x ∂μ, f x ≠ 0 := by
    apply ae_iff.mpr
    simpa only [not_ne_iff] using hf
  apply Lp.ext
  filter_upwards [hn, indicatorConstLp_coeFn (p := (1 : ℝ≥0∞)) (μ := μ)
      (hs := measurableSet_negativeSet (-f)) (hμs := measure_ne_top μ _) (c := (1 : ℝ)),
    indicatorConstLp_coeFn (p := (1 : ℝ≥0∞)) (μ := μ)
      (hs := measurableSet_negativeSet f) (hμs := measure_ne_top μ _) (c := (1 : ℝ)),
    Lp.coeFn_sub (Lp.const 1 μ (1 : ℝ)) (negativeFilling μ f),
    Lp.coeFn_const (p := (1 : ℝ≥0∞)) (μ := μ) (1 : ℝ)] with x hx ha hb hsub hc
  rw [hsub]
  change negativeFilling μ (-f) x = Lp.const 1 μ (1 : ℝ) x - negativeFilling μ f x
  rw [show negativeFilling μ (-f) x = _ from ha, hc,
    show negativeFilling μ f x = _ from hb]
  rcases lt_or_gt_of_ne hx with h | h
  · have hmem : x ∈ negativeSet f := h
    have hnot : x ∉ negativeSet (-f) := by
      change ¬ -f x < 0
      linarith
    simp [Set.indicator_of_mem hmem, Set.indicator_of_notMem hnot]
  · have hmem : x ∈ negativeSet (-f) := by
      change -f x < 0
      linarith
    have hnot : x ∉ negativeSet f := not_lt_of_gt h
    simp [Set.indicator_of_mem hmem, Set.indicator_of_notMem hnot]

variable [CompactSpace X]

/-- Negative sublevel indicators are continuous in the L¹ norm at every
continuous function whose zero set is null. -/
theorem continuousAt_negativeFilling (f : C(X, ℝ)) (hf : μ {x | f x = 0} = 0) :
    ContinuousAt (negativeFilling μ) f := by
  classical
  let F (g : C(X, ℝ)) : X → ℝ≥0∞ := (negativeSet g ∆ negativeSet f).indicator 1
  have hm (g : C(X, ℝ)) : MeasurableSet (negativeSet g ∆ negativeSet f) :=
    (measurableSet_negativeSet g).symmDiff (measurableSet_negativeSet f)
  have hn : ∀ᵐ x ∂μ, f x ≠ 0 := by
    apply ae_iff.mpr
    simpa only [not_ne_iff] using hf
  have hconv : Tendsto (fun g => ∫⁻ x, F g x ∂μ) (𝓝 f) (𝓝 (∫⁻ _ : X, 0 ∂μ)) := by
    refine tendsto_lintegral_filter_of_dominated_convergence (fun _ => 1)
      (Eventually.of_forall fun g => measurable_const.indicator (hm g))
      (Eventually.of_forall fun g => Eventually.of_forall fun x => ?_)
      (by simp) ?_
    · by_cases h : x ∈ negativeSet g ∆ negativeSet f <;> simp [F, h]
    · filter_upwards [hn] with x hx
      have hev : ∀ᶠ g : C(X, ℝ) in 𝓝 f, x ∈ negativeSet g ↔ x ∈ negativeSet f := by
        rcases lt_or_gt_of_ne hx with h | h
        · have h' : ∀ᶠ g : C(X, ℝ) in 𝓝 f, g x < 0 :=
            (continuous_eval_const x).continuousAt.eventually (gt_mem_nhds h)
          exact h'.mono (fun _ hg => iff_of_true hg h)
        · have h' : ∀ᶠ g : C(X, ℝ) in 𝓝 f, 0 < g x :=
            (continuous_eval_const x).continuousAt.eventually (lt_mem_nhds h)
          exact h'.mono (fun _ hg => iff_of_false (not_lt_of_gt hg) (not_lt_of_gt h))
      have hzero : (fun g => F g x) =ᶠ[𝓝 f] fun _ => 0 :=
        hev.mono fun _ h => Set.indicator_of_notMem (by simp [Set.mem_symmDiff, h]) _
      exact tendsto_const_nhds.congr' hzero.symm
  simp only [F, lintegral_indicator_one (hm _), lintegral_zero] at hconv
  exact tendsto_indicatorConstLp_set (by simp) hconv

end MinMax
