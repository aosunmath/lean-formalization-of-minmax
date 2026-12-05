import MinMax.FlatTorus.QuotientRelativeMetricCurrentContinuity
import Mathlib.MeasureTheory.Function.ContinuousMapDense
import Mathlib.Topology.MetricSpace.ThickenedIndicator

/-! # Bounded Lipschitz tests are dense for a finite regular measure -/

namespace MinMax.MetricCurrent

open Function MeasureTheory Set
open scoped ENNReal NNReal

variable {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]

/-- On a metric space with a finite regular measure, an integrable coefficient
can be approximated in `L¹` by bounded Lipschitz coefficients. -/
theorem exists_boundedLipschitz_eLpNorm_sub_le (μ : Measure X) [IsFiniteMeasure μ]
    [μ.Regular] {f : X → ℝ} (hf : Integrable f μ) {ε : ℝ≥0∞} (hε : ε ≠ 0) :
    ∃ g : LipschitzTest X, (∃ B : ℝ, ∀ x, ‖g x‖ ≤ B) ∧
      eLpNorm (f - g.toFun) 1 μ ≤ ε := by
  let P (g : X → ℝ) := (∃ K : ℝ≥0, LipschitzWith K g) ∧ ∃ B : ℝ, ∀ x, ‖g x‖ ≤ B
  have hAdd (a b : X → ℝ) (ha : P a) (hb : P b) : P (a + b) := by
    obtain ⟨⟨K, hK⟩, B, hB⟩ := ha
    obtain ⟨⟨L, hL⟩, C, hC⟩ := hb
    exact ⟨⟨K + L, hK.add hL⟩, B + C, fun x => (norm_add_le _ _).trans (add_le_add (hB x) (hC x))⟩
  have hIndicator (c : ℝ) {T : Set X} (hT : MeasurableSet T) (hTfin : μ T < ∞)
      {η : ℝ≥0∞} (hη : η ≠ 0) :
      ∃ g : X → ℝ, eLpNorm (g - T.indicator (fun _ => c)) 1 μ ≤ η ∧ P g := by
    obtain ⟨δ, hδ, hHalf⟩ := exists_Lp_half ℝ μ 1 hη
    obtain ⟨m, hm, hSmall⟩ := exists_eLpNorm_indicator_le (μ := μ) (p := 1) ENNReal.one_ne_top c hδ.ne'
    have hm' : (0 : ℝ≥0∞) < m := ENNReal.coe_pos.mpr hm
    obtain ⟨S, hST, hScompact, hSclosed, hSTmass⟩ := hT.exists_isCompact_isClosed_sdiff_lt hTfin.ne hm'.ne'
    obtain ⟨U, hSU, hU, _, hSUmass⟩ := hSclosed.measurableSet.exists_isOpen_sdiff_lt
      (measure_ne_top μ S) hm'.ne'
    obtain ⟨r, hr, hThicken⟩ := hScompact.exists_thickening_subset_open hU hSU
    let b : LipschitzTest X := ⟨fun x => thickenedIndicator hr S x, r.toNNReal⁻¹, by
      intro x y
      rw [NNReal.isometry_coe.edist_eq]
      exact lipschitzWith_thickenedIndicator hr S x y⟩
    let g : LipschitzTest X := b.smul c
    have hg (x : X) : g x = c * (thickenedIndicator hr S x : ℝ) := rfl
    have hBound (x : X) : ‖g x‖ ≤ ‖c‖ := by
      rw [hg, norm_mul, Real.norm_of_nonneg (thickenedIndicator hr S x).coe_nonneg]
      exact mul_le_of_le_one_right (norm_nonneg _) (by exact_mod_cast thickenedIndicator_le_one hr S x)
    have hFirst : eLpNorm (g.toFun - S.indicator (fun _ => c)) 1 μ ≤ δ := by
      refine (eLpNorm_mono ?_ ?_).trans (hSmall (U \ S) hSUmass.le (hU.measurableSet.diff hSclosed.measurableSet).nullMeasurableSet)
      · exact g.lipschitzWith.continuous.aestronglyMeasurable.sub (aestronglyMeasurable_const.indicator hSclosed.measurableSet)
      · intro x
        by_cases hxS : x ∈ S
        · simp only [Pi.sub_apply, hg, thickenedIndicator_one hr S hxS, NNReal.coe_one, mul_one,
            indicator_of_mem hxS, sub_self, norm_zero, norm_nonneg]
        · by_cases hxU : x ∈ U
          · simpa only [Pi.sub_apply, indicator_of_notMem hxS, sub_zero, indicator_of_mem (mem_sdiff_of_mem hxU hxS)] using hBound x
          · have hx : x ∉ Metric.thickening r S := fun h => hxU (hThicken h)
            simp only [Pi.sub_apply, hg, thickenedIndicator_zero hr S hx, NNReal.coe_zero, mul_zero,
              indicator_of_notMem hxS, sub_zero, norm_zero, norm_nonneg]
    have hSecond : eLpNorm (S.indicator (fun _ => c) - T.indicator (fun _ => c)) 1 μ ≤ δ := by
      rw [← eLpNorm_neg, neg_sub, ← indicator_sdiff hST]
      exact hSmall _ hSTmass.le (hT.diff hSclosed.measurableSet).nullMeasurableSet
    refine ⟨g.toFun, ?_, ⟨⟨_, g.lipschitzWith⟩, ‖c‖, hBound⟩⟩
    convert (hHalf _ _ hFirst hSecond).le using 2
    ext x
    simp
  obtain ⟨g, hg, ⟨K, hK⟩, B, hB⟩ :=
    (memLp_one_iff_integrable.mpr hf).induction_dense ENNReal.one_ne_top P hIndicator hAdd hε
  exact ⟨⟨g, K, hK⟩, ⟨B, hB⟩, hg⟩

/-- Bounded Lipschitz tests suffice to identify continuous `L¹` coefficient actions. -/
theorem continuousLinearMap_ext_boundedLipschitz (μ : Measure X) [IsFiniteMeasure μ]
    [μ.Regular] (F G : Lp ℝ 1 μ →L[ℝ] ℝ)
    (h : ∀ (g : LipschitzTest X) (B : ℝ) (hB : ∀ x, ‖g x‖ ≤ B),
      let hg : Integrable g μ := Integrable.of_bound g.lipschitzWith.continuous.aestronglyMeasurable
        B (Filter.Eventually.of_forall hB)
      F (hg.toL1 g) = G (hg.toL1 g)) : F = G := by
  let L := F - G
  ext f
  change F f = G f
  suffices ‖L f‖ = 0 by
    exact sub_eq_zero.mp (norm_eq_zero.mp this)
  refine le_antisymm (le_of_forall_pos_le_add fun ε hε => ?_) (norm_nonneg _)
  let δ := ε / (‖L‖ + 1)
  have hδ : 0 < δ := div_pos hε (by positivity)
  obtain ⟨g, ⟨B, hB⟩, hNear⟩ :=
    exists_boundedLipschitz_eLpNorm_sub_le μ (L1.integrable_coeFn f) (ENNReal.ofReal_ne_zero_iff.mpr hδ)
  let hg : Integrable g μ := Integrable.of_bound g.lipschitzWith.continuous.aestronglyMeasurable
    B (Filter.Eventually.of_forall hB)
  let a := hg.toL1 g
  have hNorm : ‖f - a‖ ≤ δ := by
    rw [Lp.norm_def, eLpNorm_congr_ae ((Lp.coeFn_sub f a).trans (Filter.EventuallyEq.rfl.sub hg.coeFn_toL1)),
      ← ENNReal.toReal_ofReal hδ.le]
    exact ENNReal.toReal_mono ENNReal.ofReal_ne_top hNear
  have ha : L a = 0 := sub_eq_zero.mpr (h g B hB)
  have hEval : L f = L (f - a) := by rw [map_sub, ha, sub_zero]
  rw [zero_add, hEval]
  calc
    _ ≤ ‖L‖ * ‖f - a‖ := L.le_opNorm _
    _ ≤ (‖L‖ + 1) * δ := mul_le_mul (le_add_of_nonneg_right zero_le_one) hNorm (norm_nonneg _) (by positivity)
    _ = ε := by
      dsimp [δ]
      field_simp

end MinMax.MetricCurrent
