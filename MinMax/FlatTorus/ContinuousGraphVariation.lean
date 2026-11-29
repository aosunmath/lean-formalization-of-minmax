import MinMax.FlatTorus.ContinuousGraphBoundary
import Mathlib.MeasureTheory.Measure.RegularityCompacts

/-!
# Directional variation projected from a continuous graph

Smooth nonnegative base tests determine the bound on all Borel sets.
The total variation of the directional measure restricted to the graph
and projected to the base is dominated by one-dimensional Lebesgue measure.
-/

namespace MinMax.FlatTorus

open Filter Function MeasureTheory Metric Set Topology
open scoped ENNReal

set_option maxHeartbeats 1600000 in
private theorem variation_le_volume_of_nonnegative_smooth_tests (m : SignedMeasure ℝ)
    (hTest : ∀ a : ℝ → ℝ, ContDiff ℝ 1 a → HasCompactSupport a → (∀ x, 0 ≤ a x) →
      |∫ᵛ x, a x ∂<•m| ≤ ∫ x, a x) : m.variation ≤ volume := by
  let _ : IsFiniteMeasure m.variation := by rw [← m.totalVariation_eq_variation]; infer_instance
  have hCompact (K : Set ℝ) (hK : IsCompact K) : ‖m K‖ₑ ≤ volume K := by
    let δ (n : ℕ) : ℝ := 1 / ((n : ℝ) + 1)
    have hδ (n : ℕ) : 0 < δ n := by dsimp [δ]; positivity
    have hδ₁ (n : ℕ) : δ n ≤ 1 := by
      exact (div_le_one (by positivity)).mpr (by linarith [Nat.cast_nonneg (α := ℝ) n])
    have hδlim : Tendsto δ atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
    have hcut (n : ℕ) := exists_contDiff_support_eq_eq_one_iff (n := 1) Metric.isOpen_thickening
      hK.isClosed (Metric.self_subset_thickening (hδ n) K)
    choose ψ hψ hψbound hψsupp hψone using hcut
    have hψC (n : ℕ) : HasCompactSupport (ψ n) := by
      rw [HasCompactSupport, tsupport, hψsupp]
      exact (hK.cthickening (r := δ n)).of_isClosed_subset isClosed_closure
        (closure_thickening_subset_cthickening _ _)
    let ι := K.indicator (fun _ : ℝ => (1 : ℝ))
    have hLim (x : ℝ) : Tendsto (fun n => ψ n x) atTop (𝓝 (ι x)) := by
      apply tendsto_const_nhds.congr'
      by_cases hx : x ∈ K
      · exact Eventually.of_forall fun n => by simp only [ι, indicator_of_mem hx, (hψone n x).mp hx]
      · have hx' : x ∉ closure K := by simpa only [hK.isClosed.closure_eq] using hx
        filter_upwards [hδlim.eventually (Metric.eventually_notMem_thickening_of_infEDist_pos hx')] with n hn
        have hz : ψ n x = 0 := Function.notMem_support.mp (by rwa [hψsupp])
        simp only [ι, indicator_of_notMem hx, hz]
    have hBound (n : ℕ) (x : ℝ) := hψbound n (mem_range_self x)
    have hS : Tendsto (fun n => ∫ᵛ x, ψ n x ∂<•m) atTop (𝓝 (m K)) := by
      have h := VectorMeasure.tendsto_integral_of_dominated_convergence (μ := m)
        (B := (ContinuousLinearMap.lsmul ℝ ℝ).flip)
        (f := ι) (fun _ => 1) (fun n => (hψ n).continuous.aestronglyMeasurable)
        (integrable_const _) (fun n => Eventually.of_forall fun x => by
          rw [Real.norm_of_nonneg (hBound n x).1]; exact (hBound n x).2) (Eventually.of_forall hLim)
      have hIntegral : (∫ᵛ x, ι x ∂<•m) = m K := by
        change (∫ᵛ x, K.indicator (fun _ => (1 : ℝ)) x ∂<•m) = m K
        rw [VectorMeasure.integral_indicator hK.isClosed.measurableSet, VectorMeasure.integral_const,
          VectorMeasure.restrict_apply_univ]
        simp
      rw [← hIntegral]
      exact h
    have hV : Tendsto (fun n => ∫ x, ψ n x) atTop (𝓝 ((volume : Measure ℝ).real K)) := by
      let k := cthickening 1 K
      let dom := k.indicator (fun _ : ℝ => (1 : ℝ))
      have hDom : Integrable dom volume :=
        (integrable_indicator_iff (hK.cthickening (r := 1)).isClosed.measurableSet).mpr
          (integrableOn_const ((hK.cthickening (r := 1)).measure_ne_top))
      have h := tendsto_integral_of_dominated_convergence (f := ι) dom
        (fun n => (hψ n).continuous.aestronglyMeasurable) hDom
        (fun n => Eventually.of_forall fun x => by
          by_cases hx : x ∈ k
          · simpa only [dom, indicator_of_mem hx, Real.norm_of_nonneg (hBound n x).1] using (hBound n x).2
          · have hOff : x ∉ support (ψ n) := by
              rw [hψsupp]
              exact fun hs => hx (cthickening_mono (hδ₁ n) K ((thickening_subset_cthickening _ _) hs))
            change ‖ψ n x‖ ≤ k.indicator (fun _ => (1 : ℝ)) x
            rw [indicator_of_notMem hx, Function.notMem_support.mp hOff, norm_zero]) (Eventually.of_forall hLim)
      have hIntegral : (∫ x, ι x) = (volume : Measure ℝ).real K := by
        change (∫ x, K.indicator (fun _ => (1 : ℝ)) x) = (volume : Measure ℝ).real K
        rw [integral_indicator hK.isClosed.measurableSet, setIntegral_const, smul_eq_mul, mul_one]
      rw [← hIntegral]
      exact h
    have hReal : |m K| ≤ (volume : Measure ℝ).real K :=
      le_of_tendsto_of_tendsto' hS.abs hV fun n => hTest (ψ n) (hψ n) (hψC n) fun x => (hBound n x).1
    rw [Real.enorm_eq_ofReal_abs]
    exact (ENNReal.ofReal_le_ofReal hReal).trans_eq (ENNReal.ofReal_toReal (hK.measure_ne_top : volume K ≠ ∞))
  apply VectorMeasure.variation_le_of_forall_enorm_le
  intro E hE
  apply ENNReal.le_of_forall_pos_le_add
  intro ε hε _
  obtain ⟨K, hKE, hK, hSmall⟩ := hE.exists_isCompact_sdiff_lt (measure_ne_top m.variation E)
    (show (ε : ℝ≥0∞) ≠ 0 from by exact_mod_cast hε.ne')
  have hKm := hK.isClosed.measurableSet
  have hAdd : m E = m K + m (E \ K) := by
    rw [← VectorMeasure.of_union (disjoint_sdiff_right) hKm (hE.diff hKm), union_sdiff_cancel hKE]
  rw [hAdd]
  exact (enorm_add_le _ _).trans (add_le_add ((hCompact K hK).trans (measure_mono hKE))
    ((m.enorm_measure_le_variation _).trans hSmall.le))

/-- The projected variation of vertical boundary flux on a continuous graph
is dominated by length in its horizontal base. -/
theorem variation_map_restrict_continuousGraph_le_volume_of_verticalBoundary
    (u : ℝ × ℝ → ℝ) (hu : Measurable u) (hLo : ∀ p, 0 ≤ u p) (hHi : ∀ p, u p ≤ 1)
    (D : SignedMeasure (ℝ × ℝ))
    (hD : ∀ ψ : ℝ × ℝ → ℝ, ContDiff ℝ 1 ψ → HasCompactSupport ψ →
      (∫ᵛ p, ψ p ∂<•D) = ∫ p, u p * fderiv ℝ ψ p (0, 1))
    (g : ℝ → ℝ) (hg : Continuous g) :
    ((D.restrict {p : ℝ × ℝ | p.2 = g p.1}).map Prod.fst).variation ≤ volume := by
  let A := {p : ℝ × ℝ | p.2 = g p.1}
  have hA : MeasurableSet A := (isClosed_eq continuous_snd (hg.comp continuous_fst)).measurableSet
  apply variation_le_volume_of_nonnegative_smooth_tests
  intro a ha haC ha₀
  have hInt : (D.restrict A).Integrable (a ∘ Prod.fst) := by
    let m : SignedMeasure (ℝ × ℝ) := D.restrict A
    let _ : IsFiniteMeasure m.variation := by
      rw [← m.totalVariation_eq_variation]
      infer_instance
    change Integrable (a ∘ Prod.fst) m.variation
    obtain ⟨M, hM⟩ := haC.exists_bound_of_continuous ha.continuous
    exact (integrable_const M).mono' (ha.continuous.comp continuous_fst).aestronglyMeasurable
      (Eventually.of_forall fun p => hM p.1)
  rw [VectorMeasure.integral_map measurable_fst ha.continuous.aestronglyMeasurable hInt,
    ← VectorMeasure.integral_indicator hA]
  exact abs_integral_continuousGraph_weight_le_of_verticalBoundary u hu hLo hHi D hD g hg a ha haC ha₀

end MinMax.FlatTorus
