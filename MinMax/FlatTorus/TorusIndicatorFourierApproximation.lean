import MinMax.FlatTorus.TorusFourierThresholds
import MinMax.FlatTorus.TorusStrictFourierApproximation
import MinMax.FlatTorus.FourierCriticalValues
import Mathlib.MeasureTheory.Function.ContinuousMapDense

/-!
# Approximation of torus indicator boundaries by Fourier level sets

A threshold bounded away from zero and one preserves the approximation
in `L¹`. The coarea bound supplies such a threshold with boundary mass
arbitrarily close to that of the original indicator.
-/

namespace MinMax.FlatTorus

open Filter MeasureTheory Set Topology
open scoped ENNReal

variable {basis : LatticeBasis}

private theorem thresholdIndicator_error (r t δ a : ℝ) (hδ : 0 < δ)
    (ht : t ∈ Icc δ (1 - δ)) (ha : a = 0 ∨ a = 1) :
    ‖thresholdIndicator r t - a‖ ≤ ‖r - a‖ / δ := by
  rcases ha with rfl | rfl <;> by_cases h : t < r
  · simp only [thresholdIndicator, ite_eq_left h, sub_zero, norm_one]
    exact (le_div_iff₀ hδ).mpr (by rw [one_mul]; exact ht.1.trans (h.le.trans (le_abs_self r)))
  · simp only [thresholdIndicator, ite_eq_right h, sub_zero, norm_zero]
    exact div_nonneg (norm_nonneg _) hδ.le
  · simp only [thresholdIndicator, ite_eq_left h, sub_self, norm_zero]
    exact div_nonneg (norm_nonneg _) hδ.le
  · simp only [thresholdIndicator, ite_eq_right h, zero_sub, norm_neg, norm_one]
    apply (le_div_iff₀ hδ).mpr
    rw [one_mul]
    have hr : r ≤ t := le_of_not_gt h
    exact (show δ ≤ 1 - r by linarith only [hr, ht.2]).trans
      (by simpa only [Real.norm_eq_abs, neg_sub] using neg_le_abs (r - 1))

private theorem norm_fourierThreshold_sub_indicator_le
    (μ : Measure (Torus basis)) [IsFiniteMeasure μ]
    (P : LatticePolygon basis) (f : P.continuousRealFourierSpace)
    (u : IndicatorFilling μ) {δ t : ℝ} (hδ : 0 < δ)
    (ht : t ∈ Icc δ (1 - δ)) :
    ‖negativeFilling μ (P.fourierThreshold f t).val - u.val‖ ≤
      ‖ContinuousMap.toLp 1 μ ℝ f.val - u.val‖ / δ := by
  let v := ContinuousMap.toLp 1 μ ℝ f.val
  let w := negativeFilling μ (P.fourierThreshold f t).val
  change ‖w - u.val‖ ≤ ‖v - u.val‖ / δ
  rw [L1.norm_eq_integral_norm, L1.norm_eq_integral_norm, ← integral_div]
  apply integral_mono_ae (L1.integrable_coeFn (w - u.val)).norm
    ((L1.integrable_coeFn (v - u.val)).norm.div_const _)
  let g := (P.fourierThreshold f t).val
  have hThreshold : (⇑w : Torus basis → ℝ) =ᵐ[μ] fun x => thresholdIndicator (f.val x) t := by
    filter_upwards [indicatorConstLp_coeFn (p := (1 : ℝ≥0∞)) (μ := μ)
      (hs := measurableSet_negativeSet g) (hμs := measure_ne_top _ _) (c := (1 : ℝ))] with x hx
    change negativeFilling μ g x = thresholdIndicator (f.val x) t
    rw [show negativeFilling μ g x = _ from hx]
    have hNeg : x ∈ negativeSet g ↔ t < f.val x := by
      change t - f.val x < 0 ↔ _
      exact sub_lt_zero
    by_cases h : t < f.val x <;> simp [thresholdIndicator, hNeg, h]
  filter_upwards [Lp.coeFn_sub w u.val, Lp.coeFn_sub v u.val,
    hThreshold,
    ContinuousMap.coeFn_toLp (p := 1) (𝕜 := ℝ) μ f.val, u.property] with x hw hv hT hF hx
  rw [hw, hv, Pi.sub_apply, Pi.sub_apply, show w x = thresholdIndicator (f.val x) t from hT,
    show v x = f.val x from hF]
  exact thresholdIndicator_error _ _ _ _ hδ ht hx

/-- Finite-perimeter indicators are dense among all torus indicators in
\(L^1\). The approximants are superlevel sets of Fourier polynomials. -/
theorem exists_finitePerimeter_indicator_norm_sub_lt (u : IndicatorFilling (latticeArea basis))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ v : IndicatorFilling (latticeArea basis), torusAreaDensityPerimeter v.val ≠ ∞ ∧ ‖v.val - u.val‖ < ε := by
  let μ := latticeArea basis
  let L : C(Torus basis, ℝ) →L[ℝ] Lp ℝ 1 μ := ContinuousMap.toLp 1 μ ℝ
  have hDense : DenseRange L :=
    ContinuousMap.toLp_denseRange (E := ℝ) (μ := μ) (𝕜 := ℝ) (p := 1) (by simp)
  obtain ⟨g, hg⟩ := Metric.denseRange_iff.mp hDense u.val (ε / 4) (by positivity)
  have hG : ‖L g - u.val‖ < ε / 4 := by
    simpa only [dist_comm u.val, dist_eq_norm] using hg
  obtain ⟨P, f, hf⟩ := exists_fourierPolynomial_norm_sub_lt g
    (show 0 < (ε / 4) / (‖L‖ + 1) by positivity)
  have hF : ‖L f.val - L g‖ < ε / 4 := by
    rw [← map_sub]
    apply (L.le_opNorm _).trans_lt
    calc
      ‖L‖ * ‖f.val - g‖ ≤ (‖L‖ + 1) * ‖f.val - g‖ :=
        mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (norm_nonneg _)
      _ < (‖L‖ + 1) * (ε / 4 / (‖L‖ + 1)) := mul_lt_mul_of_pos_left hf (by positivity)
      _ = ε / 4 := by field_simp
  let F := P.fourierThreshold f (1 / 2)
  let v := negativeIndicatorFilling μ F.val
  refine ⟨v, ?_, ?_⟩
  · let V := P.fourierBoundaryVectorMeasure F
    have hVar : IsFiniteMeasure V.variation := by
      change IsFiniteMeasure (P.fourierBoundaryVectorMeasure F).variation
      rw [P.variation_fourierBoundaryVectorMeasure]
      infer_instance
    exact (torusAreaDensityPerimeter_ne_top_iff _).mpr ⟨V, hVar, P.areaDensityBoundary_negativeFilling F⟩
  · have hNorm : ‖L f.val - u.val‖ < ε / 2 := by
      rw [show L f.val - u.val = (L f.val - L g) + (L g - u.val) by abel]
      exact (norm_add_le _ _).trans_lt (by linarith only [hF, hG])
    apply (norm_fourierThreshold_sub_indicator_le μ P f u (δ := 1 / 2) (t := 1 / 2)
      (by norm_num) (by norm_num)).trans_lt
    exact (div_lt_iff₀ (by norm_num)).mpr (by linarith only [hNorm])

private theorem exists_threshold_mass_lt
    (m : ℝ → ℝ≥0∞) {B : ℝ} (hB : 0 ≤ B) (h : (∫⁻ t, m t) ≤ ENNReal.ofReal B)
    {exceptional : Set ℝ} (hExceptional : exceptional.Countable)
    {ε : ℝ} (hε : 0 < ε) :
    let δ := ε / (4 * (B + ε + 1))
    ∃ t ∈ Icc δ (1 - δ), t ∉ exceptional ∧ m t < ENNReal.ofReal (B + ε) := by
  intro δ
  have hδ : 0 < δ := by dsimp [δ]; positivity
  have hprod : 4 * (B + ε + 1) * δ = ε := by dsimp [δ]; field_simp
  have hδSmall : 4 * δ < 1 := by
    have he : 4 * δ * (B + ε + 1) = ε := by linarith only [hprod]
    exact lt_of_mul_lt_mul_right (by linarith only [he, hB] : 4 * δ * (B + ε + 1) < 1 * (B + ε + 1))
      (by positivity)
  have hPos : 0 < 1 - δ - δ := by linarith only [hδSmall]
  have hStrict : B < (B + ε) * (1 - δ - δ) := by
    have hSmall := mul_pos hδ (show 0 < B + ε + 2 by positivity)
    nlinarith only [hprod, hSmall, hε]
  by_contra! H
  let ν := (volume : Measure ℝ).restrict (Icc δ (1 - δ))
  have hSet : ∀ᵐ t ∂ν, t ∈ Icc δ (1 - δ) := ae_restrict_mem measurableSet_Icc
  have hAvoid : ∀ᵐ t ∂ν, t ∉ exceptional := by
    apply ae_restrict_of_ae
    rw [ae_iff]
    simpa only [not_not, Set.ofPred_mem_eq] using hExceptional.measure_zero (volume : Measure ℝ)
  have hLin : ENNReal.ofReal ((B + ε) * (1 - δ - δ)) ≤ ENNReal.ofReal B := by
    calc
      _ = ∫⁻ _ : ℝ, ENNReal.ofReal (B + ε) ∂ν := by
        rw [lintegral_const, show ν univ = ENNReal.ofReal (1 - δ - δ) by
          rw [Measure.restrict_apply MeasurableSet.univ, univ_inter, Real.volume_Icc]]
        exact ENNReal.ofReal_mul (add_nonneg hB hε.le)
      _ ≤ ∫⁻ t, m t ∂ν := lintegral_mono_ae (by
        filter_upwards [hSet, hAvoid] with t ht hte
        exact H t ht hte)
      _ ≤ ∫⁻ t, m t := lintegral_mono' Measure.restrict_le_self le_rfl
      _ ≤ _ := h
  exact (not_le_of_gt ((ENNReal.ofReal_lt_ofReal_iff (mul_pos (add_pos_of_nonneg_of_pos hB hε) hPos)).mpr hStrict)) hLin

set_option maxHeartbeats 1300000 in
/-- Every finite-boundary indicator is approximated in `L¹` by a regular
Fourier level set, with boundary mass at most the original mass plus the error. -/
theorem exists_regularFourierThreshold_norm_sub_lt_of_indicatorBoundary
    (u : IndicatorFilling (latticeProbability basis)) (U : VectorMeasure (Torus basis) Plane)
    [IsFiniteMeasure U.variation]
    (hU : ∀ ω : SmoothTorusOneForm basis, densityBoundaryTrace basis u.val ω =
      vectorMeasureOneFormEval U ω.val) {ε : ℝ} (hε : 0 < ε) :
    ∃ (P : LatticePolygon basis) (f : P.continuousRealFourierSpace) (t : ℝ),
      (∀ x, f.val x = t → testDerivative f.val x ≠ 0) ∧
      ‖negativeFilling (latticeProbability basis) (P.fourierThreshold f t).val - u.val‖ < ε ∧
        (P.fourierThresholdBoundary f t).variation.real univ < U.variation.real univ + ε := by
  let B := U.variation.real univ
  have hB : 0 ≤ B := measureReal_nonneg
  let δ := ε / (4 * (B + ε + 1))
  have hδ : 0 < δ := by dsimp [δ]; positivity
  obtain ⟨P, f, V, hFin, hDist, hV, hM⟩ :=
    exists_fourierDensity_norm_sub_lt_of_finiteBoundary u.val U hU (mul_pos hε hδ)
  let := hFin
  have hCoarea := (P.fourierThreshold_coarea f V hV).2
  have hMass : (∫⁻ t, (P.fourierThresholdBoundary f t).variation univ) ≤ ENNReal.ofReal B := by
    apply hCoarea.trans
    have h := ENNReal.ofReal_le_ofReal hM
    simpa only [B, measureReal_def, ENNReal.ofReal_toReal (measure_ne_top V.variation univ)]
      using h
  obtain ⟨t, ht, hAvoid, hSmall⟩ := exists_threshold_mass_lt _ hB hMass (P.countable_criticalValues f) hε
  have hRegular (x : Torus basis) (hx : f.val x = t) : testDerivative f.val x ≠ 0 :=
    fun h => hAvoid ⟨x, h, hx⟩
  refine ⟨P, f, t, hRegular,
    (norm_fourierThreshold_sub_indicator_le (latticeProbability basis) P f u hδ ht).trans_lt
    ((div_lt_iff₀ hδ).mpr hDist), ?_⟩
  have hj := (ENNReal.toReal_lt_toReal (measure_ne_top (P.fourierThresholdBoundary f t).variation univ)
    ENNReal.ofReal_ne_top).mpr hSmall
  rw [ENNReal.toReal_ofReal (add_nonneg hB hε.le)] at hj
  exact hj

/-- Fourier level-set approximation with simultaneous bounds on the `L¹` error and excess boundary mass. -/
theorem exists_fourierThreshold_norm_sub_lt_of_indicatorBoundary
    (u : IndicatorFilling (latticeProbability basis)) (U : VectorMeasure (Torus basis) Plane)
    [IsFiniteMeasure U.variation]
    (hU : ∀ ω : SmoothTorusOneForm basis, densityBoundaryTrace basis u.val ω =
      vectorMeasureOneFormEval U ω.val) {ε : ℝ} (hε : 0 < ε) :
    ∃ (P : LatticePolygon basis) (f : P.continuousRealFourierSpace) (t : ℝ),
      ‖negativeFilling (latticeProbability basis) (P.fourierThreshold f t).val - u.val‖ < ε ∧
        (P.fourierThresholdBoundary f t).variation.real univ < U.variation.real univ + ε := by
  obtain ⟨P, f, t, -, h⟩ := exists_regularFourierThreshold_norm_sub_lt_of_indicatorBoundary u U hU hε
  exact ⟨P, f, t, h⟩

/-- Every finite-boundary torus indicator is a strong (L¹) limit
of regular Fourier level sets with convergent boundary masses. -/
theorem exists_seq_strict_regularFourierThresholdApproximation
    (u : IndicatorFilling (latticeProbability basis)) (U : VectorMeasure (Torus basis) Plane)
    [IsFiniteMeasure U.variation]
    (hU : ∀ ω : SmoothTorusOneForm basis, densityBoundaryTrace basis u.val ω =
      vectorMeasureOneFormEval U ω.val) :
    ∃ (P : ℕ → LatticePolygon basis) (f : ∀ n, (P n).continuousRealFourierSpace) (t : ℕ → ℝ),
      (∀ n x, (f n).val x = t n → testDerivative (f n).val x ≠ 0) ∧
      Tendsto (fun n => negativeFilling (latticeProbability basis) ((P n).fourierThreshold (f n) (t n)).val)
        atTop (𝓝 u.val) ∧
      Tendsto (fun n => ((P n).fourierThresholdBoundary (f n) (t n)).variation.real univ)
        atTop (𝓝 (U.variation.real univ)) := by
  let ε (n : ℕ) := 1 / ((n : ℝ) + 1)
  have hε (n : ℕ) : 0 < ε n := by dsimp [ε]; positivity
  choose P f t hReg hClose hMass using fun n =>
    exists_regularFourierThreshold_norm_sub_lt_of_indicatorBoundary u U hU (hε n)
  let w (n : ℕ) := negativeFilling (latticeProbability basis) ((P n).fourierThreshold (f n) (t n)).val
  let V (n : ℕ) := (P n).fourierThresholdBoundary (f n) (t n)
  have hTε : Tendsto ε atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hStrong : Tendsto w atTop (𝓝 u.val) := by
    apply tendsto_iff_dist_tendsto_zero.mpr
    exact squeeze_zero (fun _ => dist_nonneg) (fun n => by rw [dist_eq_norm]; exact (hClose n).le) hTε
  refine ⟨P, f, t, hReg, hStrong, ?_⟩
  have hW (n : ℕ) (ω : SmoothTorusOneForm basis) :
      densityBoundaryTrace basis (w n) ω = vectorMeasureOneFormEval (V n) ω.val :=
    (P n).densityBoundaryTrace_fourierThreshold (f n) (t n) ω
  have hUpper : Tendsto (fun n => U.variation.real univ + ε n) atTop (𝓝 (U.variation.real univ)) := by
    simpa only [add_zero] using hTε.const_add (U.variation.real univ)
  apply tendsto_torusVectorMeasure_mass_of_weak_of_upper V U (fun n => (hMass n).le) hUpper
  intro ω hω
  let o : SmoothTorusOneForm basis := ⟨ω, hω⟩
  have hC : Continuous (fun z => densityBoundaryTrace basis z o) :=
    (continuous_apply o).comp (densityBoundaryTrace basis).continuous
  have h := (hC.tendsto u.val).comp hStrong
  change Tendsto (fun n => densityBoundaryTrace basis (w n) o) atTop
    (𝓝 (densityBoundaryTrace basis u.val o)) at h
  simpa only [hW, hU] using h
/-- Strict approximation of an indicator boundary by Fourier level sets. -/
theorem exists_seq_strict_fourierThresholdApproximation
    (u : IndicatorFilling (latticeProbability basis)) (U : VectorMeasure (Torus basis) Plane)
    [IsFiniteMeasure U.variation]
    (hU : ∀ ω : SmoothTorusOneForm basis, densityBoundaryTrace basis u.val ω =
      vectorMeasureOneFormEval U ω.val) :
    ∃ (P : ℕ → LatticePolygon basis) (f : ∀ n, (P n).continuousRealFourierSpace) (t : ℕ → ℝ),
      Tendsto (fun n => negativeFilling (latticeProbability basis) ((P n).fourierThreshold (f n) (t n)).val)
        atTop (𝓝 u.val) ∧
      Tendsto (fun n => ((P n).fourierThresholdBoundary (f n) (t n)).variation.real univ)
        atTop (𝓝 (U.variation.real univ)) := by
  obtain ⟨P, f, t, -, h⟩ := exists_seq_strict_regularFourierThresholdApproximation u U hU
  exact ⟨P, f, t, h⟩


end MinMax.FlatTorus
