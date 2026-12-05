import MinMax.FlatTorus.MetricCurrentBorelDifference
import MinMax.FlatTorus.MetricCurrentWeightedIntervalMass
import MinMax.FlatTorus.TorusBVCompactness

/-! # Extension of integer interval coordinates from open to Borel sets -/

namespace MinMax.MetricCurrent

open Filter Function MeasureTheory Set Topology unitInterval
open scoped ENNReal NNReal symmDiff

private noncomputable abbrev intervalMeasure : Measure ℝ := volume.restrict (Ioc (0 : ℝ) 1)

/-- Integer weights for the pushforwards of open restrictions by bounded
real Lipschitz coordinates with values in the unit interval. -/
def MetricOneCurrent.HasIntegerIntervalCoordinates
    {X : Type*} [MetricSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
    (T : MetricOneCurrent X) : Prop :=
  ∀ (β : LipschitzTest X), (∀ x, β x ∈ Icc (0 : ℝ) 1) →
    ∀ U : Set X, ∀ hU : IsOpen U,
    ∃ (w : ℝ → ℝ) (hw : Integrable w intervalMeasure),
      Measurable w ∧ (∀ᵐ t ∂intervalMeasure, ∃ k : ℤ, w t = k) ∧
      ((T.restrictBorel U hU.measurableSet).pushforward β β.lipschitzWith).action =
        (weightedIntervalMetricOneCurrent zero_le_one w hw).action

private theorem integrable_interval_testPair {w : ℝ → ℝ} (hw : Integrable w intervalMeasure)
    (f π : LipschitzTest ℝ) : Integrable (fun t => w t * f t * deriv π t) intervalMeasure := by
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_bound_of_continuousOn
    f.lipschitzWith.continuous.continuousOn
  exact (hw.mul_bdd f.lipschitzWith.continuous.aestronglyMeasurable
    ((ae_restrict_mem (μ := volume) measurableSet_Ioc).mono fun _ ht => hC _ (Ioc_subset_Icc_self ht))).mul_bdd
    (measurable_deriv (π : ℝ → ℝ)).aestronglyMeasurable
    (Eventually.of_forall fun _ => norm_deriv_le_of_lipschitz π.lipschitzWith)

/-- A real test-pair action is represented by an integrable integer weight
on the unit interval. -/
def HasIntegerIntervalWeight (P : LipschitzTest ℝ → LipschitzTest ℝ → ℝ) : Prop :=
  ∃ (w : ℝ → ℝ) (hw : Integrable w intervalMeasure),
    Measurable w ∧ (∀ᵐ t ∂intervalMeasure, ∃ k : ℤ, w t = k) ∧
    P = (weightedIntervalMetricOneCurrent zero_le_one w hw).action

theorem hasIntegerIntervalWeight_zero :
    HasIntegerIntervalWeight (0 : LipschitzTest ℝ → LipschitzTest ℝ → ℝ) := by
  refine ⟨0, integrable_zero _ _ _, measurable_const, Eventually.of_forall (fun _ => ⟨0, by simp⟩), ?_⟩
  funext f π
  change 0 = ∫ t, (0 : ℝ) * f t * deriv π t ∂intervalMeasure
  simp

theorem HasIntegerIntervalWeight.add {P Q : LipschitzTest ℝ → LipschitzTest ℝ → ℝ}
    (hP : HasIntegerIntervalWeight P) (hQ : HasIntegerIntervalWeight Q) : HasIntegerIntervalWeight (P + Q) := by
  obtain ⟨u, hu, huM, huZ, rfl⟩ := hP
  obtain ⟨v, hv, hvM, hvZ, rfl⟩ := hQ
  refine ⟨u + v, hu.add hv, huM.add hvM, ?_, ?_⟩
  · filter_upwards [huZ, hvZ] with t ht hs
    obtain ⟨k, hk⟩ := ht
    obtain ⟨l, hl⟩ := hs
    exact ⟨k + l, by simp [hk, hl]⟩
  · funext f π
    change (∫ t, u t * f t * deriv π t ∂intervalMeasure) +
      (∫ t, v t * f t * deriv π t ∂intervalMeasure) =
        ∫ t, (u t + v t) * f t * deriv π t ∂intervalMeasure
    simp only [add_mul]
    exact (integral_add (integrable_interval_testPair hu f π) (integrable_interval_testPair hv f π)).symm

theorem HasIntegerIntervalWeight.neg {P : LipschitzTest ℝ → LipschitzTest ℝ → ℝ}
    (hP : HasIntegerIntervalWeight P) : HasIntegerIntervalWeight (-P) := by
  obtain ⟨w, hw, hwM, hwZ, rfl⟩ := hP
  refine ⟨-w, hw.neg, hwM.neg, ?_, ?_⟩
  · filter_upwards [hwZ] with t ht
    obtain ⟨k, hk⟩ := ht
    exact ⟨-k, by simp [hk]⟩
  · funext f π
    change -(∫ t, w t * f t * deriv π t ∂intervalMeasure) =
      ∫ t, -(w t) * f t * deriv π t ∂intervalMeasure
    simp only [neg_mul, integral_neg]

/-- An oriented interval with both endpoints in the unit interval is
represented by the difference of its two ordered interval indicators. -/
theorem hasIntegerIntervalWeight_intervalCurrentAction
    {a b : ℝ} (ha : a ∈ Icc (0 : ℝ) 1) (hb : b ∈ Icc (0 : ℝ) 1) :
    HasIntegerIntervalWeight (intervalCurrentAction a b) := by
  let w (c d : ℝ) := (Ioc c d).indicator (fun _ => (1 : ℝ))
  have hw (c d : ℝ) : Integrable (w c d) intervalMeasure :=
    (integrable_const _).indicator measurableSet_Ioc
  have hM (c d : ℝ) : Measurable (w c d) := measurable_const.indicator measurableSet_Ioc
  have hZ (c d t : ℝ) : ∃ k : ℤ, w c d t = k := by
    by_cases ht : t ∈ Ioc c d
    · exact ⟨1, by simp [w, ht]⟩
    · exact ⟨0, by simp [w, ht]⟩
  refine ⟨w a b - w b a, (hw a b).sub (hw b a), (hM a b).sub (hM b a),
    Eventually.of_forall (fun t => ?_), ?_⟩
  · obtain ⟨k, hk⟩ := hZ a b t
    obtain ⟨l, hl⟩ := hZ b a t
    exact ⟨k - l, by simp [hk, hl]⟩
  · funext f π
    have hIntegral (c d : ℝ) (hc : 0 ≤ c) (hd : d ≤ 1) :
        (∫ t, w c d t * f t * deriv π t ∂intervalMeasure) =
        ∫ t in Ioc c d, f t * deriv π t := by
      have hCD : Ioc c d ⊆ Ioc (0 : ℝ) 1 := fun _ ht => ⟨hc.trans_lt ht.1, ht.2.trans hd⟩
      calc
        _ = ∫ t, (Ioc c d).indicator (fun s => f s * deriv π s) t ∂intervalMeasure := by
          apply integral_congr_ae
          filter_upwards [] with t
          by_cases ht : t ∈ Ioc c d <;> simp [w, ht]
        _ = _ := by
          rw [integral_indicator measurableSet_Ioc, Measure.restrict_restrict measurableSet_Ioc,
            inter_eq_left.mpr hCD]
    change (∫ t in Ioc a b, f t * deriv π t) - (∫ t in Ioc b a, f t * deriv π t) =
      ∫ t, (w a b t - w b a t) * f t * deriv π t ∂intervalMeasure
    rw [← hIntegral a b ha.1 hb.2, ← hIntegral b a hb.1 ha.2, ← integral_sub
      (integrable_interval_testPair (hw a b) f π) (integrable_interval_testPair (hw b a) f π)]
    simp only [sub_mul]

private theorem weightedInterval_action_sub {w v : ℝ → ℝ}
    (hw : Integrable w intervalMeasure) (hv : Integrable v intervalMeasure) (f π : LipschitzTest ℝ) :
    (weightedIntervalMetricOneCurrent zero_le_one (w - v) (hw.sub hv)).action f π =
      (weightedIntervalMetricOneCurrent zero_le_one w hw).action f π -
        (weightedIntervalMetricOneCurrent zero_le_one v hv).action f π := by
  change (∫ t, (w t - v t) * f t * deriv π t ∂intervalMeasure) = _
  simp only [sub_mul]
  exact integral_sub (integrable_interval_testPair hw f π) (integrable_interval_testPair hv f π)

private theorem abs_weightedInterval_action_sub_le {w v : ℝ → ℝ}
    (hw : Integrable w intervalMeasure) (hv : Integrable v intervalMeasure)
    (f π : LipschitzTest ℝ) {C : ℝ} (hC : ∀ t ∈ Icc (0 : ℝ) 1, |f t| ≤ C) :
    |(weightedIntervalMetricOneCurrent zero_le_one w hw).action f π -
        (weightedIntervalMetricOneCurrent zero_le_one v hv).action f π| ≤
      ((π.lipschitzConstant : ℝ) * C) * (∫ t, |w t - v t| ∂intervalMeasure) := by
  rw [← weightedInterval_action_sub hw hv]
  change |∫ t, (w t - v t) * f t * deriv π t ∂intervalMeasure| ≤ _
  rw [← Real.norm_eq_abs, ← integral_const_mul]
  apply norm_integral_le_of_norm_le ((hw.sub hv).abs.const_mul _)
  filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioc] with t ht
  have hf := hC t (Ioc_subset_Icc_self ht)
  have hπ : ‖deriv π t‖ ≤ (π.lipschitzConstant : ℝ) := norm_deriv_le_of_lipschitz π.lipschitzWith
  simp only [norm_mul, Real.norm_eq_abs] at hπ ⊢
  calc
    _ ≤ (|w t - v t| * C) * (π.lipschitzConstant : ℝ) :=
      mul_le_mul (mul_le_mul_of_nonneg_left hf (abs_nonneg _)) hπ (abs_nonneg _)
        (mul_nonneg (abs_nonneg _) ((abs_nonneg _).trans hf))
    _ = _ := by simp only [Pi.sub_apply]; ring

private theorem pushforward_control_real_univ
    {X Y : Type*} [MetricSpace X] [MetricSpace Y]
    [MeasurableSpace X] [MeasurableSpace Y] [BorelSpace X] [BorelSpace Y]
    (T : MetricOneCurrent X) (β : X → Y) {K : ℝ≥0} (hβ : LipschitzWith K β) :
    ((T.pushforward β hβ).control : Measure Y).real univ = (K : ℝ) * (T.control : Measure X).real univ := by
  change ((K • T.control.map β : FiniteMeasure Y) : Measure Y).real univ = _
  rw [FiniteMeasure.toMeasure_smul, FiniteMeasure.toMeasure_map, measureReal_def, Measure.smul_apply,
    Measure.map_apply hβ.continuous.measurable MeasurableSet.univ, preimage_univ]
  simp [measureReal_def, ENNReal.toReal_mul]

private theorem dist_toL1_le_of_action_sub_eq
    {X : Type*} [MetricSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
    (T : MetricOneCurrent X) (β : LipschitzTest X) {w v : ℝ → ℝ}
    (hw : Integrable w intervalMeasure) (hv : Integrable v intervalMeasure)
    (hwM : Measurable w) (hvM : Measurable v)
    (hAction : ∀ f π : LipschitzTest ℝ, (T.pushforward β β.lipschitzWith).action f π =
      (weightedIntervalMetricOneCurrent zero_le_one w hw).action f π -
        (weightedIntervalMetricOneCurrent zero_le_one v hv).action f π) :
    dist (hw.toL1 w) (hv.toL1 v) ≤ (β.lipschitzConstant : ℝ) * (T.control : Measure X).real univ := by
  let c : ℝ → I := projIcc 0 1 zero_le_one
  let hc : LipschitzWith 1 c := LipschitzWith.projIcc zero_le_one
  let S := (T.pushforward β β.lipschitzWith).pushforward c hc
  have hS : S.action = ((weightedIntervalMetricOneCurrent zero_le_one (w - v) (hw.sub hv)).pushforward
      c hc).action := by
    funext f π
    exact (hAction (f.comp c hc) (π.comp c hc)).trans (weightedInterval_action_sub hw hv _ _).symm
  have hMass := integral_abs_weight_le_of_compact_interval_action_eq S (w - v) (hw.sub hv)
    (hwM.sub hvM) hS
  rw [pushforward_control_real_univ, NNReal.coe_one, one_mul, pushforward_control_real_univ] at hMass
  rw [L1.dist_eq_integral_dist]
  convert hMass using 1
  apply integral_congr_ae
  filter_upwards [hw.coeFn_toL1, hv.coeFn_toL1] with t ht hs
  rw [ht, hs, Real.dist_eq]
  rfl

private theorem exists_integer_weight_of_cauchy_action
    (P : LipschitzTest ℝ → LipschitzTest ℝ → ℝ) (w : ℕ → ℝ → ℝ)
    (hw : ∀ n, Integrable (w n) intervalMeasure)
    (hwZ : ∀ n, ∀ᵐ t ∂intervalMeasure, ∃ k : ℤ, w n t = k)
    (hCauchy : CauchySeq (fun n => (hw n).toL1 (w n)))
    (hAction : ∀ f π, Tendsto (fun n => (weightedIntervalMetricOneCurrent zero_le_one
      (w n) (hw n)).action f π) atTop (𝓝 (P f π))) :
    ∃ (v : ℝ → ℝ) (hv : Integrable v intervalMeasure),
      Measurable v ∧ (∀ᵐ t ∂intervalMeasure, ∃ k : ℤ, v t = k) ∧
      P = (weightedIntervalMetricOneCurrent zero_le_one v hv).action := by
  let u (n : ℕ) : Lp ℝ 1 intervalMeasure := (hw n).toL1 (w n)
  obtain ⟨uLimit, hLimit⟩ := cauchySeq_tendsto_of_complete hCauchy
  have hIntClosed : IsClosed {v : Lp ℝ 1 intervalMeasure | ∀ᵐ t ∂intervalMeasure, ∃ k : ℤ, v t = k} := by
    convert MinMax.FlatTorus.isClosed_ae_mem_of_closed intervalMeasure Real.isClosed_range_intCast using 1
    ext v
    simp only [mem_ofPred_eq, mem_range, eq_comm]
  have hIntL (n : ℕ) : u n ∈ {v : Lp ℝ 1 intervalMeasure | ∀ᵐ t ∂intervalMeasure, ∃ k : ℤ, v t = k} := by
    filter_upwards [(hw n).coeFn_toL1, hwZ n] with t ht hz
    change u n t = w n t at ht
    simpa only [ht] using hz
  have hLZ := hIntClosed.mem_of_tendsto hLimit (Eventually.of_forall hIntL)
  let hMeas := Lp.aestronglyMeasurable uLimit
  let v : ℝ → ℝ := hMeas.mk uLimit
  have hVM : Measurable v := hMeas.measurable_mk
  have hVEq : ⇑uLimit =ᵐ[intervalMeasure] v := hMeas.ae_eq_mk
  have hv : Integrable v intervalMeasure := (L1.integrable_coeFn uLimit).congr hVEq
  refine ⟨v, hv, hVM, ?_, ?_⟩
  · filter_upwards [hLZ, hVEq] with t ht he
    simpa only [he] using ht
  · funext f π
    obtain ⟨C, hCn⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_bound_of_continuousOn
      f.lipschitzWith.continuous.continuousOn
    have hC (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : |f t| ≤ C := by
      simpa only [Real.norm_eq_abs] using hCn t ht
    have hWBound (n : ℕ) : dist ((weightedIntervalMetricOneCurrent zero_le_one (w n) (hw n)).action f π)
        ((weightedIntervalMetricOneCurrent zero_le_one v hv).action f π) ≤
      ((π.lipschitzConstant : ℝ) * C) * dist (u n) uLimit := by
      rw [Real.dist_eq]
      have hIntegral : (∫ t, |w n t - v t| ∂intervalMeasure) = dist (u n) uLimit := by
        rw [L1.dist_eq_integral_dist]
        apply integral_congr_ae
        filter_upwards [(hw n).coeFn_toL1, hVEq] with t ht he
        change u n t = w n t at ht
        rw [Real.dist_eq, ht, he]
      exact (abs_weightedInterval_action_sub_le (hw n) hv f π hC).trans_eq (by rw [hIntegral])
    have hWeightLimit : Tendsto (fun n => (weightedIntervalMetricOneCurrent zero_le_one (w n) (hw n)).action f π)
        atTop (𝓝 ((weightedIntervalMetricOneCurrent zero_le_one v hv).action f π)) := by
      apply tendsto_iff_dist_tendsto_zero.mpr
      exact squeeze_zero (fun _ => dist_nonneg) hWBound (by
        simpa only [mul_zero] using (tendsto_iff_dist_tendsto_zero.mp hLimit).const_mul
          ((π.lipschitzConstant : ℝ) * C))
    exact tendsto_nhds_unique (hAction f π) hWeightLimit

set_option maxHeartbeats 1200000 in
/-- An action approximated by currents with integer interval coordinates
has an integer interval weight when the errors have vanishing control. -/
theorem MetricOneCurrent.exists_integer_weight_of_action_approximation
    {X : Type*} [MetricSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
    (T : MetricOneCurrent X) (β : LipschitzTest X) (hβ : ∀ x, β x ∈ Icc (0 : ℝ) 1)
    (S V : ℕ → MetricOneCurrent X)
    (hDiff : ∀ n f π, (S n).action f π - T.action f π = (V n).action f π)
    (hSmall : Tendsto (fun n => ((V n).control : Measure X).real univ) atTop (𝓝 0))
    (hWeight : ∀ n, ∃ (w : ℝ → ℝ) (hw : Integrable w intervalMeasure),
      Measurable w ∧ (∀ᵐ t ∂intervalMeasure, ∃ k : ℤ, w t = k) ∧
      ((S n).pushforward β β.lipschitzWith).action =
        (weightedIntervalMetricOneCurrent zero_le_one w hw).action) :
    ∃ (w : ℝ → ℝ) (hw : Integrable w intervalMeasure),
      Measurable w ∧ (∀ᵐ t ∂intervalMeasure, ∃ k : ℤ, w t = k) ∧
      (T.pushforward β β.lipschitzWith).action = (weightedIntervalMetricOneCurrent zero_le_one w hw).action := by
  classical
  choose w hw hwM hwZ hW using hWeight
  let u (n : ℕ) : Lp ℝ 1 intervalMeasure := (hw n).toL1 (w n)
  let K : ℝ := β.lipschitzConstant
  let mass (n : ℕ) := ((V n).control : Measure X).real univ
  have hDistance (n m : ℕ) : dist (u n) (u m) ≤ K * (mass n + mass m) := by
    let R := (V n).add (V m).negate
    have hAction (f π : LipschitzTest ℝ) : (R.pushforward β β.lipschitzWith).action f π =
        (weightedIntervalMetricOneCurrent zero_le_one (w n) (hw n)).action f π -
          (weightedIntervalMetricOneCurrent zero_le_one (w m) (hw m)).action f π := by
      change (V n).action (f.comp β β.lipschitzWith) (π.comp β β.lipschitzWith) -
        (V m).action (f.comp β β.lipschitzWith) (π.comp β β.lipschitzWith) = _
      rw [← hDiff n, ← hDiff m]
      have hn := congrFun (congrFun (hW n) f) π
      have hm := congrFun (congrFun (hW m) f) π
      change (S n).action _ _ = _ at hn
      change (S m).action _ _ = _ at hm
      rw [hn, hm]
      ring
    refine (dist_toL1_le_of_action_sub_eq R β (hw n) (hw m) (hwM n) (hwM m) hAction).trans_eq ?_
    change K * (((V n).control + (V m).control : FiniteMeasure X) : Measure X).real univ = _
    rw [FiniteMeasure.toMeasure_add, measureReal_add_apply]
  have hCauchy : CauchySeq u := by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    have hKSmall : Tendsto (fun n => K * mass n) atTop (𝓝 0) := by
      simpa only [mul_zero] using hSmall.const_mul K
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hKSmall (ε / 2) (half_pos hε)
    refine ⟨N, fun n hn m hm => (hDistance n m).trans_lt ?_⟩
    rw [mul_add, ← add_halves ε]
    exact add_lt_add ((le_abs_self _).trans_lt (by simpa only [Real.dist_eq, sub_zero] using hN n hn))
      ((le_abs_self _).trans_lt (by simpa only [Real.dist_eq, sub_zero] using hN m hm))
  refine exists_integer_weight_of_cauchy_action _ w hw hwZ hCauchy (fun f π => ?_)
  obtain ⟨C, hCn⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_bound_of_continuousOn
    f.lipschitzWith.continuous.continuousOn
  have hC (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : |f t| ≤ C := by
    simpa only [Real.norm_eq_abs] using hCn t ht
  have hBound (n : ℕ) : dist
      (((S n).pushforward β β.lipschitzWith).action f π)
      ((T.pushforward β β.lipschitzWith).action f π) ≤
    (((π.lipschitzConstant : ℝ) * K) * C) * mass n := by
    change |(S n).action _ _ - T.action _ _| ≤ _
    rw [hDiff n]
    have hMassR := (V n).mass_le (f.comp β β.lipschitzWith) (π.comp β β.lipschitzWith)
    let ν := ((V n).control : Measure X)
    have hInt : (∫ x, |f (β x)| ∂ν) ≤ C * ν.real univ := by
      rw [← show (∫ _ : X, C ∂ν) = C * ν.real univ by simp [mul_comm, smul_eq_mul]]
      exact integral_mono_of_nonneg (Eventually.of_forall fun _ => abs_nonneg _)
        (integrable_const C) (Eventually.of_forall fun x => hC _ (hβ x))
    change |(V n).action _ _| ≤ ((π.lipschitzConstant * β.lipschitzConstant : ℝ≥0) : ℝ) *
      (∫ x, |f (β x)| ∂ν) at hMassR
    rw [NNReal.coe_mul] at hMassR
    exact (hMassR.trans (mul_le_mul_of_nonneg_left hInt (by positivity))).trans_eq (by
      change (π.lipschitzConstant : ℝ) * K * (C * mass n) = _
      ring)
  have hLimit : Tendsto (fun n => ((S n).pushforward β β.lipschitzWith).action f π) atTop
      (𝓝 ((T.pushforward β β.lipschitzWith).action f π)) :=
    tendsto_iff_dist_tendsto_zero.mpr (squeeze_zero (fun _ => dist_nonneg) hBound
      (by simpa only [mul_zero] using hSmall.const_mul ((π.lipschitzConstant : ℝ) * K * C)))
  exact hLimit.congr fun n => congrFun (congrFun (hW n) f) π

/-- A real coordinate taking values in the unit interval has integer weight
on any Borel restriction if it has integer weight on every open restriction.
The Borel weight is a strong `L¹` limit of the open-set weights. -/
theorem MetricOneCurrent.exists_integer_weight_of_borel_of_open
    {X : Type*} [MetricSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
    (T : MetricOneCurrent X) (β : LipschitzTest X) (hβ : ∀ x, β x ∈ Icc (0 : ℝ) 1)
    (D : Set X) (hD : MeasurableSet D)
    (hOpen : ∀ U : Set X, ∀ hU : IsOpen U,
      ∃ (w : ℝ → ℝ) (hw : Integrable w intervalMeasure),
        Measurable w ∧ (∀ᵐ t ∂intervalMeasure, ∃ k : ℤ, w t = k) ∧
        ((T.restrictBorel U hU.measurableSet).pushforward β β.lipschitzWith).action =
          (weightedIntervalMetricOneCurrent zero_le_one w hw).action) :
    ∃ (w : ℝ → ℝ) (hw : Integrable w intervalMeasure),
      Measurable w ∧ (∀ᵐ t ∂intervalMeasure, ∃ k : ℤ, w t = k) ∧
      ((T.restrictBorel D hD).pushforward β β.lipschitzWith).action =
        (weightedIntervalMetricOneCurrent zero_le_one w hw).action := by
  classical
  let μ := (T.control : Measure X)
  let ε (n : ℕ) : ℝ := 1 / ((n : ℝ) + 1)
  have hε (n : ℕ) : 0 < ε n := by dsimp [ε]; positivity
  have hεT : Tendsto ε atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hApprox (n : ℕ) : ∃ U, IsOpen U ∧ μ.real (U ∆ D) < ε n := by
    obtain ⟨U, hU, _, hSmall⟩ := hD.exists_isOpen_symmDiff_lt (μ := μ)
      (measure_ne_top μ D) (ENNReal.ofReal_ne_zero_iff.mpr (hε n))
    refine ⟨U, hU, ?_⟩
    have hs := (ENNReal.toReal_lt_toReal (measure_ne_top μ _) ENNReal.ofReal_ne_top).mpr hSmall
    simpa only [measureReal_def, ENNReal.toReal_ofReal (hε n).le] using hs
  choose U hU hSmall using hApprox
  choose V hDiff hMass using fun n => T.exists_borelRestriction_difference (hU n).measurableSet hD
  have hSmallT : Tendsto (fun n => ((V n).control : Measure X).real univ) atTop (𝓝 0) := by
    refine squeeze_zero (fun _ => measureReal_nonneg) (fun n => ?_) hεT
    rw [hMass n]
    exact (hSmall n).le
  let S n := T.restrictBorel (U n) (hU n).measurableSet
  exact (T.restrictBorel D hD).exists_integer_weight_of_action_approximation β hβ S V
    (fun n f π => (hDiff n f π).symm) hSmallT (fun n => hOpen (U n) (hU n))

/-- A current with integer interval coordinates gives the same integer
representation for every measurable restriction. -/
theorem MetricOneCurrent.HasIntegerIntervalCoordinates.exists_borel_weight
    {X : Type*} [MetricSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
    {T : MetricOneCurrent X} (hT : T.HasIntegerIntervalCoordinates)
    (β : LipschitzTest X) (hβ : ∀ x, β x ∈ Icc (0 : ℝ) 1) (D : Set X) (hD : MeasurableSet D) :
    ∃ (w : ℝ → ℝ) (hw : Integrable w intervalMeasure),
      Measurable w ∧ (∀ᵐ t ∂intervalMeasure, ∃ k : ℤ, w t = k) ∧
      ((T.restrictBorel D hD).pushforward β β.lipschitzWith).action =
        (weightedIntervalMetricOneCurrent zero_le_one w hw).action :=
  T.exists_integer_weight_of_borel_of_open β hβ D hD (hT β hβ)

end MinMax.MetricCurrent
