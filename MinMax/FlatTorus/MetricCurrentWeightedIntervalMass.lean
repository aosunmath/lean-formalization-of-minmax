import MinMax.FlatTorus.RectifiableMetricCurrentLeastControl
import MinMax.FlatTorus.MetricCurrentWeightedIntervalBorel

/-! # Sharp mass of signed integer interval coordinates -/

namespace MinMax.MetricCurrent

open Filter MeasureTheory Set unitInterval

/-- Every control of a weighted interval action dominates its total absolute
weight. Test the positive and negative parts separately with the identity
coordinate and Borel coefficients. -/
theorem integral_abs_weight_le_of_compact_interval_action_eq
    (T : MetricOneCurrent I) (w : ℝ → ℝ)
    (hw : Integrable w (volume.restrict (Ioc (0 : ℝ) 1))) (hwM : Measurable w)
    (hAction : T.action = ((weightedIntervalMetricOneCurrent zero_le_one w hw).pushforward
      (projIcc 0 1 zero_le_one) (LipschitzWith.projIcc zero_le_one)).action) :
    (∫ t in Ioc (0 : ℝ) 1, |w t|) ≤ (T.control : Measure I).real univ := by
  let S := ((weightedIntervalMetricOneCurrent zero_le_one w hw).pushforward
    (projIcc 0 1 zero_le_one) (LipschitzWith.projIcc zero_le_one))
  let c : ℝ → I := projIcc 0 1 zero_le_one
  let μ := (volume : Measure ℝ).restrict (Ioc (0 : ℝ) 1)
  let P : Set I := {t | 0 ≤ w t}
  have hP : MeasurableSet P := measurableSet_le measurable_const (hwM.comp measurable_subtype_coe)
  have hId : unitIntervalIdentity.lipschitzConstant = 1 := rfl
  have hBound (E : Set I) (hE : MeasurableSet E) :
      |∫ t, E.indicator (fun x : I => w x) (c t) ∂μ| ≤ (T.control : Measure I).real E := by
    rw [← weightedInterval_borelCoefficientAction w hw hwM E hE]
    rw [← T.borelCoefficientAction_eq_of_action_eq S hAction unitIntervalIdentity E hE]
    simpa only [hId, NNReal.coe_one, one_mul] using T.abs_borelCoefficientAction_le unitIntervalIdentity E hE
  have hMul (E : Set I) : (fun x => E.indicator (fun y : I => w y) (c x)) =
      (c ⁻¹' E).indicator (fun x => w (c x)) := by
    funext x
    by_cases hx : c x ∈ E <;> simp [hx]
  have hC : (fun t => w (c t)) =ᵐ[μ] w := by
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioc] with x hx
    change w ((projIcc 0 1 zero_le_one x : I) : ℝ) = w x
    rw [projIcc_of_mem zero_le_one (Ioc_subset_Icc_self hx)]
  have hInt (E : Set I) (hE : MeasurableSet E) :
      Integrable (fun x => E.indicator (fun y : I => w y) (c x)) μ := by
    rw [hMul]
    exact (hw.congr hC.symm).indicator (hE.preimage (LipschitzWith.projIcc zero_le_one).continuous.measurable)
  have hAbs : (∫ t, |w t| ∂μ) =
      (∫ t, P.indicator (fun x : I => w x) (c t) ∂μ) -
        (∫ t, Pᶜ.indicator (fun x : I => w x) (c t) ∂μ) := by
    rw [← integral_sub (hInt P hP) (hInt Pᶜ hP.compl)]
    apply integral_congr_ae
    filter_upwards [hC] with x hx
    by_cases hp : c x ∈ P
    · rw [indicator_of_mem hp, indicator_of_notMem (notMem_compl_iff.mpr hp), sub_zero,
        hx, abs_of_nonneg (hx ▸ hp)]
    · have hneg : w x ≤ 0 := by
        rw [← hx]
        exact le_of_not_ge hp
      rw [indicator_of_notMem hp, indicator_of_mem (mem_compl hp), zero_sub, hx, abs_of_nonpos hneg]
  have hSum : (T.control : Measure I).real P + (T.control : Measure I).real Pᶜ =
      (T.control : Measure I).real univ := by
    rw [← measureReal_union disjoint_compl_right hP.compl, union_compl_self]
  change (∫ t, |w t| ∂μ) ≤ _
  rw [hAbs, ← hSum]
  linarith only [(abs_le.mp (hBound P hP)).2, (abs_le.mp (hBound Pᶜ hP.compl)).1]

end MinMax.MetricCurrent
