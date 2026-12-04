import MinMax.FlatTorus.TorusArcSpanMetricCurrent
import MinMax.FlatTorus.QuotientRelativeMetricCurrentSum

/-!
# Intrinsic metric currents for rectifiable torus measures

Every integer rectifiable torus one-measure is the variation limit of finite
integer combinations of embedded oriented arcs.  Taking the first arc current
and the absolutely convergent series of successive differences produces an
intrinsic metric one-current with the required action.  Its control can then be
replaced by the exact variation measure of the represented vector measure.
-/

namespace MinMax.FlatTorus

open Filter MeasureTheory Metric Set Topology
open MinMax.MetricCurrent
open scoped ContDiff ENNReal NNReal

variable {basis : LatticeBasis}

/-- The geometric error prescribed for the `n`th arc-span approximation. -/
private noncomputable def rectifiableArcRadius (n : ℕ) : ℝ := (1 / 2 : ℝ) ^ (n + 1)

private theorem rectifiableArcRadius_pos (n : ℕ) : 0 < rectifiableArcRadius n := by
  simp only [rectifiableArcRadius]
  positivity

private theorem summable_rectifiableArcRadius : Summable rectifiableArcRadius := by
  change Summable (fun n : ℕ => (1 / 2 : ℝ) ^ (n + 1))
  have h := summable_geometric_two.mul_left (1 / 2 : ℝ)
  simpa [pow_succ, mul_comm] using h

private theorem rectifiableArcRadius_succ_le (n : ℕ) :
    rectifiableArcRadius (n + 1) ≤ rectifiableArcRadius n := by
  change (1 / 2 : ℝ) ^ (n + 1 + 1) ≤ (1 / 2 : ℝ) ^ (n + 1)
  rw [show n + 1 + 1 = (n + 1) + 1 by omega, pow_succ]
  have hpow : 0 ≤ (1 / 2 : ℝ) ^ (n + 1) := pow_nonneg (by norm_num) _
  nlinarith

/-- A chosen finite embedded-arc approximation at geometric variation error. -/
noncomputable def TorusIntegerRectifiableOne.arcApproximation
    (R : TorusIntegerRectifiableOne basis) (n : ℕ) :
    torusEmbeddedArcMeasures basis :=
  ⟨(R.exists_embeddedArcMeasure_variation_approximation
      (rectifiableArcRadius_pos n)).choose,
    (R.exists_embeddedArcMeasure_variation_approximation
      (rectifiableArcRadius_pos n)).choose_spec.1⟩

theorem TorusIntegerRectifiableOne.arcApproximation_error
    (R : TorusIntegerRectifiableOne basis) (n : ℕ) :
    (R.toVectorMeasure - (R.arcApproximation n).val).variation.real univ <
      rectifiableArcRadius n :=
  (R.exists_embeddedArcMeasure_variation_approximation
    (rectifiableArcRadius_pos n)).choose_spec.2

/-- The successive differences in the chosen arc-span approximation. -/
noncomputable def TorusIntegerRectifiableOne.arcIncrement
    (R : TorusIntegerRectifiableOne basis) (n : ℕ) :
    torusEmbeddedArcMeasures basis :=
  R.arcApproximation (n + 1) - R.arcApproximation n

private theorem variation_real_add_le
    (U V : VectorMeasure (Torus basis) Plane)
    [IsFiniteMeasure U.variation] [IsFiniteMeasure V.variation] :
    (U + V).variation.real univ ≤
      U.variation.real univ + V.variation.real univ := by
  have h : (U + V).variation.real univ ≤ (U.variation + V.variation).real univ :=
    ENNReal.toReal_mono (measure_ne_top _ _) (VectorMeasure.variation_add_le univ)
  rwa [measureReal_add_apply] at h

private theorem TorusIntegerRectifiableOne.arcIncrement_variation_le
    (R : TorusIntegerRectifiableOne basis) (n : ℕ) :
    (R.arcIncrement n).val.variation.real univ ≤
      2 * rectifiableArcRadius n := by
  let E (k : ℕ) := R.toVectorMeasure - (R.arcApproximation k).val
  have hFinite (k : ℕ) : IsFiniteMeasure (E k).variation := by
    have hE : E k ∈ torusIntegerRectifiableOneMeasures basis :=
      sub_mem R.toRectifiableMeasure.property
        (torusEmbeddedArcMeasures_le_integerRectifiable (R.arcApproximation k).property)
    obtain ⟨S, hS⟩ := hE
    rw [← hS]
    infer_instance
  have hEq : (R.arcIncrement n).val = -(E (n + 1)) + E n := by
    dsimp only [TorusIntegerRectifiableOne.arcIncrement, E]
    simp only [AddSubgroup.coe_sub]
    abel
  rw [hEq]
  let _ := hFinite (n + 1)
  let _ := hFinite n
  let _ : IsFiniteMeasure (-(E (n + 1))).variation := by
    rw [VectorMeasure.variation_neg]
    infer_instance
  have hMass := variation_real_add_le (-(E (n + 1))) (E n)
  rw [VectorMeasure.variation_neg] at hMass
  exact hMass.trans <| by
    have hNext := (R.arcApproximation_error (n + 1)).le
    have hNow := (R.arcApproximation_error n).le
    have hMono := rectifiableArcRadius_succ_le n
    linarith

/-- The metric currents associated with the successive arc-span differences. -/
noncomputable def TorusIntegerRectifiableOne.arcIncrementMetricOneCurrent
    (R : TorusIntegerRectifiableOne basis) (n : ℕ) :
    MetricOneCurrent (Torus basis) :=
  arcSpanMetricOneCurrent (R.arcIncrement n)

private theorem TorusIntegerRectifiableOne.summable_arcIncrement_controlMass
    (R : TorusIntegerRectifiableOne basis) :
    Summable fun n => (R.arcIncrementMetricOneCurrent n).control.mass := by
  rw [← NNReal.summable_coe]
  apply Summable.of_norm_bounded (summable_rectifiableArcRadius.mul_left 2)
  intro n
  rw [Real.norm_eq_abs, abs_of_nonneg (NNReal.coe_nonneg _)]
  change (R.arcIncrement n).val.variation.real univ ≤ 2 * rectifiableArcRadius n
  exact R.arcIncrement_variation_le n

/-- The current obtained from the first arc approximation and the absolutely
convergent series of successive arc-span differences. -/
noncomputable def TorusIntegerRectifiableOne.approximationMetricOneCurrent
    (R : TorusIntegerRectifiableOne basis) : MetricOneCurrent (Torus basis) :=
  (arcSpanMetricOneCurrent (R.arcApproximation 0)).add
    (MetricOneCurrent.tsum R.arcIncrementMetricOneCurrent
      R.summable_arcIncrement_controlMass)

private theorem TorusIntegerRectifiableOne.tendsto_arcApproximation_eval
    (R : TorusIntegerRectifiableOne basis) (form : ContinuousOneForm basis) :
    Tendsto (fun n => vectorMeasureOneFormEval (R.arcApproximation n).val form) atTop
      (𝓝 (vectorMeasureOneFormEval R.toVectorMeasure form)) := by
  rw [tendsto_iff_dist_tendsto_zero]
  have hUpper : Tendsto (fun n => ‖form‖ * rectifiableArcRadius n) atTop (𝓝 0) := by
    simpa using summable_rectifiableArcRadius.tendsto_atTop_zero.const_mul ‖form‖
  apply squeeze_zero (fun _ => dist_nonneg) ?_ hUpper
  intro n
  let _ : IsFiniteMeasure ((R.arcApproximation n).val).variation := by
    have hA := torusEmbeddedArcMeasures_le_integerRectifiable
      (R.arcApproximation n).property
    obtain ⟨S, hS⟩ := hA
    rw [← hS]
    infer_instance
  let E := R.toVectorMeasure - (R.arcApproximation n).val
  let _ : IsFiniteMeasure E.variation := by
    have hE : E ∈ torusIntegerRectifiableOneMeasures basis :=
      sub_mem R.toRectifiableMeasure.property
        (torusEmbeddedArcMeasures_le_integerRectifiable (R.arcApproximation n).property)
    obtain ⟨S, hS⟩ := hE
    rw [← hS]
    infer_instance
  have hEval :
      |vectorMeasureOneFormEval E form| ≤ ‖form‖ * E.variation.real univ :=
    abs_vectorMeasureOneFormEval_le E form.continuous.measurable form.norm_coe_le_norm
  have hErr := (R.arcApproximation_error n).le
  have hNorm : 0 ≤ ‖form‖ := by positivity
  calc
    dist (vectorMeasureOneFormEval (R.arcApproximation n).val form)
        (vectorMeasureOneFormEval R.toVectorMeasure form) =
        |vectorMeasureOneFormEval E form| := by
      rw [Real.dist_eq, vectorMeasureOneFormEval_sub]
      exact abs_sub_comm _ _
    _ ≤ ‖form‖ * E.variation.real univ := hEval
    _ ≤ ‖form‖ * rectifiableArcRadius n := mul_le_mul_of_nonneg_left hErr hNorm

theorem TorusIntegerRectifiableOne.approximationMetricOneCurrent_represents
    (R : TorusIntegerRectifiableOne basis) :
    RepresentsTorusVectorMeasure R.approximationMetricOneCurrent R.toVectorMeasure := by
  intro f π hπ
  let form : ContinuousOneForm basis :=
    smoothBoundaryOneForm ⟨f, f.lipschitzWith.continuous⟩
      ⟨π, π.lipschitzWith.continuous⟩ hπ
  have hApproxFinite (n : ℕ) :
      IsFiniteMeasure ((R.arcApproximation n).val).variation := by
    have hA := torusEmbeddedArcMeasures_le_integerRectifiable
      (R.arcApproximation n).property
    obtain ⟨S, hS⟩ := hA
    rw [← hS]
    infer_instance
  have hTerm (n : ℕ) :
      (R.arcIncrementMetricOneCurrent n).action f π =
        vectorMeasureOneFormEval (R.arcApproximation (n + 1)).val form -
          vectorMeasureOneFormEval (R.arcApproximation n).val form := by
    let _ := hApproxFinite (n + 1)
    let _ := hApproxFinite n
    change (arcSpanMetricOneCurrent (R.arcIncrement n)).action f π = _
    rw [arcSpanMetricOneCurrent_represents _ f π hπ]
    exact vectorMeasureOneFormEval_sub _ _ form
  have hAction := MetricOneCurrent.summable_action_of_summable_control
    R.arcIncrementMetricOneCurrent R.summable_arcIncrement_controlMass f π
  have hHasSum : HasSum (fun n => (R.arcIncrementMetricOneCurrent n).action f π)
      (vectorMeasureOneFormEval R.toVectorMeasure form -
        vectorMeasureOneFormEval (R.arcApproximation 0).val form) := by
    rw [hasSum_iff_tendsto_nat_of_summable_norm hAction.norm]
    convert (R.tendsto_arcApproximation_eval form).sub_const
      (vectorMeasureOneFormEval (R.arcApproximation 0).val form) using 1
    funext n
    calc
      ∑ i ∈ Finset.range n, (R.arcIncrementMetricOneCurrent i).action f π =
          ∑ i ∈ Finset.range n,
            (vectorMeasureOneFormEval (R.arcApproximation (i + 1)).val form -
              vectorMeasureOneFormEval (R.arcApproximation i).val form) := by
        apply Finset.sum_congr rfl
        intro i _
        exact hTerm i
      _ = vectorMeasureOneFormEval (R.arcApproximation n).val form -
          vectorMeasureOneFormEval (R.arcApproximation 0).val form :=
        Finset.sum_range_sub (fun i => vectorMeasureOneFormEval
          (R.arcApproximation i).val form) n
  change (arcSpanMetricOneCurrent (R.arcApproximation 0)).action f π +
      (MetricOneCurrent.tsum R.arcIncrementMetricOneCurrent
        R.summable_arcIncrement_controlMass).action f π = _
  rw [arcSpanMetricOneCurrent_represents _ f π hπ,
    MetricOneCurrent.tsum_action, hHasSum.tsum_eq]
  ring

/-- The intrinsic metric one-current represented by an integer rectifiable
torus one-measure, with the exact variation measure as control. -/
noncomputable def TorusIntegerRectifiableOne.metricOneCurrent
    (R : TorusIntegerRectifiableOne basis) : MetricOneCurrent (Torus basis) :=
  let T := R.approximationMetricOneCurrent
  let hT := R.approximationMetricOneCurrent_represents
  { T with
    control := ⟨R.toVectorMeasure.variation, inferInstance⟩
    mass_le := fun f π => hT.abs_action_le f π }

theorem TorusIntegerRectifiableOne.metricOneCurrent_represents
    (R : TorusIntegerRectifiableOne basis) :
    RepresentsTorusVectorMeasure R.metricOneCurrent R.toVectorMeasure :=
  R.approximationMetricOneCurrent_represents

@[simp] theorem TorusIntegerRectifiableOne.metricOneCurrent_control
    (R : TorusIntegerRectifiableOne basis) :
    ((R.metricOneCurrent.control : FiniteMeasure (Torus basis)) : Measure (Torus basis)) =
      R.toVectorMeasure.variation :=
  rfl

/-- Every integer rectifiable torus one-measure has an intrinsic metric
one-current representation controlled by its exact variation measure. -/
theorem TorusIntegerRectifiableOne.exists_metricOneCurrent_representation
    (R : TorusIntegerRectifiableOne basis) :
    ∃ T : MetricOneCurrent (Torus basis),
      RepresentsTorusVectorMeasure T R.toVectorMeasure ∧
      ((T.control : FiniteMeasure (Torus basis)) : Measure (Torus basis)) =
        R.toVectorMeasure.variation :=
  ⟨R.metricOneCurrent, R.metricOneCurrent_represents, R.metricOneCurrent_control⟩

/-- The represented vector measure determines the metric-current action. -/
theorem TorusIntegerRectifiableOne.metricOneCurrent_action_unique
    (R : TorusIntegerRectifiableOne basis) (T : MetricOneCurrent (Torus basis))
    (hT : RepresentsTorusVectorMeasure T R.toVectorMeasure) :
    T.action = R.metricOneCurrent.action :=
  hT.action_eq R.metricOneCurrent_represents

end MinMax.FlatTorus
