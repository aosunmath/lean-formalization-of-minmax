import MinMax.FlatTorus.QuotientRelativeMetricCurrentContinuity
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure

/-!
# Countable sums of finite-mass metric one-currents

A sequence of metric one-currents whose control masses are summable has an
absolutely convergent pointwise action sum.  The sum of the controlling
measures controls that action, and the metric-current axioms pass to the sum.

The coordinate-continuity proof uses the common Lipschitz bound to dominate
the series uniformly, then applies Tannery's theorem.
-/

namespace MinMax.MetricCurrent

open Filter MeasureTheory Set Topology
open scoped NNReal BoundedContinuousFunction

variable {X : Type*} [PseudoMetricSpace X] [CompactSpace X]
  [MeasurableSpace X] [BorelSpace X]

/-- The sum of a sequence of finite control measures whose total masses are
summable. -/
noncomputable def MetricOneCurrent.controlSum (T : ℕ → MetricOneCurrent X)
    (hT : Summable fun n => (T n).control.mass) : FiniteMeasure X :=
  ⟨Measure.sum fun n => ((T n).control : Measure X), ⟨by
    rw [Measure.sum_apply _ MeasurableSet.univ]
    simp_rw [← FiniteMeasure.ennreal_mass]
    exact lt_top_iff_ne_top.mpr (ENNReal.tsum_coe_ne_top_iff_summable.mpr hT)⟩⟩

omit [CompactSpace X] [BorelSpace X] in
@[simp] theorem MetricOneCurrent.coe_controlSum (T : ℕ → MetricOneCurrent X)
    (hT : Summable fun n => (T n).control.mass) :
    ((MetricOneCurrent.controlSum T hT : FiniteMeasure X) : Measure X) =
      Measure.sum fun n => ((T n).control : Measure X) :=
  rfl

/-- Absolute values of Lipschitz tests are integrable against the sum control. -/
private theorem integrable_abs_lipschitzTest_controlSum
    (T : ℕ → MetricOneCurrent X) (hT : Summable fun n => (T n).control.mass)
    (f : LipschitzTest X) :
    Integrable (fun x => |f x|) (Measure.sum fun n => ((T n).control : Measure X)) := by
  change Integrable (fun x => |f x|)
    ((MetricOneCurrent.controlSum T hT : FiniteMeasure X) : Measure X)
  let g : C(X, ℝ) := ⟨fun x => |f x|, f.lipschitzWith.continuous.abs⟩
  let gb : X →ᵇ ℝ := BoundedContinuousFunction.mkOfCompact g
  convert gb.integrable
    (μ := ((MetricOneCurrent.controlSum T hT : FiniteMeasure X) : Measure X))
  rfl

/-- The actions of a mass-summable sequence of currents are absolutely
summable on every fixed test pair. -/
theorem MetricOneCurrent.summable_action_of_summable_control
    (T : ℕ → MetricOneCurrent X) (hT : Summable fun n => (T n).control.mass)
    (f π : LipschitzTest X) : Summable fun n => (T n).action f π := by
  have hInt := integrable_abs_lipschitzTest_controlSum T hT f
  have hIntegral : Summable fun n => ∫ x, |f x| ∂((T n).control : Measure X) :=
    (hasSum_integral_measure hInt).summable
  apply Summable.of_norm_bounded (hIntegral.mul_left (π.lipschitzConstant : ℝ))
  intro n
  rw [Real.norm_eq_abs]
  exact (T n).mass_le f π

/-- Pointwise sum of the actions of a mass-summable current sequence. -/
noncomputable def MetricOneCurrent.actionSum
    (T : ℕ → MetricOneCurrent X) (f π : LipschitzTest X) : ℝ :=
  ∑' n, (T n).action f π

/-- Coordinate continuity passes through a countable current sum.  The fixed
coefficient test and the common coordinate Lipschitz constant give a summable
bound independent of the sequence index. -/
theorem MetricOneCurrent.tendsto_actionSum_of_pointwise_of_lipschitzConstant_le
    (T : ℕ → MetricOneCurrent X) (hT : Summable fun n => (T n).control.mass)
    (f : LipschitzTest X) (π : ℕ → LipschitzTest X) (πlim : LipschitzTest X)
    (K : ℝ≥0) (hK : ∀ k, (π k).lipschitzConstant ≤ K)
    (hπ : ∀ x, Tendsto (fun k => π k x) atTop (𝓝 (πlim x))) :
    Tendsto (fun k => MetricOneCurrent.actionSum T f (π k)) atTop
      (𝓝 (MetricOneCurrent.actionSum T f πlim)) := by
  have hInt := integrable_abs_lipschitzTest_controlSum T hT f
  have hIntegral : Summable fun n => ∫ x, |f x| ∂((T n).control : Measure X) :=
    (hasSum_integral_measure hInt).summable
  apply tendsto_tsum_of_dominated_convergence
    (hIntegral.mul_left (K : ℝ))
  · intro n
    exact (T n).coordinate_continuous f π πlim K hK hπ
  · filter_upwards [] with k
    intro n
    rw [Real.norm_eq_abs]
    exact (T n).mass_le f (π k) |>.trans
      (mul_le_mul_of_nonneg_right (by exact_mod_cast hK k)
        (integral_nonneg fun _ => abs_nonneg _))

/-- The countable action sum obeys the mass inequality for the sum of the
given controls. -/
theorem MetricOneCurrent.abs_actionSum_le_integral_controlSum
    (T : ℕ → MetricOneCurrent X) (hT : Summable fun n => (T n).control.mass)
    (f π : LipschitzTest X) :
    |MetricOneCurrent.actionSum T f π| ≤
      (π.lipschitzConstant : ℝ) *
        ∫ x, |f x| ∂(MetricOneCurrent.controlSum T hT : Measure X) := by
  have hAction := MetricOneCurrent.summable_action_of_summable_control T hT f π
  have hInt := integrable_abs_lipschitzTest_controlSum T hT f
  have hIntegral : Summable fun n => ∫ x, |f x| ∂((T n).control : Measure X) :=
    (hasSum_integral_measure hInt).summable
  have hBound := hIntegral.mul_left (π.lipschitzConstant : ℝ)
  have hAbs : Summable fun n => |(T n).action f π| := hAction.abs
  have hNorm : Summable fun n => ‖(T n).action f π‖ := by
    simpa only [Real.norm_eq_abs] using hAbs
  calc
    |MetricOneCurrent.actionSum T f π| ≤ ∑' n, |(T n).action f π| := by
      simpa only [MetricOneCurrent.actionSum, Real.norm_eq_abs] using
        norm_tsum_le_tsum_norm hNorm
    _ ≤ ∑' n, (π.lipschitzConstant : ℝ) *
        ∫ x, |f x| ∂((T n).control : Measure X) :=
      hAbs.tsum_le_tsum (fun n => (T n).mass_le f π) hBound
    _ = (π.lipschitzConstant : ℝ) *
        ∫ x, |f x| ∂(MetricOneCurrent.controlSum T hT : Measure X) := by
      rw [tsum_mul_left, MetricOneCurrent.coe_controlSum,
        integral_sum_measure hInt]

/-- A countable sum of metric one-currents, controlled by the sum of their
control measures. -/
noncomputable def MetricOneCurrent.tsum (T : ℕ → MetricOneCurrent X)
    (hT : Summable fun n => (T n).control.mass) : MetricOneCurrent X where
  action := MetricOneCurrent.actionSum T
  control := MetricOneCurrent.controlSum T hT
  add_left := by
    intro f g π
    simp_rw [MetricOneCurrent.actionSum, (T _).add_left]
    exact (MetricOneCurrent.summable_action_of_summable_control T hT f π).tsum_add
      (MetricOneCurrent.summable_action_of_summable_control T hT g π)
  smul_left := by
    intro c f π
    simp_rw [MetricOneCurrent.actionSum, (T _).smul_left]
    exact tsum_mul_left
  add_right := by
    intro f π ρ
    simp_rw [MetricOneCurrent.actionSum, (T _).add_right]
    exact (MetricOneCurrent.summable_action_of_summable_control T hT f π).tsum_add
      (MetricOneCurrent.summable_action_of_summable_control T hT f ρ)
  smul_right := by
    intro c f π
    simp_rw [MetricOneCurrent.actionSum, (T _).smul_right]
    exact tsum_mul_left
  locality := by
    intro f π c U hU hπ hf
    simp only [MetricOneCurrent.actionSum, (T _).locality f π c U hU hπ hf, tsum_zero]
  coordinate_continuous := by
    intro f π πlim K hK hπ
    exact MetricOneCurrent.tendsto_actionSum_of_pointwise_of_lipschitzConstant_le
      T hT f π πlim K hK hπ
  mass_le := by
    intro f π
    exact MetricOneCurrent.abs_actionSum_le_integral_controlSum T hT f π

@[simp] theorem MetricOneCurrent.tsum_action
    (T : ℕ → MetricOneCurrent X) (hT : Summable fun n => (T n).control.mass)
    (f π : LipschitzTest X) :
    (MetricOneCurrent.tsum T hT).action f π = ∑' n, (T n).action f π :=
  rfl

@[simp] theorem MetricOneCurrent.tsum_control
    (T : ℕ → MetricOneCurrent X) (hT : Summable fun n => (T n).control.mass) :
    (((MetricOneCurrent.tsum T hT).control : FiniteMeasure X) : Measure X) =
      Measure.sum fun n => ((T n).control : Measure X) :=
  rfl

end MinMax.MetricCurrent
