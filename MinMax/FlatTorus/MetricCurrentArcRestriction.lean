import MinMax.FlatTorus.MetricCurrentWeightedIntervals
import Mathlib.Topology.UnitInterval

/-! # Intrinsic currents of measurable portions of Lipschitz arcs -/

namespace MinMax.MetricCurrent

open MeasureTheory Set
open scoped NNReal

variable {X : Type*} [PseudoMetricSpace X]

/-- Extend a curve on the unit interval by making it constant beyond the
two endpoints. -/
noncomputable def extendUnitIntervalCurve (γ : unitInterval → X) : ℝ → X :=
  γ ∘ projIcc 0 1 zero_le_one

theorem lipschitzWith_extendUnitIntervalCurve (γ : unitInterval → X) {K : ℝ≥0}
    (hγ : LipschitzWith K γ) : LipschitzWith K (extendUnitIntervalCurve γ) := by
  unfold extendUnitIntervalCurve
  simpa only [mul_one] using hγ.comp (LipschitzWith.projIcc zero_le_one)

variable [MeasurableSpace X] [BorelSpace X]

/-- The pushforward of a bounded-interval current with integrable signed
multiplicity can be formed on any metric Borel target. -/
noncomputable def weightedArcMetricOneCurrent (γ : unitInterval → X) {K : ℝ≥0}
    (hγ : LipschitzWith K γ) (w : ℝ → ℝ)
    (hw : Integrable w (volume.restrict (Ioc (0 : ℝ) 1))) : MetricOneCurrent X :=
  (weightedIntervalMetricOneCurrent zero_le_one w hw).pushforward
    (extendUnitIntervalCurve γ) (lipschitzWith_extendUnitIntervalCurve γ hγ)

/-- A measurable portion of a Lipschitz arc gives an intrinsic metric
current by restricting the parameter multiplicity to its indicator. -/
noncomputable def restrictedArcMetricOneCurrent (γ : unitInterval → X) {K : ℝ≥0}
    (hγ : LipschitzWith K γ) (S : Set ℝ) (hS : MeasurableSet S) : MetricOneCurrent X :=
  weightedArcMetricOneCurrent γ hγ (S.indicator (fun _ => (1 : ℝ)))
    ((integrable_const _).indicator hS)

/-- The action of the current of a measurable portion of an arc is the
metric arc integral over exactly the selected parameters. -/
theorem restrictedArcMetricOneCurrent_action (γ : unitInterval → X) {K : ℝ≥0}
    (hγ : LipschitzWith K γ) (S : Set ℝ) (hS : MeasurableSet S) (f π : LipschitzTest X) :
    (restrictedArcMetricOneCurrent γ hγ S hS).action f π =
      ∫ t in Ioc (0 : ℝ) 1 ∩ S,
        f (extendUnitIntervalCurve γ t) * deriv (π.toFun ∘ extendUnitIntervalCurve γ) t := by
  change (∫ t in Ioc (0 : ℝ) 1,
    S.indicator (fun _ => (1 : ℝ)) t * f (extendUnitIntervalCurve γ t) *
      deriv (π.toFun ∘ extendUnitIntervalCurve γ) t) = _
  rw [inter_comm (Ioc (0 : ℝ) 1) S, ← Measure.restrict_restrict hS]
  rw [← integral_indicator hS]
  apply integral_congr_ae
  filter_upwards [] with t
  by_cases ht : t ∈ S <;> simp [ht]

end MinMax.MetricCurrent
