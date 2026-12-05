import MinMax.FlatTorus.MetricCurrentArcChartCoordinate
import MinMax.FlatTorus.MetricCurrentBorelChartRecovery

/-! # Recovering a metric current from an interval coordinate -/

namespace MinMax.MetricCurrent

open Filter Function MeasureTheory Set unitInterval
open scoped NNReal

variable {X : Type*} [MetricSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]

/-- The action of a current supported on an arc piece is recovered from its
real-coordinate pushforward. Coordinate locality is used on the
support of the control measure. -/
theorem MetricOneCurrent.action_eq_weightedArc_of_realCoordinate
    (T : MetricOneCurrent X)
    (γ : I → X) {K : ℝ≥0} (hγ : LipschitzWith K γ) (β : LipschitzTest X)
    (hInv : ∀ᵐ x ∂(T.control : Measure X), extendUnitIntervalCurve γ (β x) = x)
    (w : ℝ → ℝ) (hw : Integrable w (volume.restrict (Ioc (0 : ℝ) 1)))
    (hPush : (T.pushforward β β.lipschitzWith).action =
      (weightedIntervalMetricOneCurrent zero_le_one w hw).action) :
    T.action = (weightedArcMetricOneCurrent γ hγ w hw).action := by
  funext f π
  let g := extendUnitIntervalCurve γ
  let hg := lipschitzWith_extendUnitIntervalCurve γ hγ
  let f' := f.comp g hg
  let π' := π.comp g hg
  have hEval := congrFun (congrFun hPush f') π'
  change T.action (f'.comp β β.lipschitzWith) (π'.comp β β.lipschitzWith) =
    (weightedArcMetricOneCurrent γ hγ w hw).action f π at hEval
  rw [← hEval]
  have hCoef : f'.comp β β.lipschitzWith =ᵐ[(T.control : Measure X)] f :=
    hInv.mono fun x hx => congrArg f hx
  have hCoord : π'.comp β β.lipschitzWith =ᵐ[(T.control : Measure X)] π :=
    hInv.mono fun x hx => congrArg π hx
  rw [T.action_eq_of_ae_coefficient hCoef, T.action_eq_of_ae_coordinate f hCoord]

end MinMax.MetricCurrent
