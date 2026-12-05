import MinMax.FlatTorus.PlanarTopDegreeCurrent
import MinMax.FlatTorus.MetricCurrentBorelChartRecovery

/-! # Almost-everywhere locality for intrinsic two-currents -/

namespace MinMax.MetricCurrent.MetricTwoCurrent

open Filter MeasureTheory Topology
open scoped NNReal

variable {X : Type*} [MetricSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]

private noncomputable def fixSecond (T : MetricTwoCurrent X) (ρ : LipschitzTest X) : MetricOneCurrent X where
  action f π := T.action f π ρ
  control := ρ.lipschitzConstant • T.control
  add_left f g π := T.add_coefficient f g π ρ
  smul_left c f π := T.smul_coefficient c f π ρ
  add_right f π π' := T.add_first f π π' ρ
  smul_right c f π := T.smul_first c f π ρ
  locality f π c U hU hπ hf := T.locality_first f π ρ c U hU hπ hf
  coordinate_continuous f π π₀ K hK hπ :=
    T.coordinate_continuous f π (fun _ => ρ) π₀ ρ K ρ.lipschitzConstant hK (fun _ => le_rfl) hπ
      (fun _ => tendsto_const_nhds)
  mass_le := by
    intro f π
    let g : C(X, ℝ) := ⟨fun x => |f x|, f.lipschitzWith.continuous.abs⟩
    have hI : Integrable (fun x => |f x|) (T.control : Measure X) :=
      (BoundedContinuousFunction.mkOfCompact g).integrable (μ := (T.control : Measure X))
    rw [FiniteMeasure.toMeasure_smul, integral_smul_nnreal_measure, NNReal.smul_def, smul_eq_mul, ← mul_assoc]
    exact T.mass_le f π ρ hI

omit [CompactSpace X] [BorelSpace X] in
private def swapCoordinates (T : MetricTwoCurrent X) : MetricTwoCurrent X where
  action f π ρ := T.action f ρ π
  control := T.control
  add_coefficient f g π ρ := T.add_coefficient f g ρ π
  smul_coefficient c f π ρ := T.smul_coefficient c f ρ π
  add_first f π π' ρ := T.add_second f ρ π π'
  smul_first c f π ρ := T.smul_second c f ρ π
  add_second f π ρ ρ' := T.add_first f ρ ρ' π
  smul_second c f π ρ := T.smul_first c f ρ π
  locality_first f π ρ c U hU hπ hf := T.locality_second f ρ π c U hU hπ hf
  locality_second f π ρ c U hU hρ hf := T.locality_first f ρ π c U hU hρ hf
  coordinate_continuous f π ρ π₀ ρ₀ K L hK hL hπ hρ :=
    T.coordinate_continuous f ρ π ρ₀ π₀ L K hL hK hρ hπ
  mass_le f π ρ hf := by
    simpa only [mul_comm (π.lipschitzConstant : ℝ)] using T.mass_le f ρ π hf

/-- A two-current depends only on the control-almost-everywhere values of
each Lipschitz test. Fixing one coordinate reduces the other coordinate's
strong locality to the verified one-current result. -/
theorem action_eq_of_ae_tests (T : MetricTwoCurrent X)
    {f f' π π' ρ ρ' : LipschitzTest X}
    (hf : f =ᵐ[(T.control : Measure X)] f') (hπ : π =ᵐ[(T.control : Measure X)] π')
    (hρ : ρ =ᵐ[(T.control : Measure X)] ρ') : T.action f π ρ = T.action f' π' ρ' := by
  have hFirst : T.action f' π ρ = T.action f' π' ρ :=
    (T.fixSecond ρ).action_eq_of_ae_coordinate f' (Measure.ae_smul_measure hπ _)
  have hSecond : T.action f' π' ρ = T.action f' π' ρ' :=
    (T.swapCoordinates.fixSecond π').action_eq_of_ae_coordinate f' (Measure.ae_smul_measure hρ _)
  have hCoefficient : T.action f π ρ = T.action f' π ρ :=
    (T.fixSecond ρ).action_eq_of_ae_coefficient (Measure.ae_smul_measure hf _) π
  exact hCoefficient.trans (hFirst.trans hSecond)

end MinMax.MetricCurrent.MetricTwoCurrent
