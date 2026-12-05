import MinMax.FlatTorus.MetricCurrentArcRestriction
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure

/-! # Integer weights on a metric arc -/

namespace MinMax.MetricCurrent

open Filter Function MeasureTheory Set unitInterval
open scoped NNReal

variable {X : Type*} [MetricSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]

/-- An integrable integer arc weight gives the sum of the constant-weight
actions on its Borel level sets. -/
theorem weightedArcMetricOneCurrent_hasSum_integerLevel_actions
    (γ : I → X) {K : ℝ≥0} (hγ : LipschitzWith K γ) (w : ℝ → ℝ)
    (hw : Integrable w (volume.restrict (Ioc (0 : ℝ) 1))) (hW : Measurable w)
    (hZ : ∀ᵐ t ∂volume.restrict (Ioc (0 : ℝ) 1), ∃ k : ℤ, w t = k)
    (f π : LipschitzTest X) :
    HasSum (fun k : ℤ =>
      (k : ℝ) * (restrictedArcMetricOneCurrent γ hγ {t | w t = (k : ℝ)}
        ((measurableSet_singleton (k : ℝ)).preimage hW)).action f π)
      ((weightedArcMetricOneCurrent γ hγ w hw).action f π) := by
  let μ := (volume : Measure ℝ).restrict (Ioc (0 : ℝ) 1)
  let D (k : ℤ) := {t | w t = (k : ℝ)}
  have hD (k : ℤ) : MeasurableSet (D k) := hW (measurableSet_singleton (k : ℝ))
  have hDis : Pairwise (Disjoint on D) := by
    intro i j hij
    apply disjoint_left.mpr
    intro t hi hj
    exact hij (Int.cast_injective (α := ℝ) (hi.symm.trans hj))
  let g := extendUnitIntervalCurve γ
  let F : C(X, ℝ) := ⟨f, f.lipschitzWith.continuous⟩
  let ψ := π.toFun ∘ g
  let J (t : ℝ) := w t * f (g t) * deriv ψ t
  have hL := lipschitzWith_extendUnitIntervalCurve γ hγ
  have hψ := π.lipschitzWith.comp hL
  have hF (t : ℝ) : ‖f (g t)‖ ≤ ‖F‖ := F.norm_coe_le_norm _
  have hI : Integrable J μ :=
    (hw.mul_bdd (f.lipschitzWith.continuous.comp hL.continuous).aestronglyMeasurable
      (Eventually.of_forall hF)).mul_bdd (measurable_deriv ψ).aestronglyMeasurable
      (Eventually.of_forall fun _ => norm_deriv_le_of_lipschitz hψ)
  have hAll : ∀ᵐ t ∂μ, t ∈ ⋃ k, D k := hZ.mono fun t ht => mem_iUnion.mpr ht
  have hRestrict : μ.restrict (⋃ k, D k) = μ := Measure.restrict_eq_self_of_ae_mem hAll
  have hSum := hasSum_integral_iUnion hD hDis hI.integrableOn
  change HasSum (fun k : ℤ => (k : ℝ) * _) (∫ t, J t ∂μ)
  rw [hRestrict] at hSum
  apply hSum.congr_fun
  intro k
  change (k : ℝ) * (restrictedArcMetricOneCurrent γ hγ (D k) (hD k)).action f π =
    ∫ t in D k, J t ∂μ
  rw [restrictedArcMetricOneCurrent_action, inter_comm (Ioc (0 : ℝ) 1), ← Measure.restrict_restrict (hD k),
    ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem (μ := μ) (hD k)] with t ht
  change w t = (k : ℝ) at ht
  dsimp only [J, g, ψ]
  rw [ht, mul_assoc]

end MinMax.MetricCurrent
