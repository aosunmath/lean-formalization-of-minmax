import MinMax.FlatTorus.TorusIndicatorCarrierCompatibility
import MinMax.FlatTorus.TorusIntegralFlatFillingApproximation
import MinMax.FlatTorus.TorusIntegralFlatRectifiableParity

/-! # Hausdorff measure of the odd carrier of a finite-perimeter boundary -/

namespace MinMax.FlatTorus

open Filter MeasureTheory Set
open scoped ENNReal

variable {basis : LatticeBasis}

private theorem ae_integer_of_indicator (f : IndicatorFilling (latticeArea basis)) :
    ∀ᵐ q ∂latticeArea basis, ∃ k : ℤ, f.val q = k :=
  f.property.mono fun _ h =>
    h.elim (fun h => ⟨0, by simpa only [Int.cast_zero] using h⟩)
      (fun h => ⟨1, by simpa only [Int.cast_one] using h⟩)

/-- The boundary of a finite-perimeter indicator has an integer rectifiable
representative in the integral-flat presentation group. The restricted
Hausdorff length of the odd carrier of every such representative is the
variation measure of the distributional boundary of the indicator. -/
theorem exists_integralFlatBoundary_with_oddCarrier_measure
    (f : IndicatorFilling (latticeArea basis)) (U : VectorMeasure (Torus basis) Plane)
    [IsFiniteMeasure U.variation]
    (hU : ∀ ω : SmoothTorusOneForm basis, areaDensityBoundary ω.val ω.property f.val =
      vectorMeasureOneFormEval U ω.val) :
    let c := torusIntegerDensityIntegralFlatBoundary basis ⟨f.val, ae_integer_of_indicator f⟩
    (∃ R : TorusIntegerRectifiableOne basis, (QuotientAddGroup.mk (R.toRectifiableMeasure, 0) :
      TorusIntegralFlatOneModTwo basis) = c) ∧
    ∀ Q : TorusIntegerRectifiableOne basis, (QuotientAddGroup.mk (Q.toRectifiableMeasure, 0) :
      TorusIntegralFlatOneModTwo basis) = c → (μH[1] : Measure (Torus basis)).restrict Q.oddCarrier = U.variation := by
  intro c
  let μ := (μH[1] : Measure (Torus basis))
  obtain ⟨R, hR⟩ := exists_integerRectifiableOne_of_areaIntegerDensityBoundary f.val (ae_integer_of_indicator f) U hU
  have hClass : (QuotientAddGroup.mk (R.toRectifiableMeasure, 0) : TorusIntegralFlatOneModTwo basis) = c := by
    apply torusIntegralFlatOne_mk_eq_of_eval_eq
    funext ω
    change vectorMeasureOneFormEval R.toVectorMeasure ω.val + areaDensityBoundary ω.val ω.property 0 =
      vectorMeasureOneFormEval 0 ω.val + areaDensityBoundary ω.val ω.property f.val
    rw [map_zero, add_zero, vectorMeasureOneFormEval_zero, zero_add, hR, hU]
  refine ⟨⟨R, hClass⟩, fun Q hQ => ?_⟩
  obtain ⟨S, hS, hLength, hVar, hCarrier⟩ := exists_rectifiableCarrierClass_of_areaIndicatorBoundary f U hU
  have hRect := hCarrier.arcRectifiableCarrier
  obtain ⟨v, hv⟩ := hRect.exists_rectifiableOrientation hS
  let _ : IsFiniteMeasure (μ.restrict S) := ⟨by rw [Measure.restrict_apply_univ]; exact hLength⟩
  let W : TorusIntegerRectifiableOne basis :=
    ⟨S, hS, hLength, hRect, fun _ => 1, measurable_const, v, hv, by
      simp only [Int.cast_one, one_smul]
      exact Integrable.of_bound hv.measurable.aestronglyMeasurable 1
        (Eventually.of_forall fun q => (hv.unit q).le)⟩
  have hW : W.toVectorMeasure.variation = U.variation := by
    rw [W.variation_toVectorMeasure, hVar]
    simp only [W, Int.natAbs_one, Nat.cast_one]
    change (μ.restrict S).withDensity 1 = μ.restrict S
    exact withDensity_one
  have hW' : W.oddCarrier = S := by
    ext q
    simp [W, TorusIntegerRectifiableOne.oddCarrier, oddMultiplicityCarrier]
  have hQR := oddCarrier_ae_eq_of_integralFlatOne_eq Q R (hQ.trans hClass.symm)
  have hRW := R.oddCarrier_ae_eq_of_variation_eq W ((congrArg VectorMeasure.variation hR).trans hW.symm)
  change μ.restrict Q.oddCarrier = U.variation
  rw [Measure.restrict_congr_set (hQR.trans hRW), hW', ← hVar]

end MinMax.FlatTorus
