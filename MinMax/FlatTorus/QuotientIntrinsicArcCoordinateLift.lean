import MinMax.FlatTorus.MetricCurrentRecoverFromArcCoordinates
import MinMax.FlatTorus.QuotientIntegerWeightedArcLift

/-! # Recovering an intrinsic quotient current on a bi-Lipschitz arc piece -/

namespace MinMax.FlatTorus.AffineTorusAction

open Filter Function MeasureTheory Set unitInterval
open MinMax.MetricCurrent
open scoped ENNReal NNReal

variable {G : Type*} [Group G] [Finite G] {basis : LatticeBasis} (A : AffineTorusAction G basis)

/-- Recover the rectifiable lift of an independent current on a
bi-Lipschitz arc piece from the current's integer interval density.
The ambient current is only used through its test action and control. -/
theorem exists_rectifiable_lift_of_integer_arc_coordinate :
    letI := A.torusMulAction
    letI := A.orbitMetric
    ∀ (T : MetricOneCurrent (TorusOrbit G basis))
      (γ : C(I, TorusOrbit G basis)) (K : ℝ≥0) (_hγ : LipschitzWith K γ),
    Injective γ → (∀ t ∈ Ioo (0 : I) 1, γ t ∈ A.regularOrbitLocus) →
    ∀ (S : Set I) (m : ℝ) (B : ℝ≥0∞), 0 < m →
    (∀ s ∈ S, ∀ t ∈ S, m * dist s t ≤ dist (γ s) (γ t)) →
    (∀ᵐ y ∂(T.control : Measure (TorusOrbit G basis)), y ∈ γ '' S) →
    (∀ β : LipschitzTest (TorusOrbit G basis),
      (∀ y, β y ∈ Icc (0 : ℝ) 1) → (∀ t ∈ S, β (γ t) = (t : ℝ)) →
      ∃ (w : ℝ → ℝ) (hw : Integrable w (volume.restrict (Ioc (0 : ℝ) 1))),
        Measurable w ∧ (∀ t : I, t ∉ S → w t = 0) ∧
        (∀ᵐ t ∂volume.restrict (Ioc (0 : ℝ) 1), ∃ k : ℤ, w t = k) ∧
        (T.pushforward β β.lipschitzWith).action =
          (weightedIntervalMetricOneCurrent zero_le_one w hw).action ∧
        (∑' k : ℤ, ‖(k : ℝ)‖ₑ * (μH[1] : Measure (TorusOrbit G basis))
          (γ '' {t : I | w t = k ∧ (t : ℝ) ∈ Ioc 0 1})) ≤ B) →
    ∃ (w : ℝ → ℝ) (R : TorusIntegerRectifiableOne basis),
      R.carrier ⊆ (torusOrbitProjection G basis) ⁻¹' (γ '' S) ∧
      (∀ q ∈ R.carrier, R.multiplicity q ≠ 0) ∧
      R.toVectorMeasure.variation univ =
        (∑' k : ℤ, ‖(k : ℝ)‖ₑ * (μH[1] : Measure (TorusOrbit G basis))
          (γ '' {t : I | w t = k ∧ (t : ℝ) ∈ Ioc 0 1})) ∧
      R.toVectorMeasure.variation univ ≤ B ∧
      T.action = (A.quotientRectifiableMetricOneCurrent R).action := by
  let _ := A.torusMulAction
  let _ := A.orbitMetric
  intro T γ K hγ hInj hRegular S m B hm hBi hSupport hIntegerCoordinate
  obtain ⟨β, hRange, hβ⟩ := exists_arcInverse_lipschitzTest γ S m hm hBi
  have hInv : ∀ᵐ y ∂(T.control : Measure (TorusOrbit G basis)),
      extendUnitIntervalCurve γ (β y) = y := by
    filter_upwards [hSupport] with y hy
    obtain ⟨t, ht, rfl⟩ := hy
    rw [hβ t ht]
    exact congrArg γ (projIcc_of_mem zero_le_one t.property)
  obtain ⟨w, hw, hMeas, hW, hZ, hAction, hCost⟩ := hIntegerCoordinate β hRange hβ
  obtain ⟨R, hCarrier, hNonzero, hMass, _, hR⟩ :=
    A.exists_rectifiable_lift_integer_weighted_regular_arc γ K hγ hInj hRegular w hw hMeas hZ
  refine ⟨w, R, hCarrier.trans (preimage_mono (image_mono (fun t ht => ?_))),
    hNonzero, hMass, hMass.trans_le hCost, ?_⟩
  · by_contra hOff
    exact ht (hW t hOff)
  · exact (T.action_eq_weightedArc_of_realCoordinate γ hγ β hInv w hw hAction).trans hR.symm

end MinMax.FlatTorus.AffineTorusAction
