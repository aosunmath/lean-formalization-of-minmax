import MinMax.FlatTorus.MetricCurrentWeightedIntervalBorel
import MinMax.FlatTorus.QuotientIntrinsicArcCoordinateLift

/-! # Lifting a regular arc piece from the integrality of its coordinate -/

namespace MinMax.FlatTorus.AffineTorusAction

open Filter Function MeasureTheory Set unitInterval
open MinMax.MetricCurrent
open scoped ENNReal NNReal

variable {G : Type*} [Group G] [Finite G] {basis : LatticeBasis} (A : AffineTorusAction G basis)

/-- An independent metric current over a measurable bi-Lipschitz part of a
regular quotient arc lifts with its original action whenever the interval
coordinate has integer multiplicity. The weight may be supplied without any
support or weighted arclength estimates. -/
theorem exists_rectifiable_lift_of_integer_Borel_arc_coordinate :
    letI := A.torusMulAction
    letI := A.orbitMetric
    ∀ (T : MetricOneCurrent (TorusOrbit G basis))
      (γ : C(I, TorusOrbit G basis)) (K : ℝ≥0) (_hγ : LipschitzWith K γ),
    Injective γ → (∀ t ∈ Ioo (0 : I) 1, γ t ∈ A.regularOrbitLocus) →
    ∀ (S : Set I), MeasurableSet S → ∀ m : ℝ, 0 < m →
    (∀ s ∈ S, ∀ t ∈ S, m * dist s t ≤ dist (γ s) (γ t)) →
    (∀ᵐ y ∂(T.control : Measure (TorusOrbit G basis)), y ∈ γ '' S) →
    (∀ (β : LipschitzTest (TorusOrbit G basis)),
      (∀ y, β y ∈ Icc (0 : ℝ) 1) → (∀ t ∈ S, β (γ t) = (t : ℝ)) →
      ∃ (w : ℝ → ℝ) (hw : Integrable w (volume.restrict (Ioc (0 : ℝ) 1))),
        Measurable w ∧ (∀ᵐ t ∂volume.restrict (Ioc (0 : ℝ) 1), ∃ k : ℤ, w t = k) ∧
        (T.pushforward β β.lipschitzWith).action =
          (weightedIntervalMetricOneCurrent zero_le_one w hw).action) →
    ∃ (w : ℝ → ℝ) (R : TorusIntegerRectifiableOne basis),
      R.carrier ⊆ (torusOrbitProjection G basis) ⁻¹' (γ '' S) ∧
      (∀ q ∈ R.carrier, R.multiplicity q ≠ 0) ∧
      R.toVectorMeasure.variation univ =
        (∑' k : ℤ, ‖(k : ℝ)‖ₑ * (μH[1] : Measure (TorusOrbit G basis))
          (γ '' {t : I | w t = k ∧ (t : ℝ) ∈ Ioc 0 1})) ∧
      T.action = (A.quotientRectifiableMetricOneCurrent R).action := by
  let _ := A.torusMulAction
  let _ := A.orbitMetric
  intro T γ K hγ hInj hRegular S hS m hm hBi hSupport hCoordinate
  obtain ⟨β, hRange, hβ⟩ := exists_arcInverse_lipschitzTest γ S m hm hBi
  have hInv : ∀ᵐ y ∂(T.control : Measure (TorusOrbit G basis)),
      extendUnitIntervalCurve γ (β y) = y := by
    filter_upwards [hSupport] with y hy
    obtain ⟨t, ht, rfl⟩ := hy
    rw [hβ t ht]
    exact congrArg γ (projIcc_of_mem zero_le_one t.property)
  obtain ⟨w, hw, hMeas, hZ, hAction⟩ := hCoordinate β hRange hβ
  let B := (Subtype.val : I → ℝ) '' S
  have hB : MeasurableSet B := unitInterval.measurableEmbedding_coe.measurableSet_image' hS
  have hImage : β '' (γ '' S) = B := by
    rw [← image_comp]
    exact (show EqOn (β ∘ γ) Subtype.val S from hβ).image_eq
  obtain ⟨v, hv, _, hVMeas, hVOff, hVInt, hVAction⟩ :=
    exists_supported_weightedInterval_of_pushforward_action_eq T (γ '' S) hSupport β
      (fun y _ => hRange y) w hw hMeas (hImage.symm ▸ hB) hZ hAction
  obtain ⟨R, hR, hNonzero, hMass, _, hRAction⟩ :=
    A.exists_rectifiable_lift_integer_weighted_regular_arc γ K hγ hInj hRegular v hv
      hVMeas hVInt
  refine ⟨v, R, hR.trans (preimage_mono (image_mono ?_)), hNonzero, hMass, ?_⟩
  · intro t ht
    by_contra hNot
    have htOff : (t : ℝ) ∉ B := fun ⟨s, hs, he⟩ => hNot ((Subtype.ext he) ▸ hs)
    exact ht (hVOff t (hImage.symm ▸ htOff))
  · exact (T.action_eq_weightedArc_of_realCoordinate γ hγ β hInv v hv hVAction).trans hRAction.symm

end MinMax.FlatTorus.AffineTorusAction
