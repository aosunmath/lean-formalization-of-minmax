import MinMax.FlatTorus.QuotientAreaCurrentPlanarLift
import MinMax.FlatTorus.QuotientIntrinsicRectifiableFlatDistance

/-! # Relative flat costs with intrinsic integer-rectifiable fillings -/

namespace MinMax.FlatTorus.AffineTorusAction

open MeasureTheory Set
open MinMax.MetricCurrent

variable {G : Type*} [Group G] [Fintype G] {basis : LatticeBasis} (A : AffineTorusAction G basis)

/-- Relative flat costs using intrinsic integer-rectifiable currents in
both dimensions and testing the decomposition modulo twice such an action. -/
def relativeMetricCurrentMixedActionCosts :
    letI := A.torusMulAction
    letI := A.orbitMetric
    ({f : LipschitzTest (TorusOrbit G basis) // A.IsRelativeCoefficientTest f} →
      LipschitzTest (TorusOrbit G basis) → ℝ) → Set ℝ := by
  let _ := A.torusMulAction
  let _ := A.orbitMetric
  exact fun a => {c | ∃ (R H : A.IntrinsicRectifiableOne) (U W : MetricTwoCurrent (TorusOrbit G basis)),
    U.IsIntegerRectifiable ∧ W.IsIntegerRectifiable ∧
    (∀ (f : {f : LipschitzTest (TorusOrbit G basis) // A.IsRelativeCoefficientTest f}) π,
      a f π - 2 * (H.val.action f.val π + W.boundaryAction f.val π) =
        R.val.action f.val π + U.boundaryAction f.val π) ∧
    c = (R.val.control : Measure (TorusOrbit G basis)).real univ +
      (U.control : Measure (TorusOrbit G basis)).real univ}

/-- Every decomposition with intrinsic integer-rectifiable area terms
gives an admissible planar decomposition of no greater cost. -/
theorem exists_planarFlatCost_le_of_metricCurrent
    (hEffective : ∀ g : G, A.linear g = 1 → A.translation g = 0 → g = 1) :
    letI := A.torusMulAction
    letI := A.orbitMetric
    ∀ a c, c ∈ A.relativeMetricCurrentMixedActionCosts a →
      ∃ d ∈ A.relativeIntrinsicMixedActionCosts a {T | T.IsIntegerRectifiable}, d ≤ c := by
  let _ := A.torusMulAction
  let _ := A.orbitMetric
  intro a
  rintro c ⟨R, H, U, W, hU, hW, hEq, rfl⟩
  obtain ⟨V, hV, hMass, hAct⟩ := A.exists_regularPlanarFilling_of_integerRectifiable_areaCurrent hEffective U hU
  obtain ⟨J, hJ, _, hJAct⟩ := A.exists_regularPlanarFilling_of_integerRectifiable_areaCurrent hEffective W hW
  refine ⟨_, ⟨R.val, H.val, V, J, R.property, H.property, hV, hJ, ?_, rfl⟩,
    add_le_add (le_refl _) hMass⟩
  intro f π
  simpa only [MetricTwoCurrent.boundaryAction, hAct, hJAct,
    A.quotientPlanarDensityAction_const_one] using hEq f π

/-- A mass-preserving realization of planar fillings as intrinsic
integer-rectifiable two-currents identifies the two flat-cost infima. -/
theorem sInf_relativeMetricCurrentMixedActionCosts_eq_planar_of_realization
    (hEffective : ∀ g : G, A.linear g = 1 → A.translation g = 0 → g = 1) :
    letI := A.torusMulAction
    letI := A.orbitMetric
    (∀ U : PlanarIntegerSheetFilling, A.IsRegularPlanarFilling U →
      ∃ T : MetricTwoCurrent (TorusOrbit G basis), T.IsIntegerRectifiable ∧
        (T.control : Measure (TorusOrbit G basis)).real univ ≤ ‖U.density‖ ∧
        ∀ f π ρ, T.action f π ρ = A.quotientPlanarDensityAction U.sheet U.density f π ρ) →
    ∀ a, sInf (A.relativeMetricCurrentMixedActionCosts a) =
      sInf (A.relativeIntrinsicMixedActionCosts a {T | T.IsIntegerRectifiable}) := by
  let _ := A.torusMulAction
  let _ := A.orbitMetric
  intro hRealize a
  let I := A.relativeMetricCurrentMixedActionCosts a
  let P := A.relativeIntrinsicMixedActionCosts a {T | T.IsIntegerRectifiable}
  have hToIntrinsic (c) (hc : c ∈ P) : ∃ d ∈ I, d ≤ c := by
    obtain ⟨R, H, U, W, hR, hH, hU, hW, hEq, rfl⟩ := hc
    obtain ⟨V, hV, hMass, hAct⟩ := hRealize U hU
    obtain ⟨J, hJ, _, hJAct⟩ := hRealize W hW
    refine ⟨_, ⟨⟨R, hR⟩, ⟨H, hH⟩, V, J, hV, hJ, ?_, rfl⟩, add_le_add (le_refl _) hMass⟩
    intro f π
    simp only [MetricTwoCurrent.boundaryAction, hAct, hJAct, A.quotientPlanarDensityAction_const_one]
    exact hEq f π
  have hToPlanar (c) (hc : c ∈ I) : ∃ d ∈ P, d ≤ c :=
    A.exists_planarFlatCost_le_of_metricCurrent hEffective a c hc
  change sInf I = sInf P
  by_cases hP : P.Nonempty
  · have hI : I.Nonempty := by
      obtain ⟨c, hc⟩ := hP
      obtain ⟨d, hd, _⟩ := hToIntrinsic c hc
      exact ⟨d, hd⟩
    have hPb : BddBelow P := ⟨0, by
      rintro _ ⟨R, _, U, _, _, _, _, _, _, rfl⟩
      exact add_nonneg (measureReal_nonneg (μ := (R.control : Measure (TorusOrbit G basis)))) (norm_nonneg U.density)⟩
    have hIb : BddBelow I := ⟨0, by
      rintro _ ⟨_, _, _, _, _, _, _, rfl⟩
      exact add_nonneg measureReal_nonneg measureReal_nonneg⟩
    apply le_antisymm (le_csInf hP ?_) (le_csInf hI ?_)
    · intro p hp
      obtain ⟨i, hi, hp'⟩ := hToIntrinsic p hp
      exact (csInf_le hIb hi).trans hp'
    · intro i hi
      obtain ⟨p, hp, hi'⟩ := hToPlanar i hi
      exact (csInf_le hPb hp).trans hi'
  · have hI : ¬I.Nonempty := by
      rintro ⟨c, hc⟩
      obtain ⟨d, hd, _⟩ := hToPlanar c hc
      exact hP ⟨d, hd⟩
    rw [Set.not_nonempty_iff_eq_empty.mp hI, Set.not_nonempty_iff_eq_empty.mp hP]

end MinMax.FlatTorus.AffineTorusAction
