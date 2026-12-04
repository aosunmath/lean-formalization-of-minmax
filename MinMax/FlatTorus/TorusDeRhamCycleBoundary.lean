import MinMax.FlatTorus.TorusDeRhamFlatCompletion
import MinMax.FlatTorus.TorusDeRhamMass

/-! # Classical boundary tests and mass on completed torus cycles -/

namespace MinMax.FlatTorus

open MeasureTheory Set UniformSpace

variable {basis : LatticeBasis}

attribute [local instance] torusAmbientPolyhedralFlatGroup torusIntegralFlatOneMetric
  torusDeRhamIntegralFlatOneMetric

/-- On a current with finite signed boundary, the continuous endpoint
operator vanishes exactly when the de Rham boundary is twice an integral
atomic current. -/
theorem torusDeRhamIntegralFlatOneEndpoint_mk_eq_zero_iff_atomicBoundary
    (R : TorusIntegerRectifiableOne basis) (u : torusIntegerAreaDensities basis)
    (d : Torus basis →₀ ℤ) (hR : HasTorusFiniteOrientedBoundary R.toVectorMeasure d) :
    let P : TorusIntegerFlatPresentation basis := (R.toRectifiableMeasure, u)
    let x : TorusDeRhamIntegralFlatOneModTwo basis :=
      QuotientAddGroup.mk (torusIntegerFlatPresentationToDeRham basis P)
    torusDeRhamIntegralFlatOneEndpoint basis (x : TorusDeRhamIntegralFlatOneCompletion basis) = 0 ↔
      ∃ e : Torus basis →₀ ℤ, ∀ ψ : TorusDeRhamZeroTest basis,
        torusDeRhamBoundary basis (torusIntegerFlatPresentationEval basis P) ψ =
          2 • endpointEval ψ.val e := by
  dsimp only
  rw [torusDeRhamIntegralFlatOneEndpoint_eq_ambient,
    torusDeRhamIntegralFlatOneCompletionEquiv_coe,
    torusDeRhamIntegralFlatOneAmbientComparison_mk]
  have hOld := torusIntegralFlatOneEndpoint_mk_eq_zero_iff_deRhamBoundary R u d hR
  unfold torusIntegralFlatOneEndpoint at hOld
  rw [Function.comp_apply, torusIntegralFlatOneCompletionEquiv_coe,
    torusIntegralFlatOneAmbientComparison_mk] at hOld
  exact hOld

/-- A finite-mass completed torus cycle has a closed de Rham representative
whose classical comass test bounds are exactly its allowable mass bounds. -/
theorem hasTorusDeRhamMassBound_iff_exists_closed_current
    (x : TorusDeRhamIntegralFlatOneCompletion basis)
    (hx : torusDeRhamIntegralFlatOneEndpoint basis x = 0) {B : ℝ} (hB : 0 ≤ B) :
    HasTorusDeRhamMassBound x B ↔
      ∃ R : TorusIntegerRectifiableOne basis,
        torusDeRhamBoundary basis
            (torusIntegerFlatPresentationEval basis (R.toRectifiableMeasure, 0)) = 0 ∧
          torusIntegerRectifiableOneToDeRhamCompletion R = x ∧
            ∀ η : TorusCInfOneForm basis,
              |vectorMeasureOneFormEval R.toVectorMeasure η.val| ≤ B * ‖η.val‖ := by
  rw [hasTorusDeRhamMassBound_iff_exists_rectifiable_cycle x hx B]
  constructor
  · rintro ⟨R, hClosed, hClass, hMass⟩
    refine ⟨R, ?_, hClass, (torusDeRhamOneMass_le_iff _ _ hB).mp hMass⟩
    funext ψ
    have h := (hasTorusFiniteOrientedBoundary_iff_deRhamBoundary
      (R.toRectifiableMeasure, 0) 0).mp hClosed ψ
    simpa only [map_zero, Pi.zero_apply] using h
  · rintro ⟨R, hClosed, hClass, hMass⟩
    refine ⟨R, ?_, hClass, (torusDeRhamOneMass_le_iff _ _ hB).mpr hMass⟩
    apply (hasTorusFiniteOrientedBoundary_iff_deRhamBoundary (R.toRectifiableMeasure, 0) 0).mpr
    intro ψ
    simp only [hClosed, map_zero, Pi.zero_apply]

end MinMax.FlatTorus
