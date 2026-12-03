import MinMax.FlatTorus.TorusEndpointPreservingArcApproximation
import MinMax.FlatTorus.TorusFiniteEndpointSeparation

/-! # The cycle condition for rectifiable representatives with finite endpoint -/

namespace MinMax.FlatTorus

variable {basis : LatticeBasis}

attribute [local instance] torusAmbientPolyhedralFlatGroup torusIntegralFlatOneMetric

/-- An integral-flat presentation with finite signed distributional endpoint
is a cycle exactly when every endpoint has even multiplicity. -/
theorem torusIntegralFlatOneEndpoint_mk_eq_zero_iff
    (R : TorusIntegerRectifiableOne basis) (u : torusIntegerAreaDensities basis)
    (d : Torus basis →₀ ℤ) (hR : HasTorusFiniteOrientedBoundary R.toVectorMeasure d) :
    torusIntegralFlatOneEndpoint basis (QuotientAddGroup.mk (R.toRectifiableMeasure, u) : TorusIntegralFlatOneModTwo basis) = 0 ↔
      ∀ q, (d q : ZMod 2) = 0 := by
  obtain ⟨P, hP⟩ := exists_torusPolyhedralOneChain_endpoint d hR.degree_eq_zero
  rw [torusIntegralFlatOneEndpoint_mk_of_exact_boundary R u d hR P hP,
    torusAmbientEndpoint_polyhedral_eq_zero_iff, torusPolyhedralEndpointModTwo_mk, hP, Finsupp.ext_iff]
  rfl

end MinMax.FlatTorus
