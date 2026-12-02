import MinMax.FlatTorus.TorusArcEndpointApproximation
import MinMax.FlatTorus.TorusLoopFamilyAmbientApproximation

/-! # Comparing polyhedral approximants with geometric density parity -/

namespace MinMax.FlatTorus

open Filter MeasureTheory Metric Set Topology UniformSpace

variable {basis : LatticeBasis}

/-- For a closed finite arc chain of even winding, its ambient flat class
agrees with the embedding of its analytic indicator parity. -/
theorem torusArcGeneratedInAmbientCompletion_eq_indicatorBoundary_of_parity
    (U : torusArcGeneratedOneChains basis) (hEnd : torusArcGeneratedEndpoint basis U = 0)
    (z : lattice basis) (hz : U.val univ = (z : Plane) + (z : Plane))
    (c : IndicatorFilling.ComplementQuotient (latticeArea basis)) (hc : HasTorusDensityParity U.val c) :
    torusArcGeneratedInAmbientCompletion basis U = torusIndicatorBoundaryInAmbientCompletion basis c := by
  let _ := torusAmbientPolyhedralFlatGroup basis
  obtain ⟨P, u, hPV, hP, hu, hInt, hT⟩ := U.property.exists_endpointPreserving_polyhedralApproximation
  have hD (n : ℕ) : dist (torusPolyhedralOneChainModTwo basis (P n) : TorusAmbientFlatChains basis)
      (torusIndicatorBoundaryInAmbientCompletion basis c) ≤ ‖u n‖ :=
    dist_polyhedral_closedApproximation_indicator_le U.val (P n) ((hPV n).1.trans hEnd) (hPV n).2 z hz c hc
      (u n) (hInt n) (hT n)
  have hLimit := hP.dist (tendsto_const_nhds (x := torusIndicatorBoundaryInAmbientCompletion basis c))
  have hZero : Tendsto (fun n => ‖u n‖) atTop (𝓝 (0 : ℝ)) := by simpa only [norm_zero] using hu.norm
  exact dist_le_zero.mp (le_of_tendsto_of_tendsto' hLimit hZero hD)

end MinMax.FlatTorus
