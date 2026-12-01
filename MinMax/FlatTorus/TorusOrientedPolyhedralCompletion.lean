import MinMax.FlatTorus.TorusOrientedPolyhedralFlatCost
import MinMax.FlatTorus.TorusPolyhedralFlatCompletion

/-! # Completing mod-two boundaries in their polyhedral flat metric -/

namespace MinMax.FlatTorus

open MeasureTheory Set
open scoped ENNReal

variable {basis : LatticeBasis}

/-- The metric on mod-two oriented boundaries, whose cost has an explicit
polyhedral residual-plus-filling formula. -/
@[instance_reducible] noncomputable def torusOrientedPolyhedralFlatMetric (basis : LatticeBasis) :
    MetricSpace (TorusPolyhedralBoundariesModTwo basis) :=
  MetricSpace.induced (torusParityOfPolyhedralBoundary (basis := basis))
    torusParityOfPolyhedralBoundary_injective (torusIndicatorFlatMetric (basis := basis))

theorem dist_torusPolyhedralBoundaryModTwo (a b : torusPolyhedralDensities basis) :
    letI := torusOrientedPolyhedralFlatMetric basis
    dist (torusPolyhedralBoundaryModTwo basis a) (torusPolyhedralBoundaryModTwo basis b) =
      sInf (torusOrientedPolyhedralFlatCosts a b) := by
  let _ := torusOrientedPolyhedralFlatMetric basis
  change torusIndicatorFlatDist (torusParityOfPolyhedralBoundary (torusPolyhedralBoundaryModTwo basis a))
    (torusParityOfPolyhedralBoundary (torusPolyhedralBoundaryModTwo basis b)) = _
  rw [torusParityOfPolyhedralBoundary_boundaryModTwo, torusParityOfPolyhedralBoundary_boundaryModTwo]
  exact torusIndicatorFlatDist_eq_inf_oriented_polyhedral a b

theorem isometry_torusParityOfPolyhedralBoundary :
    letI := torusOrientedPolyhedralFlatMetric basis
    letI := torusIndicatorFlatMetric (basis := basis)
    Isometry (torusParityOfPolyhedralBoundary (basis := basis)) := by
  let _ := torusOrientedPolyhedralFlatMetric basis
  let _ := torusIndicatorFlatMetric (basis := basis)
  exact Isometry.of_dist_eq fun _ _ => rfl

/-- The indicator flat space is the completion of oriented polyhedral
boundaries modulo two in their residual-plus-filling flat metric. -/
noncomputable def torusOrientedPolyhedralFlatCompletion (basis : LatticeBasis) :
    letI := torusOrientedPolyhedralFlatMetric basis
    AbstractCompletion (TorusPolyhedralBoundariesModTwo basis) := by
  let _ := torusOrientedPolyhedralFlatMetric basis
  let _ := torusIndicatorFlatMetric (basis := basis)
  exact ⟨IndicatorFilling.ComplementQuotient (latticeArea basis), torusParityOfPolyhedralBoundary,
    inferInstance, completeSpace_torusIndicatorFlatMetric, inferInstance,
    isometry_torusParityOfPolyhedralBoundary.isUniformInducing, denseRange_torusParityOfPolyhedralBoundary⟩

/-- Closing the polyhedral boundaries with an oriented representative of
mass at most `B` gives exactly the same sublevel of the indicator perimeter. -/
theorem closure_torusOrientedPolyhedralMass_le (B : ℝ≥0∞) :
    letI := torusIndicatorFlatMetric (basis := basis)
    closure (torusParityOfPolyhedralBoundary (basis := basis) '' {Z |
      ∃ U : TorusPolyhedralBoundaries basis, QuotientAddGroup.mk U = Z ∧ U.val.val.variation univ ≤ B}) =
        {c | torusIndicatorClassPerimeter c ≤ B} := by
  let _ := torusIndicatorFlatMetric (basis := basis)
  rw [← closure_torusPolyhedralParity_perimeter_le B]
  congr 1
  ext c
  constructor
  · rintro ⟨Z, ⟨U, hU, hMass⟩, rfl⟩
    refine ⟨?_, ?_⟩
    · rw [← range_torusParityOfPolyhedralBoundary]
      exact mem_range_self Z
    · obtain ⟨V, _, hPer, hLe⟩ := exists_leastVariation_torusPolyhedralBoundary Z
      exact hPer ▸ ((hLe U hU) univ).trans hMass
  · rintro ⟨hc, hMass⟩
    rw [← range_torusParityOfPolyhedralBoundary] at hc
    obtain ⟨Z, rfl⟩ := hc
    obtain ⟨U, hU, hPer, _⟩ := exists_leastVariation_torusPolyhedralBoundary Z
    exact ⟨Z, ⟨U, hU, hPer.trans_le hMass⟩, rfl⟩

end MinMax.FlatTorus
