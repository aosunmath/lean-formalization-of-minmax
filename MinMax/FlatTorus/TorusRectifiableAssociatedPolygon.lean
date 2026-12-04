import MinMax.FlatTorus.QuotientRectifiableBoundaryMeasure
import MinMax.FlatTorus.TorusDensityPolygonPerimeter
import MinMax.FlatTorus.TorusRectifiablePolygonStrata

/-! # The associated polygon of a completed torus boundary -/

namespace MinMax.FlatTorus

open MeasureTheory Set

variable {basis : LatticeBasis}

attribute [local instance] torusAmbientPolyhedralFlatGroup

/-- The half-windings of all mass-attaining closed rectifiable representatives
of a finite-perimeter torus boundary generate its associated lattice polygon.
The half-perimeter of this polygon is at most the slice mass. -/
theorem exists_rectifiable_associatedPolygon_of_finitePerimeter
    (f : FinitePerimeterFilling basis) :
    let x := torusIndicatorBoundaryInAmbientCompletion basis (IndicatorFilling.project _ f.val)
    ∃ P : LatticePolygon basis,
      P.halfPerimeter ≤ torusAreaDensityPerimeter f.val.val ∧
      ∀ z, z ∈ P.generators ↔ ∃ R : TorusIntegerRectifiableOne basis,
        HasTorusFiniteOrientedBoundary R.toVectorMeasure 0 ∧ R.modTwoClass = x ∧
        R.toVectorMeasure.variation.real univ = sInf {b | HasTorusAmbientMassBound x b} ∧
        R.toVectorMeasure univ = (2 : ℝ) • (z : Plane) := by
  intro x
  obtain ⟨W, hWFin, hW⟩ := (torusAreaDensityPerimeter_ne_top_iff _).mp f.property
  let _ := hWFin
  obtain ⟨P, hPer, hRealizes⟩ := exists_torusDensity_associatedPolygon f.val W hW
  have hMass : sInf {b | HasTorusAmbientMassBound x b} = W.variation.real univ :=
    sInf_torusAmbientMassBounds_indicatorBoundary f.val W hW
  refine ⟨P, ?_, fun z => ?_⟩
  · rwa [torusAreaDensityPerimeter_eq_variation_univ _ W hW]
  · rw [hRealizes z, hMass]
    exact density_halfLabel_iff_rectifiable_halfLabel _ _ z

end MinMax.FlatTorus
