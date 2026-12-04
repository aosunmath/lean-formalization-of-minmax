import MinMax.FlatTorus.TorusIntegerDensityBoundaryParity
import MinMax.FlatTorus.TorusRectifiableInessentialFilling

/-! # Homological inessentiality of rectifiable carrier cycles -/

namespace MinMax.FlatTorus

open MeasureTheory Set
open scoped ENNReal

variable {basis : LatticeBasis}

/-- On a finite-length measured inessential carrier, every closed integer
rectifiable cycle whose variation is concentrated on the carrier has zero winding. -/
theorem totalVector_eq_zero_of_rectifiableCycleOn_measuredArcInessential
    {S : Set (Torus basis)} (hS : MeasurableSet S)
    (hSL : (μH[1] : Measure (Torus basis)) S < ∞) (hSI : MeasuredArcInessential S)
    (U : torusRectifiableCyclesOn basis S) : U.val univ = 0 :=
  totalVector_eq_zero_of_areaIntegerDensityBoundary
    (torusRectifiableInessentialFilling hS hSL hSI U).val U.val
    (torusRectifiableInessentialFilling_boundary hS hSL hSI U)

end MinMax.FlatTorus
