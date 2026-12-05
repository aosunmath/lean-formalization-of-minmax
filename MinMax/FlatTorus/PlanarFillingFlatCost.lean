import MinMax.FlatTorus.TorusOrientedRectifiableFlatNorm
import MinMax.FlatTorus.TorusPlanarFillingLift

/-!
# Flat-cost control from an independently prescribed planar filling

The smooth boundary action of a single planar chart density gives an admissible
filling in the unrestricted oriented rectifiable flat cost.  Its cost is
exactly the planar `L¹` mass.
-/

namespace MinMax.FlatTorus

open Filter Function MeasureTheory Set

variable {basis : LatticeBasis}

/-- If an integer rectifiable torus current has the smooth boundary action
prescribed by an integer `L¹` density on one injective planar sheet, then its
unrestricted oriented flat norm is at most the planar `L¹` mass. -/
theorem torusOrientedRectifiableFlatNorm_le_planarSheetMass
    (V : Set Plane) (hV : MeasurableSet V)
    (hFinite : (volume : Measure Plane) V ≠ ⊤)
    (hInj : InjOn (fun x : Plane => (x : Torus basis)) V)
    (a : Lp ℝ 1 ((volume : Measure Plane).restrict V))
    (haInt : ∀ᵐ x : Plane ∂((volume : Measure Plane).restrict V),
      ∃ k : ℤ, a x = k)
    (U : torusIntegerRectifiableOneMeasures basis)
    (hBoundary : ∀ ω : SmoothTorusOneForm basis,
      vectorMeasureOneFormEval U.val ω.val =
        ∫ x : Plane, a x *
          planarExteriorDerivativeCoefficient
            (fun y : Plane => ω.val (y : Torus basis)) x
          ∂((volume : Measure Plane).restrict V)) :
    torusOrientedRectifiableFlatNorm U ≤ ‖a‖ := by
  obtain ⟨u, hAgree, hSupport, hNorm, hInt⟩ :=
    exists_torusDensity_lift_planarSheet V hV hFinite hInj a haInt
  let uInt : torusIntegerAreaDensities basis := ⟨u, hInt⟩
  apply torusOrientedRectifiableFlatNorm_le_cost U
  refine ⟨0, uInt, ?_, ?_⟩
  · intro ω
    rw [hBoundary ω,
      areaDensityBoundary_eq_planar_of_supported_lift
        V hV hFinite hInj a u hAgree hSupport ω]
    simp
  · change ‖a‖ = (0 : VectorMeasure (Torus basis) Plane).variation.real univ + ‖u‖
    simp [hNorm]

end MinMax.FlatTorus
