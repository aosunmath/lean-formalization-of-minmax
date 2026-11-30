import MinMax.FlatTorus.AffineOrbitMassPath
import MinMax.FlatTorus.AffineRegularSquare
import MinMax.FlatTorus.TorusDyadicPrefixPath

/-!
# Local quotient mass paths on the regular locus

Form the orbit sum of a path supported on one square in a covering sheet.
The resulting invariant path descends, with the group order canceled by
the quotient normalization of perimeter.
-/

namespace MinMax.FlatTorus.AffineTorusAction

open Filter MeasureTheory Set
open scoped ENNReal Pointwise

variable {G : Type*} [Group G] [Finite G] {basis : LatticeBasis} (A : AffineTorusAction G basis)

set_option maxHeartbeats 1100000 in
/-- An indicator supported on the orbit of a small square on the regular
locus admits a quotient mass path from the empty class. Its normalized
perimeter bound is the variation on one square plus a universal multiple
of the square's side length. -/
theorem exists_quotientMass_path_of_supported_regular_square (o : Plane) :
    letI := A.torusMulAction
    letI := quotientIndicatorMassMetric (G := G) (basis := basis)
    (∀ g : G, g • (o : Torus basis) = (o : Torus basis) → g = 1) →
    ∃ R > 0, ∀ (r : ℝ), 0 < r → 2 * r < R →
      let S := (fun x : Plane => (x : Torus basis)) '' planarDyadicSquare o r
      ∀ (f : A.QuotientFinitePerimeterFilling) (U : VectorMeasure (Torus basis) Plane),
        ∀ [IsFiniteMeasure U.variation],
        (∀ ω : SmoothTorusOneForm basis, areaDensityBoundary ω.val ω.property
          (liftTorusOrbitFilling f.val).val = vectorMeasureOneFormEval U ω.val) →
        (∀ᵐ x ∂latticeArea basis, x ∉ (⋃ g : G, g • S) → (liftTorusOrbitFilling f.val).val x = 0) →
        ∃ p : Path (A.quotientMassClass A.emptyQuotientFinitePerimeterFilling) (A.quotientMassClass f),
          ∀ t, torusFinitePerimeterClassPerimeter (liftQuotientMassClass (p t)) / (Nat.card G : ℝ) ≤
            U.variation.real S + (2 * planarBoxRestrictionConstant) * (3 * r) := by
  let _ := A.torusMulAction
  let _ := torusIndicatorMassMetric (basis := basis)
  let _ := quotientIndicatorMassMetric (G := G) (basis := basis)
  intro hFree
  obtain ⟨R₁, hR₁, hDisjoint⟩ := A.exists_pairwiseDisjoint_translates_of_small_regular_square o hFree
  obtain ⟨R₂, hR₂, hSquare⟩ := exists_uniform_torusMass_dyadicSquare_paths basis
  refine ⟨min R₁ R₂, lt_min hR₁ hR₂, fun r hr hSmall => ?_⟩
  dsimp only
  let S := (fun x : Plane => (x : Torus basis)) '' planarDyadicSquare o r
  intro f U _ hU hSupport
  let u := liftTorusOrbitFilling f.val
  have hS : MeasurableSet S := measurableSet_image_torusProjection (measurableSet_planarDyadicSquare o r)
  obtain ⟨b, hb, γ, hγ, _⟩ := hSquare r hr (hSmall.trans_le (min_le_right _ _)) u U hU o
  have hPrefix : torusDyadicPrefixFilling u o r 0 1 = torusRestrictedFilling u S hS := by
    unfold torusDyadicPrefixFilling torusRestrictedFilling
    apply Subtype.ext
    refine densitySplice_congr_set ?_
      (measurableSet_image_torusProjection (measurableSet_planarDyadicPrefix o r 0 1)) hS 0 u.val
    exact congrArg ((fun p : Plane => (p : Torus basis)) '' ·) (by
      simpa only [pow_zero] using planarDyadicPrefix_full o hr.le 0)
  rw [hPrefix] at hb
  have hSep : Pairwise (fun g h : G => Disjoint (g • S) (h • S)) :=
    hDisjoint r (hSmall.trans_le (min_le_left _ _))
  exact A.exists_quotientMass_path_of_orbit_patch f S hS hSep.aedisjoint hSupport b hb γ _ hγ

end MinMax.FlatTorus.AffineTorusAction
