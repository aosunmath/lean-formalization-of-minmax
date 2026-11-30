import MinMax.FlatTorus.LocalSingularLines
import MinMax.FlatTorus.QuotientBoundaryMeasure
import MinMax.FlatTorus.TorusPerimeterAcrossMirrors

/-!
# Finite lifted perimeter from regular quotient tests

Every planar chart of an effective action contains its singular preimage
in finitely many affine lines. Relative test bounds on the regular region
therefore suffice for finite perimeter upstairs. The normalized measure
of the invariant lift ignores the singular locus.
-/

namespace MinMax.FlatTorus.AffineTorusAction

open Filter MeasureTheory Metric Set
open scoped ENNReal

variable {G : Type*} [Group G] [Finite G] {basis : LatticeBasis} (A : AffineTorusAction G basis)

/-- A quotient filling with local distributional bounds on tests supported
in the regular part of its covering charts has finite lifted perimeter.
The normalized boundary measure gives zero mass to the singular strata. -/
theorem exists_liftTorusOrbitFillingBoundary_of_regular_test_bounds
    (hEffective : ∀ g : G, A.linear g = 1 → A.translation g = 0 → g = 1) :
    letI := A.torusMulAction
    let ν := torusOrbitArea G basis
    let q := torusOrbitProjection G basis
    ∀ (f : IndicatorFilling ν) (b : TorusOrbit G basis → ℝ), Measurable b → (∀ y, ‖b y‖ ≤ 1) →
      f.val =ᵐ[ν] b →
      (∀ x : Plane, ∃ R B : ℝ, 0 < R ∧ ∀ ψ : Plane → ℝ,
        ContDiff ℝ 1 ψ → HasCompactSupport ψ → tsupport ψ ⊆ ball x R →
        (∀ y, |ψ y| ≤ 1) →
        (∀ p ∈ tsupport ψ, ∀ g : G, g • (p : Torus basis) = (p : Torus basis) → g = 1) →
        ∀ v : Plane, |∫ p : Plane, b (q (p : Torus basis)) * fderiv ℝ ψ p v| ≤ B * ‖v‖) →
      ∃ U : VectorMeasure (Torus basis) Plane, IsFiniteMeasure U.variation ∧
        (∀ ω : SmoothTorusOneForm basis, areaDensityBoundary ω.val ω.property (liftTorusOrbitFilling f).val =
          vectorMeasureOneFormEval U ω.val) ∧
        A.quotientBoundaryMeasure U (q '' {y | ∃ g : G, g ≠ 1 ∧ A.smulHomeomorph g y = y}) = 0 := by
  dsimp only
  let _ := A.torusMulAction
  let ν := torusOrbitArea G basis
  let q := torusOrbitProjection G basis
  intro f b hb hBound hf hTests
  let F := b ∘ q
  have hq : MeasurePreserving q (latticeArea basis) ((Nat.card G : ℝ≥0∞) • ν) :=
    ⟨(continuous_torusOrbitProjection G basis).measurable, map_latticeArea_torusOrbitProjection⟩
  have hAE : (liftTorusOrbitFilling f).val =ᵐ[latticeArea basis] F :=
    (liftTorusOrbitFilling_ae f).trans (hq.quasiMeasurePreserving.ae (Measure.ae_smul_measure hf _))
  obtain ⟨U, hU, hTest⟩ := exists_torusAreaDensityBoundary_of_local_cover_mirror_test_bounds
    (liftTorusOrbitFilling f).val F (hb.comp hq.measurable) (fun y => hBound (q y)) hAE (by
      intro y
      obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective y
      obtain ⟨r, n, ξ, hr, hξ, hFree⟩ := A.exists_local_singularLines hEffective x
      obtain ⟨R, B, hR, hLocal⟩ := hTests x
      refine ⟨x, min r R, B, n, ξ, (fun i => ξ i x), rfl, lt_min hr hR, hξ, ?_⟩
      intro ψ hψ hψC hSupp hψNorm hOff v
      apply hLocal ψ hψ hψC (hSupp.trans (ball_subset_ball (min_le_right _ _))) hψNorm _ v
      intro p hp
      refine hFree p (ball_subset_ball (min_le_left _ _) (hSupp hp)) (fun i h => ?_)
      have hMem : p ∈ ⋃ j, {z | ξ j z = ξ j x} := mem_iUnion.mpr ⟨i, h⟩
      exact (notMem_tsupport_iff_eventuallyEq.mpr (hOff p hMem)) hp)
  let _ := hU
  exact ⟨U, hU, hTest, A.quotientBoundaryMeasure_singular_eq_zero hEffective
    (liftTorusOrbitFilling f) (fun g => A.ae_affineInvariant_liftTorusOrbitFilling g f) U hTest⟩

end MinMax.FlatTorus.AffineTorusAction
