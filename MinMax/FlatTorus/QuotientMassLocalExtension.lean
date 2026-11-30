import MinMax.FlatTorus.AffineInvariantMassContraction
import MinMax.FlatTorus.PlanarAffineHalfspaceTrace
import MinMax.FlatTorus.QuotientMassBallExtension

/-!
# Local mass contractions on effective finite affine quotients

The affine halfspace estimate applies to the bounded sectors of each
point stabilizer, including along mirrors and at their junctions.
-/

namespace MinMax.FlatTorus

open Metric Set
open scoped unitInterval

theorem hasNonnegativePlanarRestrictionBound_affineHalfspace (ξ : Plane →L[ℝ] ℝ) (t : ℝ) :
    HasNonnegativePlanarRestrictionBound ({x | t < ξ x} : Set Plane)
      (measurableSet_lt measurable_const ξ.continuous.measurable) := by
  by_cases hξ : ξ = 0
  · subst ξ
    by_cases ht : t < 0
    · exact hasNonnegativePlanarRestrictionBound_univ.congr (by ext x; simp [ht])
    · exact hasNonnegativePlanarRestrictionBound_empty.congr (by ext x; simp [ht])
  · refine ⟨9, 8 * planarBoxTransitionDerivBound, by norm_num,
      mul_nonneg (by norm_num) planarBoxTransitionDerivBound_nonneg, fun u U _ hU hu => ?_⟩
    exact exists_planarAffineHalfspaceRestrict_boundary_mass_le_variation_add_norm u U hU ξ hξ t hu

namespace AffineTorusAction

variable {G : Type*} [Group G] [Finite G] {basis : LatticeBasis} (A : AffineTorusAction G basis)

/-- A compact family sufficiently close to an anchor on an effective
finite affine quotient contracts inside a prescribed mass neighborhood. -/
theorem exists_quotientMass_contraction_near_anchor
    {X : Type*} [TopologicalSpace X] [CompactSpace X] [LocallyCompactSpace X]
    (hEffective : ∀ g : G, A.linear g = 1 → A.translation g = 0 → g = 1)
    {ε : ℝ} (hε : 0 < ε) :
    letI := A.torusMulAction
    letI := quotientIndicatorMassMetric (G := G) (basis := basis)
    ∃ δ > 0, ∀ (a : FinitePerimeterQuotientIndicatorClass G basis)
      (b : C(X, FinitePerimeterQuotientIndicatorClass G basis)),
      (∀ x, dist a (b x) ≤ δ) →
      ∃ p : C(X × I, FinitePerimeterQuotientIndicatorClass G basis),
        (∀ x, p (x, 0) = a ∧ p (x, 1) = b x) ∧ ∀ x t, dist a (p (x, t)) ≤ ε :=
  A.exists_quotientMass_contraction_near_anchor_of_halfspace_trace
    hEffective hasNonnegativePlanarRestrictionBound_affineHalfspace hε

/-- Sphere data close in quotient mass extend over the ball with fixed
boundary, a specified center, and controlled normalized perimeter. -/
theorem exists_quotientMass_ball_extension_near_anchor
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [ProperSpace V]
    [Nonempty (sphere (0 : V) 1)]
    (hEffective : ∀ g : G, A.linear g = 1 → A.translation g = 0 → g = 1)
    {ε : ℝ} (hε : 0 < ε) :
    letI := A.torusMulAction
    letI := quotientIndicatorMassMetric (G := G) (basis := basis)
    ∃ δ > 0, ∀ (a : FinitePerimeterQuotientIndicatorClass G basis)
      (b : C(sphere (0 : V) 1, FinitePerimeterQuotientIndicatorClass G basis)),
      (∀ x, dist a (b x) ≤ δ) →
      ∃ p : C(closedBall (0 : V) 1, FinitePerimeterQuotientIndicatorClass G basis),
        p ⟨0, mem_closedBall_self zero_le_one⟩ = a ∧
        (∀ x : sphere (0 : V) 1, p ⟨x.val, sphere_subset_closedBall x.property⟩ = b x) ∧
        ∀ x, dist a (p x) ≤ ε ∧
          torusFinitePerimeterClassPerimeter (liftQuotientMassClass (p x)) / (Nat.card G : ℝ) ≤
            torusFinitePerimeterClassPerimeter (liftQuotientMassClass a) / (Nat.card G : ℝ) + ε := by
  let _ := A.torusMulAction
  have : CompactSpace (sphere (0 : V) 1) := isCompact_iff_compactSpace.mp (isCompact_sphere _ _)
  exact exists_quotientMass_ball_extension_of_sphere_contractions
    (A.exists_quotientMass_contraction_near_anchor (X := sphere (0 : V) 1) hEffective hε)

end AffineTorusAction

end MinMax.FlatTorus
