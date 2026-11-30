import MinMax.FlatTorus.PlanarBoxTraceStability
import MinMax.FlatTorus.TorusSmallMassContraction

/-!
# Local extension in the torus mass topology

The planar trace estimate supplies the fixed-square bounds needed for
joint contractions and extensions over parameter balls.
-/

namespace MinMax.FlatTorus

open MeasureTheory Metric Set Topology
open scoped ENNReal unitInterval

variable {basis : LatticeBasis}

/-- One scale gives bounded restrictions to all sufficiently small
projected planar squares on the torus. -/
theorem exists_uniform_torusSquareRestrictionBound (basis : LatticeBasis) :
    ∃ R > 0, ∀ (o : Plane) (r : ℝ), 0 < r → 2 * r < R →
      HasTorusIndicatorRestrictionBound ((fun p : Plane => (p : Torus basis)) '' planarDyadicSquare o r)
        (measurableSet_image_torusProjection (measurableSet_planarDyadicSquare _ _)) := by
  apply exists_uniform_torusSquareRestrictionBound_of_planar_trace basis
  intro o r hr _
  refine ⟨9, 8 * planarBoxTransitionDerivBound, by norm_num,
    mul_nonneg (by norm_num) planarBoxTransitionDerivBound_nonneg, fun v W _ hW hv _ => ?_⟩
  exact exists_planarBoxRestrict_boundary_mass_le_variation_add_norm v W hW
    (lt_add_of_pos_right (o 0) hr) (lt_add_of_pos_right (o 1) hr) (hv.mono fun _ h => h.1)

private theorem latticeArea_univ_ne_zero (basis : LatticeBasis) : latticeArea basis univ ≠ 0 := by
  rw [latticeArea_univ]
  exact ENNReal.ofReal_pos.mpr (abs_pos.mpr (signedLatticeArea_ne_zero basis)) |>.ne'

/-- A compact family of torus classes in a sufficiently small mass ball
has a joint contraction within a prescribed mass neighborhood. -/
theorem exists_torusMass_contraction_near_anchor
    {X : Type*} [TopologicalSpace X] [CompactSpace X] [LocallyCompactSpace X]
    {ε : ℝ} (hε : 0 < ε) :
    letI := torusIndicatorMassMetric (basis := basis)
    ∃ δ > 0, ∀ (a : FinitePerimeterIndicatorClass basis) (b : C(X, FinitePerimeterIndicatorClass basis)),
      (∀ x, dist a (b x) ≤ δ) →
      ∃ p : C(X × I, FinitePerimeterIndicatorClass basis),
        (∀ x, p (x, 0) = a ∧ p (x, 1) = b x) ∧ ∀ x t, dist a (p (x, t)) ≤ ε :=
  exists_torusMass_contraction_near_anchor_of_restriction_bounds
    (exists_uniform_torusSquareRestrictionBound basis) (latticeArea_univ_ne_zero basis) hε

/-- A mass-close boundary family on a parameter sphere extends over its
ball, with arbitrarily small room in mass distance and perimeter. -/
theorem exists_torusMass_ball_extension_near_anchor
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [ProperSpace V]
    [Nonempty (sphere (0 : V) 1)] {ε : ℝ} (hε : 0 < ε) :
    letI := torusIndicatorMassMetric (basis := basis)
    ∃ δ > 0, ∀ (a : FinitePerimeterIndicatorClass basis) (b : C(sphere (0 : V) 1, FinitePerimeterIndicatorClass basis)),
      (∀ x, dist a (b x) ≤ δ) →
      ∃ p : C(closedBall (0 : V) 1, FinitePerimeterIndicatorClass basis),
        p ⟨0, mem_closedBall_self zero_le_one⟩ = a ∧
        (∀ x : sphere (0 : V) 1, p ⟨x.val, sphere_subset_closedBall x.property⟩ = b x) ∧
        ∀ x, dist a (p x) ≤ ε ∧ torusFinitePerimeterClassPerimeter (p x) ≤
          torusFinitePerimeterClassPerimeter a + ε :=
  exists_torusMass_ball_extension_near_anchor_of_restriction_bounds
    (exists_uniform_torusSquareRestrictionBound basis) (latticeArea_univ_ne_zero basis) hε

end MinMax.FlatTorus
