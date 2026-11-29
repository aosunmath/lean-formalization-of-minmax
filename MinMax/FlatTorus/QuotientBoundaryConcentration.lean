import MinMax.FlatTorus.QuotientBoundaryMeasure

/-!
# Ball bounds under quotient normalization

A quotient ball lifts to at most one ball per group element. In the other
direction, any upstairs ball is contained in the lift of its image ball.
-/

namespace MinMax.FlatTorus.AffineTorusAction

open MeasureTheory Metric Set
open scoped ENNReal

variable {G : Type*} [Group G] [Finite G] {basis : LatticeBasis} (A : AffineTorusAction G basis)

/-- A uniform bound on balls upstairs is also a bound on quotient balls of
the same radius after dividing the pushforward by the group order. -/
theorem quotientBoundaryMeasure_ball_le_of_upstairs_ball_le
    (U : VectorMeasure (Torus basis) Plane) (r : ℝ) (m : ℝ≥0∞)
    (h : ∀ x : Torus basis, U.variation (ball x r) ≤ m) :
    letI := A.torusMulAction
    letI := A.orbitMetric
    ∀ x : TorusOrbit G basis, A.quotientBoundaryMeasure U (ball x r) ≤ m := by
  let := A.torusMulAction
  let := A.orbitMetric
  let := Fintype.ofFinite G
  intro x
  obtain ⟨y, rfl⟩ := Quotient.mk''_surjective x
  rw [A.quotientBoundaryMeasure_apply U _ measurableSet_ball]
  change U.variation ((orbitQuotientProjection G (Torus basis)) ⁻¹'
    ball (orbitQuotientProjection G (Torus basis) y) r) / (Nat.card G : ℝ≥0∞) ≤ m
  rw [preimage_orbitQuotientProjection_ball G (Torus basis) A.isometry_smul]
  suffices hSum : U.variation (⋃ g : G, ball (g • y) r) ≤ m * (Nat.card G : ℝ≥0∞) by
    refine (ENNReal.div_le_div_right hSum _).trans_eq ?_
    exact ENNReal.mul_div_cancel_right (Nat.cast_ne_zero.mpr Nat.card_pos.ne') (ENNReal.natCast_ne_top _)
  calc
    _ ≤ ∑ g : G, U.variation (ball (g • y) r) := measure_iUnion_fintype_le _ _
    _ ≤ ∑ _ : G, m := Finset.sum_le_sum fun g _ => h (g • y)
    _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Nat.card_eq_fintype_card, mul_comm]

/-- The mass in an upstairs ball is bounded by the group order times the
quotient mass in the ball with the same projected center and radius. -/
theorem variation_ball_le_card_mul_quotientBoundaryMeasure_ball
    (U : VectorMeasure (Torus basis) Plane) (x : Torus basis) (r : ℝ) :
    letI := A.torusMulAction
    letI := A.orbitMetric
    U.variation (ball x r) ≤ (Nat.card G : ℝ≥0∞) *
      A.quotientBoundaryMeasure U (ball (torusOrbitProjection G basis x) r) := by
  let := A.torusMulAction
  let := A.orbitMetric
  rw [A.quotientBoundaryMeasure_apply U _ measurableSet_ball, ENNReal.mul_div_cancel
    (Nat.cast_ne_zero.mpr Nat.card_pos.ne') (ENNReal.natCast_ne_top _)]
  change U.variation (ball x r) ≤ U.variation ((orbitQuotientProjection G (Torus basis)) ⁻¹'
    ball (orbitQuotientProjection G (Torus basis) x) r)
  rw [preimage_orbitQuotientProjection_ball G (Torus basis) A.isometry_smul]
  exact measure_mono (by simpa only [one_smul] using
    (subset_iUnion (fun g : G => ball (g • x) r) 1))

end MinMax.FlatTorus.AffineTorusAction
