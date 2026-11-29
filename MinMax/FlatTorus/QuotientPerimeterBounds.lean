import MinMax.FlatTorus.FourierNoConcentration
import MinMax.FlatTorus.LocalOrbitGeometry
import MinMax.FlatTorus.QuotientFilling

/-!
# Bounds for the Fourier perimeter pushed to the orbit quotient

A quotient ball lifts to a union of at most `Nat.card G` torus balls of
the same radius. The normalized pushforward of Fourier perimeter has
the same uniform linear ball bound, and its total mass is at most the
quotient polygon cost.
-/

namespace MinMax.FlatTorus.AffineTorusAction

open MeasureTheory Metric Set
open scoped ENNReal

variable {G : Type*} [Group G] [Finite G] {basis : LatticeBasis} (A : AffineTorusAction G basis)
variable (P : @InvariantPolygon G basis _ A.frequencyMulAction)

/-- Fourier perimeter upstairs, pushed to the orbit space and divided by
the order of the acting group. -/
noncomputable def quotientFourierPerimeterMeasure
    (f : @InvariantPolygon.realInvariantFourierSpace G basis _ A.frequencyMulAction P A.torusMulAction) :
    letI := A.torusMulAction
    Measure (TorusOrbit G basis) := by
  letI := A.torusMulAction
  letI := A.frequencyMulAction
  exact (Nat.card G : ℝ≥0∞)⁻¹ •
    (P.polygon.fourierPerimeterMeasure (P.invariantToContinuousFourier f)).map (torusOrbitProjection G basis)

/-- The normalized Fourier perimeter pushforward is bounded by the
quotient polygon cost. -/
theorem quotientFourierPerimeterMeasure_univ_le
    (f : @InvariantPolygon.realInvariantFourierSpace G basis _ A.frequencyMulAction P A.torusMulAction) :
    letI := A.torusMulAction
    letI := A.frequencyMulAction
    A.quotientFourierPerimeterMeasure P f univ ≤ P.quotientCost := by
  let _ := A.torusMulAction
  let _ := A.frequencyMulAction
  rw [quotientFourierPerimeterMeasure, Measure.smul_apply, Measure.map_apply
    (continuous_torusOrbitProjection G basis).measurable MeasurableSet.univ,
    preimage_univ, InvariantPolygon.quotientCost, div_eq_mul_inv, mul_comm P.polygon.halfPerimeter,
    smul_eq_mul]
  gcongr
  exact P.polygon.fourierPerimeterMeasure_univ_le_halfPerimeter (P.invariantToContinuousFourier f)

/-- A uniform linear bound for the normalized Fourier perimeter pushforward
on every ball for the flat orbit metric. -/
theorem exists_quotientFourierPerimeterMeasure_ball_le :
    letI := A.torusMulAction
    letI := A.frequencyMulAction
    letI := A.orbitMetric
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (f : P.realInvariantFourierSpace) (x : TorusOrbit G basis) {r : ℝ},
      0 ≤ r → A.quotientFourierPerimeterMeasure P f (ball x r) ≤ ENNReal.ofReal (C * r) := by
  let _ := A.torusMulAction
  let _ := A.frequencyMulAction
  let _ := A.orbitMetric
  obtain ⟨C, hC, h⟩ := P.polygon.exists_fourierPerimeterMeasure_closedBall_le
  let _ := Fintype.ofFinite G
  refine ⟨C, hC, fun f x r hr => ?_⟩
  obtain ⟨y, rfl⟩ := @Quotient.mk'_surjective _ (MulAction.orbitRel G (Torus basis)) x
  let μ := P.polygon.fourierPerimeterMeasure (P.invariantToContinuousFourier f)
  rw [quotientFourierPerimeterMeasure, Measure.smul_apply, Measure.map_apply
    (continuous_torusOrbitProjection G basis).measurable isOpen_ball.measurableSet]
  change (Nat.card G : ℝ≥0∞)⁻¹ * μ ((orbitQuotientProjection G (Torus basis)) ⁻¹'
    ball (orbitQuotientProjection G (Torus basis) y) r) ≤ _
  rw [preimage_orbitQuotientProjection_ball G (Torus basis) A.isometry_smul]
  have hsum : μ (⋃ g : G, ball (g • y) r) ≤ (Nat.card G : ℝ≥0∞) * ENNReal.ofReal (C * r) := by
    refine (measure_iUnion_fintype_le μ _).trans ?_
    calc
      (∑ g : G, μ (ball (g • y) r)) ≤ ∑ _ : G, ENNReal.ofReal (C * r) :=
        Finset.sum_le_sum fun g _ => (measure_mono ball_subset_closedBall).trans (h _ (g • y) hr)
      _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Nat.card_eq_fintype_card]
  have hcard : (Nat.card G : ℝ≥0∞) ≠ 0 := by exact_mod_cast Nat.ne_of_gt (Nat.card_pos (α := G))
  calc
    _ ≤ (Nat.card G : ℝ≥0∞)⁻¹ * ((Nat.card G : ℝ≥0∞) * ENNReal.ofReal (C * r)) := by gcongr
    _ = _ := ENNReal.inv_mul_cancel_left hcard (ENNReal.natCast_ne_top _)

/-- The normalized Fourier perimeter pushforwards have no concentration
in the flat quotient metric. -/
theorem quotientFourierPerimeterMeasure_noConcentration {ε : ℝ} (hε : 0 < ε) :
    letI := A.torusMulAction
    letI := A.frequencyMulAction
    letI := A.orbitMetric
    ∃ r : ℝ, 0 < r ∧ ∀ (f : P.realInvariantFourierSpace) (x : TorusOrbit G basis),
      A.quotientFourierPerimeterMeasure P f (ball x r) < ENNReal.ofReal ε := by
  let _ := A.torusMulAction
  let _ := A.frequencyMulAction
  let _ := A.orbitMetric
  obtain ⟨C, hC, h⟩ := A.exists_quotientFourierPerimeterMeasure_ball_le P
  have hC' : 0 < C + 1 := by linarith
  let r := ε / (C + 1)
  have hr : 0 < r := div_pos hε hC'
  refine ⟨r, hr, fun f x => (h f x hr.le).trans_lt ?_⟩
  apply (ENNReal.ofReal_lt_ofReal_iff hε).mpr
  have he : r * (C + 1) = ε := div_mul_cancel₀ ε hC'.ne'
  nlinarith

end MinMax.FlatTorus.AffineTorusAction
