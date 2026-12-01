import MinMax.FlatTorus.AffineOrbitMassPath
import MinMax.FlatTorus.FourierDensitySweepout
import MinMax.FlatTorus.QuotientBoundaryMeasure
import MinMax.FlatTorus.QuotientFinitePerimeterPaths
import MinMax.FlatTorus.QuotientPerimeterBounds

/-! # Fourier sweepouts with finite lifted perimeter on affine quotients -/

namespace MinMax.FlatTorus.AffineTorusAction

open Function MeasureTheory Metric ProjectiveSignSimplices Set
open scoped ENNReal

variable {G : Type*} [Group G] [Fintype G] {basis : LatticeBasis} (A : AffineTorusAction G basis)
variable (P : @InvariantPolygon G basis _ A.frequencyMulAction)

private theorem lift_negativeIndicatorFilling_toContinuousQuotientReal
    (f : @InvariantPolygon.realInvariantFourierSpace G basis _ A.frequencyMulAction P A.torusMulAction) :
    letI := A.torusMulAction
    letI := A.frequencyMulAction
    liftTorusOrbitFilling (negativeIndicatorFilling (torusOrbitArea G basis) (P.toContinuousQuotientReal f)) =
      negativeIndicatorFilling (latticeArea basis) (P.invariantToContinuousFourier f).val := by
  let _ := A.torusMulAction
  let _ := A.frequencyMulAction
  let μ := latticeArea basis
  let ν := torusOrbitArea G basis
  let π := torusOrbitProjection G basis
  let a := P.toContinuousQuotientReal f
  let b := (P.invariantToContinuousFourier f).val
  let F := negativeIndicatorFilling ν a
  have hPres : MeasurePreserving π μ ((Nat.card G : ℝ≥0∞) • ν) :=
    ⟨(continuous_torusOrbitProjection G basis).measurable, map_latticeArea_torusOrbitProjection⟩
  have ha := indicatorConstLp_coeFn (p := (1 : ℝ≥0∞)) (μ := ν)
    (hs := measurableSet_negativeSet a) (hμs := measure_ne_top _ _) (c := (1 : ℝ))
  have hb := indicatorConstLp_coeFn (p := (1 : ℝ≥0∞)) (μ := μ)
    (hs := measurableSet_negativeSet b) (hμs := measure_ne_top _ _) (c := (1 : ℝ))
  apply Subtype.ext
  apply Lp.ext
  filter_upwards [liftTorusOrbitFilling_ae F,
    hPres.quasiMeasurePreserving.ae (Measure.ae_smul_measure ha (Nat.card G : ℝ≥0∞)), hb]
    with x hL hA hB
  change (liftTorusOrbitFilling F).val x = (negativeFilling μ b) x
  rw [hL, Function.comp_apply, show F.val (π x) = _ from hA, show negativeFilling μ b x = _ from hB]
  have hNeg : π x ∈ negativeSet a ↔ x ∈ negativeSet b := by
    change x ∈ π ⁻¹' negativeSet a ↔ _
    rw [P.preimage_negativeSet_toContinuousQuotientReal]
  by_cases hx : x ∈ negativeSet b
  · simp [hx, hNeg.mpr hx]
  · have hx' : π x ∉ negativeSet a := fun h => hx (hNeg.mp h)
    simp [hx, hx']

set_option maxHeartbeats 1800000 in
/-- Compatible invariant frequencies give a detecting quotient Fourier
family. Its lifted distributional boundary is the Fourier vector measure,
and its normalized quotient variation has the sharp perimeter bound and
uniform absence of concentration. -/
theorem exists_affineQuotientFourierDensitySweepout {n : ℕ}
    (hP : letI := A.frequencyMulAction; n + 2 ≤ P.orbitCount A.frequencyPhase) :
    letI := A.torusMulAction
    letI := A.frequencyMulAction
    letI := A.orbitMetric
    let E := ParameterSpace (n + 1)
    let μ := torusOrbitArea G basis
    ∃ (hμ : μ univ ≠ 0)
      (b : C(EquivariantSphere.AntipodalQuotient E, IndicatorFilling.ComplementQuotient μ))
      (F : EquivariantSphere.UnitSphere E → A.QuotientFinitePerimeterFilling)
      (U : EquivariantSphere.UnitSphere E → VectorMeasure (Torus basis) Plane),
      DetectsCoverPower (IndicatorFilling.isAddQuotientCoveringMap_project μ hμ) n b ∧
      (∀ v, b (EquivariantSphere.projectivize v) = (A.quotientMassClass (F v)).val) ∧
      (∀ v, IsFiniteMeasure (U v).variation) ∧
      (∀ v (ω : SmoothTorusOneForm basis),
        areaDensityBoundary ω.val ω.property (liftTorusOrbitFilling (F v).val).val =
          vectorMeasureOneFormEval (U v) ω.val) ∧
      (∀ v, A.quotientBoundaryMeasure (U v) univ ≤ P.quotientCost) ∧
      ∀ ε : ℝ, 0 < ε → ∃ r > 0, ∀ v y,
        A.quotientBoundaryMeasure (U v) (ball y r) ≤ ENNReal.ofReal ε := by
  let _ := A.torusMulAction
  let _ := A.frequencyMulAction
  let _ := A.orbitMetric
  intro E μ
  have hμ : μ univ ≠ 0 := by
    change torusOrbitArea G basis univ ≠ 0
    rw [torusOrbitArea_univ, ENNReal.ofReal_ne_zero_iff]
    exact div_pos (abs_pos.mpr (signedLatticeArea_ne_zero basis))
      (Nat.cast_pos.mpr (Nat.card_pos (α := G)))
  obtain ⟨L, _, b, e, hproj, he⟩ := A.exists_affineQuotientFourierFilling_projective_pullback P
    (p := n + 1) hP
  let Q (v : EquivariantSphere.UnitSphere E) := P.invariantToContinuousFourier (L v.val)
  let U (v : EquivariantSphere.UnitSphere E) := P.polygon.fourierBoundaryVectorMeasure (Q v)
  have hLift (v : EquivariantSphere.UnitSphere E) :
      liftTorusOrbitFilling (e v).val.2 = negativeIndicatorFilling (latticeArea basis) (Q v).val := by
    have hEq : (e v).val.2 = negativeIndicatorFilling μ (P.toContinuousQuotientReal (L v.val)) :=
      Subtype.ext (he v)
    rw [hEq]
    exact A.lift_negativeIndicatorFilling_toContinuousQuotientReal P (L v.val)
  have hVar (v : EquivariantSphere.UnitSphere E) :
      (U v).variation = P.polygon.fourierPerimeterMeasure (Q v) :=
    P.polygon.variation_fourierBoundaryVectorMeasure _
  have hU (v : EquivariantSphere.UnitSphere E) (ω : SmoothTorusOneForm basis) :
      areaDensityBoundary ω.val ω.property (liftTorusOrbitFilling (e v).val.2).val =
        vectorMeasureOneFormEval (U v) ω.val := by
    rw [hLift]
    exact P.polygon.areaDensityBoundary_negativeFilling (Q v) ω
  have hFinite (v : EquivariantSphere.UnitSphere E) : IsFiniteMeasure (U v).variation :=
    ⟨lt_of_le_of_lt (by rw [hVar]; exact P.polygon.fourierPerimeterMeasure_univ_le_halfPerimeter _)
      P.polygon.halfPerimeter_ne_top.lt_top⟩
  let F (v : EquivariantSphere.UnitSphere E) : A.QuotientFinitePerimeterFilling := by
    let _ := hFinite v
    refine ⟨(e v).val.2, ?_⟩
    rw [torusAreaDensityPerimeter_eq_variation_univ _ (U v) (hU v)]
    exact measure_ne_top _ _
  have hBoundary (v : EquivariantSphere.UnitSphere E) :
      A.quotientBoundaryMeasure (U v) = A.quotientFourierPerimeterMeasure P (L v.val) := by
    rw [quotientBoundaryMeasure, quotientFourierPerimeterMeasure, hVar]
  refine ⟨hμ, b, F, U,
    edgePower_detected_of_projective_pullback (IndicatorFilling.isAddQuotientCoveringMap_project μ hμ) n
      b e hproj, ?_, hFinite, hU, fun v => ?_, fun ε hε => ?_⟩
  · intro v
    rw [← hproj v]
    exact (e v).property
  · rw [hBoundary]
    exact A.quotientFourierPerimeterMeasure_univ_le P _
  · obtain ⟨r, hr, h⟩ := A.quotientFourierPerimeterMeasure_noConcentration P hε
    exact ⟨r, hr, fun v y => by rw [hBoundary]; exact (h (L v.val) y).le⟩

end MinMax.FlatTorus.AffineTorusAction
