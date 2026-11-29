import MinMax.FlatTorus.FourierDetection
import MinMax.FlatTorus.FourierGraphMeasure
import MinMax.FlatTorus.FourierNoConcentration
import MinMax.FlatTorus.TorusParityFlatLimits

/-!
# The Fourier sweepout in the torus density model

The same projective family detects the filling-cover power, carries
boundary measures with the sharp mass bound, and has no concentration.
The density flat comparison supplies continuity for the flat cost.
-/

namespace MinMax.FlatTorus

open Filter MeasureTheory ProjectiveSignSimplices Set Topology
open scoped ENNReal

variable {basis : LatticeBasis}

/-- The vector-measure boundary represents the distributional boundary
of the negative Fourier filling. -/
theorem LatticePolygon.areaDensityBoundary_negativeFilling (P : LatticePolygon basis)
    (f : P.continuousRealFourierSpace) (ω : SmoothTorusOneForm basis) :
    areaDensityBoundary ω.val ω.property (negativeFilling (latticeArea basis) f.val) =
      vectorMeasureOneFormEval (P.fourierBoundaryVectorMeasure f) ω.val := by
  have hCoord (i : Fin 2) : P.fourierBoundaryCoordinateMeasure f i =
      vectorMeasureCoordinate (P.fourierBoundaryVectorMeasure f) i := by
    apply VectorMeasure.ext
    intro s hs
    rw [vectorMeasureCoordinate_apply]
    exact P.fourierBoundaryCoordinateMeasure_apply f i hs
  have hEval : P.fourierBoundaryCurrent f ω.val =
      vectorMeasureOneFormEval (P.fourierBoundaryVectorMeasure f) ω.val := by
    rw [P.fourierBoundaryCurrent_eq_coordinateIntegrals f ω.val, Fin.sum_univ_two, hCoord, hCoord]
    rfl
  have hAe : (⇑(negativeFilling (latticeArea basis) f.val) : Torus basis → ℝ) =ᵐ[latticeArea basis]
      negativeIndicator f.val := by
    filter_upwards [indicatorConstLp_coeFn (p := (1 : ℝ≥0∞)) (μ := latticeArea basis)
      (hs := measurableSet_negativeSet f.val) (hμs := measure_ne_top _ _) (c := (1 : ℝ))] with x hx
    rw [show negativeFilling (latticeArea basis) f.val x = _ from hx]
    by_cases hn : f.val x < 0 <;> simp [Set.indicator, negativeSet, negativeIndicator, hn]
  rw [← hEval, P.fourierBoundaryCurrent_apply_of_contDiff f ω.val ω.property, areaDensityBoundary_apply]
  exact integral_congr_ae (hAe.mono fun x hx => congrArg (fun t => t * exteriorDerivativeCoefficient ω.val x) hx)

/-- A single Fourier family satisfies detection, the sharp boundary mass
bound, no concentration, and continuity in the torus density flat model. -/
theorem LatticePolygon.exists_fourierDensitySweepout (P : LatticePolygon basis) {n : ℕ}
    (hn : n + 2 ≤ P.latticePointCount) :
    let E := ParameterSpace (n + 1)
    let μ := latticeArea basis
    ∃ (hμ : μ univ ≠ 0)
      (b : C(EquivariantSphere.AntipodalQuotient E, IndicatorFilling.ComplementQuotient μ))
      (F : C(EquivariantSphere.UnitSphere E, IndicatorFilling μ))
      (U : EquivariantSphere.UnitSphere E → VectorMeasure (Torus basis) Plane),
      DetectsCoverPower (IndicatorFilling.isAddQuotientCoveringMap_project μ hμ) n b ∧
      (∀ v, b (EquivariantSphere.projectivize v) = IndicatorFilling.project μ (F v)) ∧
      (∀ v (ω : SmoothTorusOneForm basis), areaDensityBoundary ω.val ω.property (F v).val =
        vectorMeasureOneFormEval (U v) ω.val) ∧
      (∀ v, (U v).variation univ ≤ P.halfPerimeter) ∧
      (∀ ε > 0, ∃ r : ℝ, 0 < r ∧ ∀ v x, (U v).variation (Metric.ball x r) < ENNReal.ofReal ε) ∧
      ∀ (v : ℕ → EquivariantSphere.UnitSphere E) (w : EquivariantSphere.UnitSphere E),
        Tendsto (fun k => EquivariantSphere.projectivize (v k)) atTop (𝓝 (EquivariantSphere.projectivize w)) →
        Tendsto (fun k => torusFillingFlatCost (F (v k)) (F w)) atTop (𝓝 0) := by
  intro E μ
  have hμ : μ univ ≠ 0 := by
    change latticeArea basis univ ≠ 0
    rw [latticeArea_univ, ENNReal.ofReal_ne_zero_iff]
    exact abs_pos.mpr (signedLatticeArea_ne_zero basis)
  obtain ⟨A, -, b, e, hproj, he⟩ := P.exists_fourierFilling_projective_pullback (p := n + 1) hn
  let F : C(EquivariantSphere.UnitSphere E, IndicatorFilling μ) :=
    ⟨fun v => (e v).val.2, (continuous_snd.comp continuous_subtype_val).comp e.continuous⟩
  let U (v : EquivariantSphere.UnitSphere E) := P.fourierBoundaryVectorMeasure (A v.val)
  have hProj (v : EquivariantSphere.UnitSphere E) :
      b (EquivariantSphere.projectivize v) = IndicatorFilling.project μ (F v) := by
    rw [← hproj v]
    exact (e v).property
  have hMass (v : EquivariantSphere.UnitSphere E) : (U v).variation = P.fourierPerimeterMeasure (A v.val) :=
    P.variation_fourierBoundaryVectorMeasure _
  refine ⟨hμ, b, F, U, edgePower_detected_of_projective_pullback
    (IndicatorFilling.isAddQuotientCoveringMap_project μ hμ) n b e hproj, hProj, ?_, ?_, ?_, ?_⟩
  · intro v ω
    change areaDensityBoundary ω.val ω.property (e v).val.2.val = vectorMeasureOneFormEval (U v) ω.val
    rw [he]
    exact P.areaDensityBoundary_negativeFilling (A v.val) ω
  · intro v
    rw [hMass]
    exact P.fourierPerimeterMeasure_univ_le_halfPerimeter _
  · intro ε hε
    obtain ⟨r, hr, h⟩ := P.fourierPerimeterMeasure_noConcentration hε
    exact ⟨r, hr, fun v x => (congrArg (fun m : Measure (Torus basis) => m (Metric.ball x r)) (hMass v)).symm ▸
      h (A v.val) x⟩
  · intro v w hv
    apply tendsto_indicatorClass_iff_flatCost.mp
    have h := (b.continuous.tendsto (EquivariantSphere.projectivize w)).comp hv
    change Tendsto (fun k => b (EquivariantSphere.projectivize (v k))) atTop
      (𝓝 (b (EquivariantSphere.projectivize w))) at h
    simpa only [hProj] using h

end MinMax.FlatTorus
