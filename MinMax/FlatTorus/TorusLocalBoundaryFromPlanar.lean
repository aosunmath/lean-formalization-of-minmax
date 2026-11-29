import MinMax.FlatTorus.FourierGraphBoundary
import MinMax.FlatTorus.PlanarBoundaryMeasure
import MinMax.FlatTorus.TorusLocalPerimeter

/-!
# Gluing compact planar boundary charts on the torus

A compactly supported planar density with finite boundary can be
periodized to the torus. Agreement with such densities in an open
cover gives a finite global boundary.
-/

namespace MinMax.FlatTorus

open Filter MeasureTheory Metric Set

variable {basis : LatticeBasis}

/-- A torus density has a finite boundary if it is locally the
periodization of compactly supported planar densities with finite boundaries. -/
theorem exists_torusAreaDensityBoundary_of_local_planar_boundaries
    (u : Lp ℝ 1 (latticeArea basis))
    (hLocal : ∀ q : Torus basis, ∃ V : Set (Torus basis), IsOpen V ∧ q ∈ V ∧
      ∃ (v : Lp ℝ 1 (volume : Measure Plane)) (W : VectorMeasure Plane Plane) (R : ℝ),
        IsFiniteMeasure W.variation ∧ HasPlanarDensityBoundary v W ∧
        (∀ᵐ x ∂(volume : Measure Plane), x ∉ closedBall (0 : Plane) R → v x = 0) ∧
        (∀ᵐ x ∂latticeArea basis, x ∈ V → u x = projectPlanarDensityL1 basis v x)) :
    ∃ U : VectorMeasure (Torus basis) Plane, IsFiniteMeasure U.variation ∧
      ∀ ω : SmoothTorusOneForm basis, areaDensityBoundary ω.val ω.property u =
        vectorMeasureOneFormEval U ω.val := by
  apply exists_torusAreaDensityBoundary_of_local_test_bounds u
  intro q
  obtain ⟨V, hV, hq, v, W, R, hFinite, hBoundary, hCompact, hAgree⟩ := hLocal q
  let := hFinite
  let π (x : Plane) := (x : Torus basis)
  let U := W.map π
  let : IsFiniteMeasure U.variation := inferInstanceAs (IsFiniteMeasure (W.map π).variation)
  refine ⟨V, hV, hq, U.variation.real univ, measureReal_nonneg, ?_⟩
  intro ω hSupport hUnit
  have hp : (∫ x, projectPlanarDensityL1 basis v x * exteriorDerivativeCoefficient ω.val x ∂latticeArea basis) =
      vectorMeasureOneFormEval U ω.val := hBoundary.project_eval hCompact ω.val ω.property
  have hEq : areaDensityBoundary ω.val ω.property u = vectorMeasureOneFormEval U ω.val := by
    rw [areaDensityBoundary_apply, ← hp]
    apply integral_congr_ae
    filter_upwards [hAgree] with x hx
    by_cases h : x ∈ V
    · rw [hx h]
    · have hOff : x ∉ tsupport (fun y => ω.val y) := fun hx => h (hSupport hx)
      rw [exteriorDerivativeCoefficient_eq_zero_off_tsupport ω.val hOff, mul_zero, mul_zero]
  rw [hEq]
  simpa only [one_mul] using abs_vectorMeasureOneFormEval_le U ω.val.continuous.measurable hUnit

end MinMax.FlatTorus
