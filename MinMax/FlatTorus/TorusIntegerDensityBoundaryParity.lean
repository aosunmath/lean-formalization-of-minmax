import MinMax.FlatTorus.TorusFinitePerimeterPaths
import MinMax.FlatTorus.TorusIntegerBoundaryDecomposition
import MinMax.FlatTorus.TorusModTwoTrace
import MinMax.FlatTorus.TorusParityFlatComparison

/-!
# Zero winding and parity of integral density boundaries

A finite torus vector measure that is the distributional boundary of a
top-dimensional density has zero total vector.  For integer-valued densities,
the density itself is therefore a relative density, its binary reduction gives
the density-parity class, and the existing integer-boundary decomposition is a
mass-additive family of simple loops.
-/

namespace MinMax.FlatTorus

open Filter MeasureTheory Set

variable {basis : LatticeBasis}

/-- A torus vector measure represented as the boundary of a top-dimensional
density has zero total vector. -/
theorem totalVector_eq_zero_of_areaIntegerDensityBoundary
    (u : Lp ℝ 1 (latticeArea basis)) (U : VectorMeasure (Torus basis) Plane)
    [IsFiniteMeasure U.variation]
    (hU : ∀ ω : SmoothTorusOneForm basis,
      areaDensityBoundary ω.val ω.property u = vectorMeasureOneFormEval U ω.val) :
    U univ = 0 := by
  ext i
  let ω : SmoothTorusOneForm basis :=
    ⟨ContinuousMap.const (Torus basis) (PiLp.proj 2 (fun _ : Fin 2 => ℝ) i), contDiff_const⟩
  have hCurl (q : Torus basis) : exteriorDerivativeCoefficient ω.val q = 0 := by
    obtain ⟨p, rfl⟩ := QuotientAddGroup.mk_surjective q
    simp [ω, exteriorDerivativeCoefficient, testDerivative_coe]
  have h := hU ω
  rw [areaDensityBoundary_apply] at h
  simp only [hCurl, mul_zero, integral_zero] at h
  change 0 = vectorMeasureOneFormEval U
    (fun _ : Torus basis => PiLp.proj 2 (fun _ : Fin 2 => ℝ) i) at h
  rw [vectorMeasureOneFormEval_coordinate] at h
  exact h.symm

/-- An integer density whose boundary is `U` is a relative density for `U`:
the lattice reference vanishes because the total vector vanishes. -/
theorem hasTorusRelativeDensity_of_areaIntegerDensityBoundary
    (u : Lp ℝ 1 (latticeArea basis))
    (hu : ∀ᵐ q ∂latticeArea basis, ∃ k : ℤ, u q = k)
    (U : VectorMeasure (Torus basis) Plane) [IsFiniteMeasure U.variation]
    (hU : ∀ ω : SmoothTorusOneForm basis,
      areaDensityBoundary ω.val ω.property u = vectorMeasureOneFormEval U ω.val) :
    HasTorusRelativeDensity U u := by
  refine ⟨hu, fun ω hω => ?_⟩
  have hZero := totalVector_eq_zero_of_areaIntegerDensityBoundary u U hU
  rw [hU ⟨ω, hω⟩, hZero]
  simp [latticeReferenceEval]

/-- The binary parity of an integer density gives the density-parity class of
its vector-measure boundary. -/
theorem hasTorusDensityParity_of_areaIntegerDensityBoundary
    (u : Lp ℝ 1 (latticeArea basis))
    (hu : ∀ᵐ q ∂latticeArea basis, ∃ k : ℤ, u q = k)
    (U : VectorMeasure (Torus basis) Plane) [IsFiniteMeasure U.variation]
    (hU : ∀ ω : SmoothTorusOneForm basis,
      areaDensityBoundary ω.val ω.property u = vectorMeasureOneFormEval U ω.val) :
    HasTorusDensityParity U
      (IndicatorFilling.project (latticeArea basis) (densityParityFilling u hu)) := by
  exact ⟨u, hasTorusRelativeDensity_of_areaIntegerDensityBoundary u hu U hU, rfl⟩

/-- The zero total vector, relative density, parity class, and mass-additive
simple-loop representation of an integral density boundary hold simultaneously. -/
theorem exists_mass_additive_simpleLoopFamily_and_densityParity_of_areaIntegerDensityBoundary
    (u : Lp ℝ 1 (latticeArea basis))
    (hu : ∀ᵐ q ∂latticeArea basis, ∃ k : ℤ, u q = k)
    (U : VectorMeasure (Torus basis) Plane) [IsFiniteMeasure U.variation]
    (hU : ∀ ω : SmoothTorusOneForm basis,
      areaDensityBoundary ω.val ω.property u = vectorMeasureOneFormEval U ω.val) :
    ∃ D : SupportedLoopFamily (univ : Set (Torus basis)),
      U univ = 0 ∧
      HasTorusRelativeDensity U u ∧
      HasTorusDensityParity U
        (IndicatorFilling.project (latticeArea basis) (densityParityFilling u hu)) ∧
      D.Represents U ∧ D.totalLength = U.variation.real univ := by
  obtain ⟨D, hD, hLength⟩ :=
    exists_mass_additive_simpleLoopFamily_of_areaIntegerDensityBoundary u hu U hU
  exact ⟨D, totalVector_eq_zero_of_areaIntegerDensityBoundary u U hU,
    hasTorusRelativeDensity_of_areaIntegerDensityBoundary u hu U hU,
    hasTorusDensityParity_of_areaIntegerDensityBoundary u hu U hU, hD, hLength⟩

/-- Passing from an integral density to its binary parity filling does not
increase its `L¹` norm. -/
theorem norm_densityParityFilling_le
    (u : Lp ℝ 1 (latticeArea basis))
    (hu : ∀ᵐ q ∂latticeArea basis, ∃ k : ℤ, u q = k) :
    ‖(densityParityFilling u hu).val‖ ≤ ‖u‖ :=
  norm_densityParity_le u

/-- In the torus flat metric, the parity class of an integral density is at
distance at most the density norm from the zero filling class. -/
theorem dist_densityParityFilling_project_zero_le_norm
    (u : Lp ℝ 1 (latticeArea basis))
    (hu : ∀ᵐ q ∂latticeArea basis, ∃ k : ℤ, u q = k) :
    letI := torusIndicatorFlatMetric (basis := basis)
    dist (IndicatorFilling.project (latticeArea basis) (densityParityFilling u hu))
      (IndicatorFilling.project (latticeArea basis) (emptyFinitePerimeterFilling basis).val) ≤ ‖u‖ := by
  let _ := torusIndicatorFlatMetric (basis := basis)
  let f := densityParityFilling u hu
  let z := (emptyFinitePerimeterFilling basis).val
  change torusIndicatorFlatDist (IndicatorFilling.project (latticeArea basis) f)
      (IndicatorFilling.project (latticeArea basis) z) ≤ ‖u‖
  rw [torusIndicatorFlatDist_project]
  calc
    torusFillingFlatCost f z ≤ torusFillingDistance f z :=
      (torusFillingFlatCost_comparison f z).1
    _ ≤ ‖f.val‖ := by
      have hz : z.val = 0 := rfl
      rw [torusFillingDistance, hz, sub_zero]
      exact min_le_left _ _
    _ ≤ ‖u‖ := norm_densityParityFilling_le u hu

end MinMax.FlatTorus
