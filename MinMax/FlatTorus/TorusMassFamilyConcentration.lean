import MinMax.FlatTorus.IndicatorMassConcentration
import MinMax.FlatTorus.IndicatorMassMetric

/-!
# Uniform no concentration in the torus mass topology

The variation of a symmetric-difference boundary is the mass distance
between its classes. Compact mass-continuous families therefore have
uniformly small perimeter in small balls.
-/

namespace MinMax.FlatTorus

open Filter MeasureTheory Metric Set Topology
open scoped ENNReal

variable {basis : LatticeBasis}

/-- Every compact mass-continuous torus family has uniform no concentration,
for any choice of oriented finite-perimeter representatives. -/
theorem exists_radius_variation_ball_lt_of_torusMassFamily
    {X : Type*} [TopologicalSpace X] [CompactSpace X]
    (f : X → FinitePerimeterFilling basis)
    (U : X → VectorMeasure (Torus basis) Plane) [∀ x, IsFiniteMeasure (U x).variation]
    (hU : ∀ x (ω : SmoothTorusOneForm basis), areaDensityBoundary ω.val ω.property (f x).val.val =
      vectorMeasureOneFormEval (U x) ω.val) :
    letI := torusIndicatorMassMetric (basis := basis)
    Continuous (fun x => finitePerimeterIndicatorClass (f x)) →
      ∀ ε : ℝ, 0 < ε → ∃ r > 0, ∀ x q, (U x).variation (ball q r) < ENNReal.ofReal ε := by
  classical
  let _ := torusIndicatorMassMetric (basis := basis)
  intro hCont ε hε
  have hDiff (x y : X) : ∃ D : VectorMeasure (Torus basis) Plane, IsFiniteMeasure D.variation ∧
      ∀ ω : SmoothTorusOneForm basis, areaDensityBoundary ω.val ω.property
        (densityParity ((f x).val.val - (f y).val.val)) = vectorMeasureOneFormEval D ω.val :=
    (torusAreaDensityPerimeter_ne_top_iff _).mp
      (torusFillingMassCost_ne_top (f x).val (f y).val (f x).property (f y).property)
  choose D hDfinite hD using hDiff
  let _ (x y : X) : IsFiniteMeasure (D x y).variation := hDfinite x y
  have hMass (x y : X) : (D y x).variation univ =
      ENNReal.ofReal (dist (finitePerimeterIndicatorClass (f y)) (finitePerimeterIndicatorClass (f x))) := by
    change (D y x).variation univ = ENNReal.ofReal
      (torusIndicatorMassDist (finitePerimeterIndicatorClass (f y)) (finitePerimeterIndicatorClass (f x)))
    rw [torusIndicatorMassDist_project]
    change (D y x).variation univ = ENNReal.ofReal
      (torusAreaDensityPerimeter (densityParity ((f y).val.val - (f x).val.val))).toReal
    rw [torusAreaDensityPerimeter_eq_variation_univ _ (D y x) (hD y x),
      ENNReal.ofReal_toReal (measure_ne_top _ _)]
  have hLimit (x : X) : Tendsto (fun y => (D y x).variation univ) (𝓝 x) (𝓝 0) := by
    have hd : Tendsto (fun y => dist (finitePerimeterIndicatorClass (f y))
        (finitePerimeterIndicatorClass (f x))) (𝓝 x) (𝓝 0) :=
      tendsto_iff_dist_tendsto_zero.mp hCont.continuousAt
    simpa only [Function.comp_def, hMass, ENNReal.ofReal_zero] using
      (ENNReal.continuous_ofReal.tendsto 0).comp hd
  exact exists_radius_variation_ball_lt_of_indicator_mass_continuity (fun x => (f x).val) U D
    hU hD hLimit hε

end MinMax.FlatTorus
