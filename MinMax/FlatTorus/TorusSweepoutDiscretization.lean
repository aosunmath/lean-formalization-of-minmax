import MinMax.FlatTorus.TorusFlatDiscreteInterpolation

/-!
# Uniform discrete interpolation for compact parameter spaces

Flat continuity on the compact parameter space and uniform absence of
concentration give a single parameter scale for the discrete
interpolation of all nearby pairs.
-/

namespace MinMax.FlatTorus

open MeasureTheory Metric Set
open scoped ENNReal

variable {basis : LatticeBasis}

/-- A compact flat-continuous parameter family with no concentration has
a uniform parameter scale on which all pairs can be joined by the
discrete interpolation, with a common perimeter bound. -/
theorem exists_uniform_parameter_spliceChains
    {X : Type*} [MetricSpace X] [CompactSpace X]
    (f : X → IndicatorFilling (latticeArea basis))
    (hClass : Continuous fun x => IndicatorFilling.project (latticeArea basis) (f x))
    (U : X → VectorMeasure (Torus basis) Plane) [∀ x, IsFiniteMeasure (U x).variation]
    (hU : ∀ x (ω : SmoothTorusOneForm basis), areaDensityBoundary ω.val ω.property (f x).val =
      vectorMeasureOneFormEval (U x) ω.val)
    (hConc : ∀ ε : ℝ, 0 < ε → ∃ r : ℝ, 0 < r ∧
      ∀ x q, (U x).variation (ball q r) ≤ ENNReal.ofReal ε)
    {M ε : ℝ} (hM : ∀ x, (U x).variation.real univ ≤ M) (hε : 0 < ε) :
    ∃ ρ R : ℝ, 0 < ρ ∧ 0 < R ∧ ∀ x y : X, dist x y < ρ →
      ∃ g : IndicatorFilling (latticeArea basis),
        IndicatorFilling.project (latticeArea basis) g = IndicatorFilling.project (latticeArea basis) (f y) ∧
        Relation.ReflTransGen (fun p q : IndicatorFilling (latticeArea basis) =>
          torusAreaDensityPerimeter p.val ≤ ENNReal.ofReal (M + ε) ∧
          torusAreaDensityPerimeter q.val ≤ ENNReal.ofReal (M + ε) ∧
          torusAreaDensityPerimeter (densityParity (q.val - p.val)) ≤ ENNReal.ofReal ε ∧
          ‖p.val - (f x).val‖ < R ∧ ‖q.val - (f x).val‖ < R) (f x) g := by
  obtain ⟨r, hr, hBall⟩ := hConc (ε / 4) (by positivity)
  obtain ⟨η, R, hη, hR, hInterpolate⟩ := exists_indicatorSpliceChain_of_small_flatCost (basis := basis) hr hε
  let _ := torusIndicatorFlatMetric (basis := basis)
  have hUC := CompactSpace.uniformContinuous_of_continuous hClass
  obtain ⟨ρ, hρ, hDist⟩ := Metric.uniformContinuous_iff.mp hUC η hη
  refine ⟨ρ, R, hρ, hR, fun x y hxy => ?_⟩
  have hNear : torusFillingFlatCost (f x) (f y) < η := hDist hxy
  obtain ⟨g, hg, hChain⟩ := hInterpolate (f x) (f y) (U x) (U y) (hU x) (hU y) (hBall x) (hBall y) hNear
  refine ⟨g, hg, ?_⟩
  refine Relation.ReflTransGen.mono (fun p q ⟨hp, hq, hd, hpR, hqR⟩ => ?_) (f x) g hChain
  have hLe := ENNReal.ofReal_le_ofReal (add_le_add
    (max_le (hM x) (hM y)) (le_refl ε))
  exact ⟨hp.trans hLe, hq.trans hLe, hd, hpR, hqR⟩

end MinMax.FlatTorus
