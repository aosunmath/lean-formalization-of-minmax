import MinMax.FlatTorus.TorusControlledMassInterpolation
import MinMax.VolumeSpectrum.UniformPathApproximation
import Mathlib.Topology.UniformSpace.HeineCantor

/-!
# Mass-continuous approximation on an interval

A uniformly fine parameter mesh and the pairwise torus interpolation
theorem give a mass-continuous replacement with fixed endpoints.
-/

namespace MinMax.FlatTorus

open MeasureTheory Metric Set
open scoped ENNReal unitInterval

variable {basis : LatticeBasis}

/-- A flat-continuous interval family with uniform no concentration admits
a uniformly flat-close mass-continuous approximation with fixed endpoints
and arbitrarily small increase in its maximal perimeter. -/
theorem exists_massContinuous_interval_approximation
    (b : C(I, IndicatorFilling.ComplementQuotient (latticeArea basis)))
    (f : I → FinitePerimeterFilling basis)
    (hf : ∀ t, (finitePerimeterIndicatorClass (f t)).val = b t)
    (U : I → VectorMeasure (Torus basis) Plane) [∀ t, IsFiniteMeasure (U t).variation]
    (hU : ∀ t (ω : SmoothTorusOneForm basis), areaDensityBoundary ω.val ω.property (f t).val.val =
      vectorMeasureOneFormEval (U t) ω.val)
    (hSmall : ∀ ε : ℝ, 0 < ε → ∃ r > 0, ∀ t x, (U t).variation (ball x r) ≤ ENNReal.ofReal ε)
    (M : ℝ) (hM : ∀ t, (U t).variation.real univ ≤ M) {τ : ℝ} (hτ : 0 < τ) :
    letI := torusIndicatorMassMetric (basis := basis)
    ∃ a : C(I, FinitePerimeterIndicatorClass basis),
      a 0 = finitePerimeterIndicatorClass (f 0) ∧ a 1 = finitePerimeterIndicatorClass (f 1) ∧
      ∀ t, torusIndicatorFlatDist (a t).val (b t) ≤ τ ∧ torusFinitePerimeterClassPerimeter (a t) ≤ M + τ := by
  classical
  let _ := torusIndicatorMassMetric (basis := basis)
  let _ := torusIndicatorFlatMetric (basis := basis)
  have hHalf := half_pos hτ
  obtain ⟨rMax, ε, hR, hε, hRefine⟩ := exists_indicatorMassPath_of_small_flatDist_at_scale (basis := basis) hHalf
  obtain ⟨r₀, hr₀, hBall⟩ := hSmall (ε / 4) (by positivity)
  let r := min r₀ rMax
  have hr : 0 < r := lt_min hr₀ hR
  have hB (t : I) (x : Torus basis) : (U t).variation (ball x r) ≤ ENNReal.ofReal (ε / 4) :=
    (measure_mono (ball_subset_ball (min_le_left _ _))).trans (hBall t x)
  obtain ⟨η, hη, hPath⟩ := hRefine r hr (min_le_right _ _)
  have hUniform := CompactSpace.uniformContinuous_of_continuous b.continuous
  obtain ⟨δ, hδ, hCont⟩ := Metric.uniformContinuous_iff.mp hUniform η hη
  exact exists_continuous_interval_approximation_of_local_paths (finitePerimeterIndicatorClass ∘ f)
    FinitePerimeterIndicatorClass.val b (fun a => torusFinitePerimeterClassPerimeter a ≤ M + τ)
    hδ hτ (fun s t hst => by
      have hNear : torusIndicatorFlatDist (finitePerimeterIndicatorClass (f s)).val
          (finitePerimeterIndicatorClass (f t)).val < η := by
        rw [hf, hf]
        exact hCont hst
      obtain ⟨γ, hγ⟩ := hPath (f s) (f t) (U s) (U t) (hU s) (hU t) (hB s) (hB t) hNear
      refine ⟨γ, fun u => ⟨?_, ?_⟩⟩
      · rw [← hf s]
        exact (hγ u).2
      · exact (hγ u).1.trans (add_le_add (max_le (hM s) (hM t)) (half_le_self hτ.le)))

end MinMax.FlatTorus
