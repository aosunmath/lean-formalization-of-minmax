import MinMax.FlatTorus.FlatSweepoutDetection
import MinMax.FlatTorus.MassContinuousSweepoutLowerBounds
import MinMax.VolumeSpectrum.DiscreteRefinementLimit

/-!
# Polygon lower bounds from compatible mass refinements

Nearby discrete families with coherent geometric mass bounds have a
continuous limit that preserves the detected cover power.
-/

namespace MinMax.FlatTorus

open Filter MeasureTheory ProjectiveSignSimplices Set TopologicalSpace
open scoped ENNReal Topology

variable {basis : LatticeBasis}

/-- For a detecting torus family, compatible parameter meshes satisfying
the prescribed mass bound force the polygon lower bound. -/
theorem polygonWidth_le_of_massRefinements {X : Type*}
    [PseudoMetricSpace X] [CompactSpace X] [T2Space X]
    (b : C(X, IndicatorFilling.ComplementQuotient (latticeArea basis)))
    (hμ : latticeArea basis univ ≠ 0) (n : ℕ)
    (hDetect : DetectsCoverPower (IndicatorFilling.isAddQuotientCoveringMap_project
      (latticeArea basis) hμ) n b)
    (δ : ℝ) (M : ℝ≥0∞)
    (hδ : δ < (latticeArea basis).real univ / 2 / max 1 (torusFillingPoincareConstant basis))
    (vertices : ℕ → Finset X) (radius : ℕ → ℝ)
    (value : ℕ → X → FinitePerimeterIndicatorClass basis) (C₀ : ℝ)
    (hRadius : ∀ k, 0 < radius k)
    (hRadiusLim : Tendsto radius atTop (𝓝 0))
    (hNet : ∀ k x, ∃ a ∈ vertices k, dist a x < radius k)
    (hNeighbors : ∀ k a, a ∈ vertices k → ∀ d, d ∈ vertices k →
      dist a d < 3 * radius k →
      torusIndicatorMassDist (value k a) (value k d) ≤ C₀ / 2 ^ k)
    (hRefine : ∀ k a, a ∈ vertices k → ∀ d, d ∈ vertices (k + 1) →
      dist a d < radius k + radius (k + 1) →
      torusIndicatorMassDist (value k a) (value (k + 1) d) ≤ C₀ / 2 / 2 ^ k)
    (hVertex : ∀ k a, a ∈ vertices k →
      torusIndicatorFlatDist (b a) (value k a).val ≤ δ ∧
      torusIndicatorClassPerimeter (value k a).val ≤ M) :
    polygonWidth basis (n + 1) ≤ M := by
  let _ := torusIndicatorMassMetric (basis := basis)
  let _ := completeSpace_torusIndicatorMassMetric (basis := basis)
  let _ := torusIndicatorFlatMetric (basis := basis)
  let p := torusMassClassToFlat (basis := basis)
  have hPerim : LowerSemicontinuous (fun a : FinitePerimeterIndicatorClass basis =>
      torusIndicatorClassPerimeter (p a)) :=
    lowerSemicontinuous_torusIndicatorClassPerimeter.comp p.continuous
  obtain ⟨f, _, hLimit⟩ := exists_continuous_refinement_limit_with_mass_bound b p _
    hPerim δ M vertices radius value C₀ hRadius hRadiusLim hNet hNeighbors hRefine hVertex
  have hDetect' := (detectsCoverPower_iff_of_small_torusFlatDist b (p.comp f) hμ n
    (fun x => (hLimit x).1.trans_lt hδ)).mp hDetect
  obtain ⟨x, hx⟩ := exists_polygonWidth_le_of_massContinuous_detection n hμ f hDetect'
  exact hx.trans (hLimit x).2

namespace AffineTorusAction

variable {G : Type*} [Group G] [Finite G]

/-- For a detecting quotient family, compatible parameter meshes with
lifted perimeter at most `M` force the normalized polygon lower bound. -/
theorem quotientPolygonWidth_le_of_massRefinements (A : AffineTorusAction G basis)
    {X : Type*} [PseudoMetricSpace X] [CompactSpace X] [T2Space X] :
    letI := A.torusMulAction
    letI := A.frequencyMulAction
    ∀ (b : C(X, IndicatorFilling.ComplementQuotient (torusOrbitArea G basis)))
      (hμ : torusOrbitArea G basis univ ≠ 0) (n : ℕ),
      DetectsCoverPower (IndicatorFilling.isAddQuotientCoveringMap_project (torusOrbitArea G basis) hμ) n b →
      ∀ (δ : ℝ) (M : ℝ≥0∞),
        δ < (torusOrbitArea G basis).real univ / 2 / max 1 (torusFillingPoincareConstant basis) →
        ∀ (vertices : ℕ → Finset X) (radius : ℕ → ℝ)
          (value : ℕ → X → FinitePerimeterQuotientIndicatorClass G basis) (C₀ : ℝ),
          (∀ k, 0 < radius k) → Tendsto radius atTop (𝓝 0) →
          (∀ k x, ∃ a ∈ vertices k, dist a x < radius k) →
          (∀ k a, a ∈ vertices k → ∀ d, d ∈ vertices k →
            dist a d < 3 * radius k →
            quotientIndicatorMassDist (value k a) (value k d) ≤ C₀ / 2 ^ k) →
          (∀ k a, a ∈ vertices k → ∀ d, d ∈ vertices (k + 1) →
            dist a d < radius k + radius (k + 1) →
            quotientIndicatorMassDist (value k a) (value (k + 1) d) ≤ C₀ / 2 / 2 ^ k) →
          (∀ k a, a ∈ vertices k →
            quotientLiftedIndicatorFlatDist (b a) (value k a).val ≤ δ ∧
            torusIndicatorClassPerimeter (liftTorusOrbitFillingClass (value k a).val) ≤ M) →
          quotientPolygonWidth A.frequencyPhase (n + 1) ≤ M / (Nat.card G : ℝ≥0∞) := by
  let _ := A.torusMulAction
  let _ := A.frequencyMulAction
  let _ := quotientIndicatorMassMetric (G := G) (basis := basis)
  let _ := completeSpace_quotientIndicatorMassMetric (G := G) (basis := basis)
  let _ := quotientLiftedIndicatorFlatMetric (G := G) (basis := basis)
  intro b hμ n hDetect δ M hδ vertices radius value C₀ hRadius hRadiusLim hNet hNeighbors hRefine hVertex
  let p := quotientMassClassToFlat (G := G) (basis := basis)
  have hPerim : LowerSemicontinuous (fun a : FinitePerimeterQuotientIndicatorClass G basis =>
      torusIndicatorClassPerimeter (liftTorusOrbitFillingClass (p a))) :=
    lowerSemicontinuous_torusIndicatorClassPerimeter.comp
      (liftTorusOrbitFillingClass.continuous.comp p.continuous)
  obtain ⟨f, _, hLimit⟩ := exists_continuous_refinement_limit_with_mass_bound b p _
    hPerim δ M vertices radius value C₀ hRadius hRadiusLim hNet hNeighbors hRefine hVertex
  have hDetect' := (detectsCoverPower_iff_of_small_quotientFlatDist b (p.comp f) hμ n
    (fun x => (hLimit x).1.trans_lt hδ)).mp hDetect
  obtain ⟨x, hx⟩ := A.exists_quotientPolygonWidth_le_of_massContinuous_detection n hμ f hDetect'
  exact hx.trans (ENNReal.div_le_div_right (hLimit x).2 _)

end AffineTorusAction

end MinMax.FlatTorus
