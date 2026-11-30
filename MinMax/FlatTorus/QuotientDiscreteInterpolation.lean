import MinMax.FlatTorus.QuotientIndicatorFlatMetric
import MinMax.FlatTorus.TorusDiscreteInterpolation
import MinMax.FlatTorus.TorusInvariantCutCover

/-!
# Symmetry-preserving discrete interpolation on a flat quotient

Use the invariant cut cover to run the same perimeter-ordered cell
replacements as on the torus. Every intermediate filling is invariant.
-/

namespace MinMax.FlatTorus.AffineTorusAction

open MeasureTheory Metric Set
open scoped ENNReal

variable {G : Type*} [Group G] [Finite G] {basis : LatticeBasis} (A : AffineTorusAction G basis)

/-- The lifted fillings of a quotient admit small-jump interpolation through
invariant torus fillings at a fixed quotient no-concentration scale. The
bounds on mass are in the torus normalization. -/
theorem exists_invariantIndicatorSpliceChain_of_small_mismatch_bounded {r ε : ℝ} (hr : 0 < r) (hε : 0 < ε) :
    letI := A.torusMulAction
    letI := A.orbitMetric
    let π := torusOrbitProjection G basis
    let μ := latticeArea basis
    let Inv (f : IndicatorFilling μ) := ∀ g : G, ∀ᵐ x ∂μ, f.val (g⁻¹ • x) = f.val x
    ∃ η : ℝ, 0 < η ∧ η ≤ ε ∧
      ∀ (f g : IndicatorFilling μ) (U V : VectorMeasure (Torus basis) Plane)
        [IsFiniteMeasure U.variation] [IsFiniteMeasure V.variation],
      Inv f → Inv g →
      (∀ ω : SmoothTorusOneForm basis, areaDensityBoundary ω.val ω.property f.val =
        vectorMeasureOneFormEval U ω.val) →
      (∀ ω : SmoothTorusOneForm basis, areaDensityBoundary ω.val ω.property g.val =
        vectorMeasureOneFormEval V ω.val) →
      (∀ x, U.variation (π ⁻¹' ball (π x) r) ≤ ENNReal.ofReal (ε / 4)) →
      (∀ x, V.variation (π ⁻¹' ball (π x) r) ≤ ENNReal.ofReal (ε / 4)) →
      (∫ x, |g.val x - f.val x| ∂μ) < η →
      Relation.ReflTransGen (fun p q : IndicatorFilling μ =>
        torusAreaDensityPerimeter p.val ≤ ENNReal.ofReal
          (max (U.variation.real univ) (V.variation.real univ) + ε) ∧
        torusAreaDensityPerimeter q.val ≤ ENNReal.ofReal
          (max (U.variation.real univ) (V.variation.real univ) + ε) ∧
        torusAreaDensityPerimeter (densityParity (q.val - p.val)) ≤ ENNReal.ofReal ε ∧
        ‖p.val - f.val‖ < η ∧ ‖q.val - f.val‖ < η ∧ Inv p ∧ Inv q) f g := by
  let _ := A.torusMulAction
  let _ := A.orbitMetric
  let π := torusOrbitProjection G basis
  let μ := latticeArea basis
  let R (x : Torus basis) := π ⁻¹' ball (π x) r
  let Inv (S : Set (Torus basis)) := ∀ (g : G) (p : Torus basis), g • p ∈ S ↔ p ∈ S
  let P (f : IndicatorFilling μ) := ∀ g : G, ∀ᵐ x ∂μ, f.val (g⁻¹ • x) = f.val x
  have hDiff (S T : Set (Torus basis)) (hS : Inv S) (hT : Inv T) : Inv (S \ T) := by
    intro g x
    simp only [mem_sdiff, hS g x, hT g x]
  have hUnion {I : Type} (T : Finset I) (B : I → Set (Torus basis))
      (hB : ∀ i ∈ T, Inv (B i)) : Inv (⋃ i ∈ T, B i) := by
    intro g x
    simp only [mem_iUnion]
    exact exists_congr fun i => exists_congr fun hi => hB i hi g x
  have hCover : ∃ (s : Finset (Torus basis)) (C : Torus basis → ℝ),
      (∀ x ∈ s, 0 ≤ C x) ∧
      ∀ (w : Torus basis → ℝ) (_ : Integrable w μ) (_ : ∀ x, 0 ≤ w x)
        (B : ℝ) (_ : 0 < B) (_ : (∫ x, w x ∂μ) < B / 2),
      ∃ S : Torus basis → Set (Torus basis),
        (∀ x ∈ s, S x ⊆ R x ∧ MeasurableSet (S x) ∧ HasTorusSpliceCutoffs w (S x) (C x * B) ∧
          Inv (S x)) ∧ (⋃ x ∈ s, S x) = univ := by
    obtain ⟨s, C, hC, hChoose⟩ := A.exists_finite_invariant_torusCutCover hr
    refine ⟨s, C, hC, fun w hw hw₀ B hB hMismatch => ?_⟩
    obtain ⟨S, hS, hAll⟩ := hChoose w hw hw₀ B hB hMismatch
    exact ⟨S, fun x hx => (hS x hx).2, hAll⟩
  obtain ⟨η, hη, hηLe, h⟩ := exists_indicatorSpliceChain_of_small_mismatch_of_cutCover_localized
    R Inv hDiff (@hUnion) hCover P hε
  refine ⟨η, hη, hηLe, fun f g U V hUfin hVfin hf hg hU hV hUBall hVBall hMismatch => ?_⟩
  have hChain := h f g U V hU hV (fun S hS hInv p hp k => by
    rw [hp]
    exact ae_densitySplice_comp_eq S hS f.val g.val (fun x => k⁻¹ • x)
      (A.measurePreserving_flatArea_torusMulAction k⁻¹).quasiMeasurePreserving (hInv k⁻¹) (hf k) (hg k))
    hUBall hVBall hMismatch
  exact Relation.ReflTransGen.mono
    (fun _ _ ⟨hp, hq, hDiff, hNear, hNear', hInvP, hInvQ, _⟩ =>
      ⟨hp, hq, hDiff, hNear, hNear', hInvP, hInvQ⟩) f g hChain

/-- The invariant splice chain at a fixed no-concentration scale. -/
theorem exists_invariantIndicatorSpliceChain_of_small_mismatch {r ε : ℝ} (hr : 0 < r) (hε : 0 < ε) :
    letI := A.torusMulAction
    letI := A.orbitMetric
    let π := torusOrbitProjection G basis
    let μ := latticeArea basis
    let Inv (f : IndicatorFilling μ) := ∀ g : G, ∀ᵐ x ∂μ, f.val (g⁻¹ • x) = f.val x
    ∃ η : ℝ, 0 < η ∧
      ∀ (f g : IndicatorFilling μ) (U V : VectorMeasure (Torus basis) Plane)
        [IsFiniteMeasure U.variation] [IsFiniteMeasure V.variation],
      Inv f → Inv g →
      (∀ ω : SmoothTorusOneForm basis, areaDensityBoundary ω.val ω.property f.val =
        vectorMeasureOneFormEval U ω.val) →
      (∀ ω : SmoothTorusOneForm basis, areaDensityBoundary ω.val ω.property g.val =
        vectorMeasureOneFormEval V ω.val) →
      (∀ x, U.variation (π ⁻¹' ball (π x) r) ≤ ENNReal.ofReal (ε / 4)) →
      (∀ x, V.variation (π ⁻¹' ball (π x) r) ≤ ENNReal.ofReal (ε / 4)) →
      (∫ x, |g.val x - f.val x| ∂μ) < η →
      Relation.ReflTransGen (fun p q : IndicatorFilling μ =>
        torusAreaDensityPerimeter p.val ≤ ENNReal.ofReal
          (max (U.variation.real univ) (V.variation.real univ) + ε) ∧
        torusAreaDensityPerimeter q.val ≤ ENNReal.ofReal
          (max (U.variation.real univ) (V.variation.real univ) + ε) ∧
        torusAreaDensityPerimeter (densityParity (q.val - p.val)) ≤ ENNReal.ofReal ε ∧
        ‖p.val - f.val‖ < η ∧ ‖q.val - f.val‖ < η ∧ Inv p ∧ Inv q) f g := by
  let _ := A.torusMulAction
  let _ := A.orbitMetric
  obtain ⟨η, hη, _, h⟩ := A.exists_invariantIndicatorSpliceChain_of_small_mismatch_bounded hr hε
  exact ⟨η, hη, h⟩

end MinMax.FlatTorus.AffineTorusAction
