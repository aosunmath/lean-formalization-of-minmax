import MinMax.FlatTorus.QuotientCubicalSweepouts
import MinMax.VolumeSpectrum.CoverPowerParameterHomeomorph
import MinMax.VolumeSpectrum.CubicalSimplexRealization

/-! # Interpolation and detection on finite simplicial parameter spaces -/

namespace MinMax.FlatTorus.AffineTorusAction

open MeasureTheory Metric ProjectiveSignSimplices Set CubicalSimplex
open scoped ENNReal NNReal

variable {G : Type*} [Group G] [Finite G] {basis : LatticeBasis} (A : AffineTorusAction G basis)

private noncomputable def simplexFullSkeletonHomeomorph
    {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    (K : Set (Finset ι)) (hK : IsDownwardClosed K) :
    (simplexCubicalComplex K hK).skeleton (Fintype.card ι) ≃ₜ simplexRealization K := by
  let C := simplexCubicalComplex K hK
  have h : C.skeleton (Fintype.card ι) = C.geometricCarrier := by
    ext x
    rw [UnitGridComplex.mem_skeleton_iff, UnitGridComplex.mem_geometricCarrier_iff]
    exact ⟨fun ⟨f, hf, _, hx⟩ => ⟨f, hf, hx⟩,
      fun ⟨f, hf, hx⟩ => ⟨f, hf, Finset.card_le_univ _, hx⟩⟩
  exact (Homeomorph.setCongr h).trans (cubicalSimplexHomeomorph K hK)

/-- Flat-continuous families on finite simplicial parameter spaces admit
mass-continuous approximations with arbitrarily small flat and perimeter errors. -/
theorem exists_quotientMass_simplicial_approximation
    {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    (K : Set (Finset ι)) (hK : IsDownwardClosed K)
    (hEffective : ∀ g : G, A.linear g = 1 → A.translation g = 0 → g = 1)
    (a : simplexRealization K → A.QuotientFinitePerimeterFilling)
    (V : simplexRealization K → VectorMeasure (Torus basis) Plane) [∀ x, IsFiniteMeasure (V x).variation]
    (B : ℝ≥0) {τ : ℝ} (hτ : 0 < τ) :
    letI := A.torusMulAction
    letI := A.orbitMetric
    letI := quotientIndicatorMassMetric (G := G) (basis := basis)
    letI := quotientLiftedIndicatorFlatMetric (G := G) (basis := basis)
    let π := torusOrbitProjection G basis
    let m : ℝ := Nat.card G
    Continuous (fun x => (A.quotientMassClass (a x)).val) →
    (∀ x (ω : SmoothTorusOneForm basis),
      areaDensityBoundary ω.val ω.property (liftTorusOrbitFilling (a x).val).val =
        vectorMeasureOneFormEval (V x) ω.val) →
    (∀ x, (V x).variation univ ≤ (B : ℝ≥0∞)) →
    (∀ b : ℝ, 0 < b → ∃ r > 0, ∀ x q,
      (V x).variation (π ⁻¹' ball (π q) r) ≤ ENNReal.ofReal b) →
    ∃ F : C(simplexRealization K, FinitePerimeterQuotientIndicatorClass G basis), ∀ x,
      dist (F x).val (A.quotientMassClass (a x)).val ≤ τ ∧ quotientMassPerimeter (F x) ≤ (B : ℝ) / m + τ := by
  let _ := A.torusMulAction
  let _ := A.orbitMetric
  let _ := quotientIndicatorMassMetric (G := G) (basis := basis)
  let _ := quotientLiftedIndicatorFlatMetric (G := G) (basis := basis)
  intro π m ha hV hB hConc
  let e := simplexFullSkeletonHomeomorph K hK
  obtain ⟨F, hF⟩ := A.exists_quotientMass_cubical_approximation (simplexCubicalComplex K hK)
    hEffective (fun x => a (e x)) (fun x => V (e x)) B hτ (ha.comp e.continuous)
    (fun x => hV (e x)) (fun x => hB (e x)) (fun b hb => by
      obtain ⟨r, hr, h⟩ := hConc b hb
      exact ⟨r, hr, fun x => h (e x)⟩)
  refine ⟨F.comp ⟨e.symm, e.symm.continuous⟩, fun x => ?_⟩
  simpa only [ContinuousMap.comp_apply, ContinuousMap.coe_mk, e.apply_symm_apply] using hF (e.symm x)

/-- The quotient polygon lower bound holds for arbitrary detecting finite
simplicial sweepouts with flat continuity and uniform absence of concentration. -/
theorem quotientPolygonWidth_le_of_flatContinuous_simplicial_detection
    {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    (K : Set (Finset ι)) (hK : IsDownwardClosed K)
    (hEffective : ∀ g : G, A.linear g = 1 → A.translation g = 0 → g = 1) :
    letI := A.torusMulAction
    letI := A.orbitMetric
    letI := A.frequencyMulAction
    let X := simplexRealization K
    ∀ (f : X → A.QuotientFinitePerimeterFilling)
      (hf : Continuous fun x => (A.quotientMassClass (f x)).val)
      (U : X → VectorMeasure (Torus basis) Plane) [∀ x, IsFiniteMeasure (U x).variation],
      (∀ x (ω : SmoothTorusOneForm basis),
        areaDensityBoundary ω.val ω.property (liftTorusOrbitFilling (f x).val).val = vectorMeasureOneFormEval (U x) ω.val) →
      (∀ ε : ℝ, 0 < ε → ∃ r > 0, ∀ x q, A.quotientBoundaryMeasure (U x) (ball q r) ≤ ENNReal.ofReal ε) →
      ∀ (M : ℝ), (∀ x, (U x).variation.real univ / (Nat.card G : ℝ) ≤ M) →
      ∀ (hμ : torusOrbitArea G basis univ ≠ 0) (n : ℕ),
        DetectsCoverPower (IndicatorFilling.isAddQuotientCoveringMap_project (torusOrbitArea G basis) hμ) n
          ⟨fun x => (A.quotientMassClass (f x)).val, hf⟩ →
        quotientPolygonWidth A.frequencyPhase (n + 1) ≤ ENNReal.ofReal M := by
  let _ := A.torusMulAction
  let _ := A.orbitMetric
  let _ := A.frequencyMulAction
  let _ := quotientLiftedIndicatorFlatMetric (G := G) (basis := basis)
  intro X f hf U _ hU hConc M hM hμ n hDetect
  let e := simplexFullSkeletonHomeomorph K hK
  exact A.quotientPolygonWidth_le_of_flatContinuous_cubical_detection (simplexCubicalComplex K hK)
    hEffective (fun x => f (e x)) (hf.comp e.continuous) (fun x => U (e x))
    (fun x => hU (e x)) (fun ε hε => by obtain ⟨r, hr, h⟩ := hConc ε hε; exact ⟨r, hr, fun x => h (e x)⟩)
    M (fun x => hM (e x)) hμ n (hDetect.comp_homeomorph e)

end MinMax.FlatTorus.AffineTorusAction
