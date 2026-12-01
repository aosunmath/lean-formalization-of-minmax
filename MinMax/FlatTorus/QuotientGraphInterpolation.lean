import MinMax.FlatTorus.FlatSweepoutDetection
import MinMax.FlatTorus.MassContinuousSweepoutLowerBounds
import MinMax.FlatTorus.QuotientControlledMassInterpolation
import MinMax.VolumeSpectrum.UniformPathApproximation

/-!
# Flat-continuous quotient families on intervals and graphs

Realize a fine parameter mesh by quotient mass paths and preserve all
vertices. Flat proximity preserves the complement-cover detection class.
-/

namespace MinMax.FlatTorus.AffineTorusAction

open MeasureTheory Metric ProjectiveSignSimplices Set TopologicalSpace Topology
open scoped ENNReal unitInterval

variable {G : Type*} [Group G] [Finite G] {basis : LatticeBasis} (A : AffineTorusAction G basis)

/-- On an interval, flat-continuous quotient data admit endpoint-preserving
mass-continuous approximation with any prescribed excess of perimeter. -/
theorem exists_quotientMass_interval_approximation
    (hEffective : ∀ g : G, A.linear g = 1 → A.translation g = 0 → g = 1) :
    letI := A.torusMulAction
    letI := A.orbitMetric
    letI := quotientIndicatorMassMetric (G := G) (basis := basis)
    ∀ (f : I → A.QuotientFinitePerimeterFilling)
      (_ : Continuous fun t => (A.quotientMassClass (f t)).val)
      (U : I → VectorMeasure (Torus basis) Plane) [∀ t, IsFiniteMeasure (U t).variation],
      (∀ t (ω : SmoothTorusOneForm basis),
        areaDensityBoundary ω.val ω.property (liftTorusOrbitFilling (f t).val).val =
          vectorMeasureOneFormEval (U t) ω.val) →
      (∀ ε : ℝ, 0 < ε → ∃ r > 0, ∀ t q, A.quotientBoundaryMeasure (U t) (ball q r) ≤ ENNReal.ofReal ε) →
      ∀ {M τ : ℝ}, (∀ t, (U t).variation.real univ / (Nat.card G : ℝ) ≤ M) → 0 < τ →
      ∃ a : C(I, FinitePerimeterQuotientIndicatorClass G basis),
        a 0 = A.quotientMassClass (f 0) ∧ a 1 = A.quotientMassClass (f 1) ∧
        ∀ t, quotientLiftedIndicatorFlatDist (a t).val (A.quotientMassClass (f t)).val ≤ τ ∧
          quotientMassPerimeter (a t) ≤ M + τ := by
  let _ := A.torusMulAction
  let _ := A.orbitMetric
  let _ := quotientIndicatorMassMetric (G := G) (basis := basis)
  let _ := quotientLiftedIndicatorFlatMetric (G := G) (basis := basis)
  intro f hf U _ hU hSmall M τ hM hτ
  let b : C(I, IndicatorFilling.ComplementQuotient (torusOrbitArea G basis)) :=
    ⟨fun t => (A.quotientMassClass (f t)).val, hf⟩
  obtain ⟨ρ, hρ, hPath⟩ := A.exists_uniform_quotientMass_interpolation hEffective f hf U hU hSmall hM (half_pos hτ)
  exact exists_continuous_interval_approximation_of_local_paths (A.quotientMassClass ∘ f)
    FinitePerimeterQuotientIndicatorClass.val b (fun a => quotientMassPerimeter a ≤ M + τ)
    hρ hτ (fun s t hst => by
      obtain ⟨p, hp⟩ := hPath s t hst
      exact ⟨p, fun r => ⟨(hp r).2, (hp r).1.trans (add_le_add le_rfl (half_le_self hτ.le))⟩⟩)

variable {X E : Type*} [TopologicalSpace X] [TopologicalSpace E] [DiscreteTopology E]

/-- The interval approximations paste on a graph whose overlaps are
endpoint identifications. -/
theorem exists_quotientMass_graph_approximation
    (hEffective : ∀ g : G, A.linear g = 1 → A.translation g = 0 → g = 1)
    (q : E × I → X) (hq : IsQuotientMap q)
    (hOverlap : ∀ p p' : E × I, p ≠ p' → q p = q p' →
      (p.2 = 0 ∨ p.2 = 1) ∧ (p'.2 = 0 ∨ p'.2 = 1)) :
    letI := A.torusMulAction
    letI := A.orbitMetric
    letI := quotientIndicatorMassMetric (G := G) (basis := basis)
    ∀ (f : X → A.QuotientFinitePerimeterFilling)
      (_ : Continuous fun t => (A.quotientMassClass (f t)).val)
      (U : X → VectorMeasure (Torus basis) Plane) [∀ t, IsFiniteMeasure (U t).variation],
      (∀ t (ω : SmoothTorusOneForm basis),
        areaDensityBoundary ω.val ω.property (liftTorusOrbitFilling (f t).val).val =
          vectorMeasureOneFormEval (U t) ω.val) →
      (∀ ε : ℝ, 0 < ε → ∃ r > 0, ∀ t q, A.quotientBoundaryMeasure (U t) (ball q r) ≤ ENNReal.ofReal ε) →
      ∀ {M τ : ℝ}, (∀ t, (U t).variation.real univ / (Nat.card G : ℝ) ≤ M) → 0 < τ →
      ∃ a : C(X, FinitePerimeterQuotientIndicatorClass G basis),
        (∀ i, a (q (i, 0)) = A.quotientMassClass (f (q (i, 0))) ∧
          a (q (i, 1)) = A.quotientMassClass (f (q (i, 1)))) ∧
        ∀ t, quotientLiftedIndicatorFlatDist (a t).val (A.quotientMassClass (f t)).val ≤ τ ∧
          quotientMassPerimeter (a t) ≤ M + τ := by
  let _ := A.torusMulAction
  let _ := A.orbitMetric
  let _ := quotientIndicatorMassMetric (G := G) (basis := basis)
  let _ := quotientLiftedIndicatorFlatMetric (G := G) (basis := basis)
  intro f hf U _ hU hSmall M τ hM hτ
  let b : C(X, IndicatorFilling.ComplementQuotient (torusOrbitArea G basis)) :=
    ⟨fun t => (A.quotientMassClass (f t)).val, hf⟩
  apply exists_continuous_graph_approximation_of_edges q hq hOverlap (A.quotientMassClass ∘ f)
    FinitePerimeterQuotientIndicatorClass.val b (fun a => quotientMassPerimeter a ≤ M + τ) τ
  intro i
  let e : C(I, X) := ⟨fun t => q (i, t), hq.continuous.comp (continuous_const.prodMk continuous_id)⟩
  let _ : ∀ t : I, IsFiniteMeasure ((U ∘ e) t).variation := fun t =>
    inferInstanceAs (IsFiniteMeasure (U (e t)).variation)
  have hConc (ε : ℝ) (hε : 0 < ε) : ∃ r > 0,
      ∀ t y, A.quotientBoundaryMeasure ((U ∘ e) t) (ball y r) ≤ ENNReal.ofReal ε := by
    obtain ⟨r, hr, h⟩ := hSmall ε hε
    exact ⟨r, hr, fun t y => h (e t) y⟩
  exact A.exists_quotientMass_interval_approximation hEffective (f ∘ e)
    (hf.comp e.continuous) (U ∘ e) (fun t => hU (e t)) hConc (fun t => hM (e t)) hτ

/-- Mass approximations preserving flat distance and perimeter up to
arbitrarily small error give the polygon lower bound for the input family. -/
theorem quotientPolygonWidth_le_of_mass_approximations
    [CompactSpace X] [T2Space X] [PseudoMetrizableSpace X] :
    letI := A.torusMulAction
    letI := A.frequencyMulAction
    letI := quotientIndicatorMassMetric (G := G) (basis := basis)
    ∀ (b : C(X, IndicatorFilling.ComplementQuotient (torusOrbitArea G basis))) (M : ℝ),
      (∀ τ : ℝ, 0 < τ → ∃ a : C(X, FinitePerimeterQuotientIndicatorClass G basis),
        ∀ x, quotientLiftedIndicatorFlatDist (a x).val (b x) ≤ τ ∧
          quotientMassPerimeter (a x) ≤ M + τ) →
      ∀ (hμ : torusOrbitArea G basis univ ≠ 0) (n : ℕ),
      DetectsCoverPower (IndicatorFilling.isAddQuotientCoveringMap_project (torusOrbitArea G basis) hμ) n b →
      quotientPolygonWidth A.frequencyPhase (n + 1) ≤ ENNReal.ofReal M := by
  let _ := A.torusMulAction
  let _ := A.frequencyMulAction
  let _ := quotientIndicatorMassMetric (G := G) (basis := basis)
  intro b M hMassApprox hμ n hDetect
  let ρ := (torusOrbitArea G basis).real univ / 2 / max 1 (torusFillingPoincareConstant basis)
  have hρ : 0 < ρ := div_pos (half_pos (ENNReal.toReal_pos hμ (measure_ne_top _ _)))
    (zero_lt_one.trans_le (le_max_left _ _))
  let W := quotientPolygonWidth A.frequencyPhase (n + 1)
  have hApprox (δ : ℝ) (hδ : 0 < δ) : W ≠ ∞ ∧ W.toReal ≤ M + δ := by
    let τ := min δ ρ / 2
    have hτ : 0 < τ := half_pos (lt_min hδ hρ)
    have hτρ : τ < ρ := (half_lt_self (lt_min hδ hρ)).trans_le (min_le_right _ _)
    have hτδ : τ ≤ δ := (half_le_self (lt_min hδ hρ).le).trans (min_le_left _ _)
    obtain ⟨a, ha⟩ := hMassApprox τ hτ
    have hDetect' := (detectsCoverPower_iff_of_small_quotientFlatDist (quotientMassClassToFlat.comp a) b hμ n
      (fun x => (ha x).1.trans_lt hτρ)).mpr hDetect
    obtain ⟨x, hx⟩ := A.exists_quotientPolygonWidth_le_of_massContinuous_detection n hμ a hDetect'
    let per := torusIndicatorClassPerimeter (liftTorusOrbitFillingClass (a x).val)
    have hFin : per / (Nat.card G : ℝ≥0∞) ≠ ∞ :=
      ENNReal.div_ne_top (a x).property (Nat.cast_ne_zero.mpr Nat.card_pos.ne')
    have hReal : (per / (Nat.card G : ℝ≥0∞)).toReal = quotientMassPerimeter (a x) := by
      rw [ENNReal.toReal_div, ENNReal.toReal_natCast]
      rfl
    refine ⟨ne_top_of_le_ne_top hFin hx, ?_⟩
    exact ((ENNReal.toReal_mono hFin hx).trans_eq hReal).trans ((ha x).2.trans (add_le_add le_rfl hτδ))
  have hW : W ≠ ∞ := (hApprox 1 one_pos).1
  have hWReal : W.toReal ≤ M := by
    by_contra! h
    have hδ := half_pos (sub_pos.mpr h)
    have hm := (hApprox ((W.toReal - M) / 2) hδ).2
    linarith only [h, hm]
  rw [show quotientPolygonWidth A.frequencyPhase (n + 1) = W from rfl, ← ENNReal.ofReal_toReal hW]
  exact ENNReal.ofReal_le_ofReal hWReal


/-- A detecting flat-continuous quotient graph family with no concentration
obeys the polygon lower bound at its original normalized perimeter. -/
theorem quotientPolygonWidth_le_of_flatContinuous_graph_detection
    [CompactSpace X] [T2Space X] [PseudoMetrizableSpace X]
    (hEffective : ∀ g : G, A.linear g = 1 → A.translation g = 0 → g = 1)
    (q : E × I → X) (hq : IsQuotientMap q)
    (hOverlap : ∀ p p' : E × I, p ≠ p' → q p = q p' →
      (p.2 = 0 ∨ p.2 = 1) ∧ (p'.2 = 0 ∨ p'.2 = 1)) :
    letI := A.torusMulAction
    letI := A.orbitMetric
    letI := A.frequencyMulAction
    ∀ (f : X → A.QuotientFinitePerimeterFilling)
      (hf : Continuous fun t => (A.quotientMassClass (f t)).val)
      (U : X → VectorMeasure (Torus basis) Plane) [∀ t, IsFiniteMeasure (U t).variation],
      (∀ t (ω : SmoothTorusOneForm basis),
        areaDensityBoundary ω.val ω.property (liftTorusOrbitFilling (f t).val).val =
          vectorMeasureOneFormEval (U t) ω.val) →
      (∀ ε : ℝ, 0 < ε → ∃ r > 0, ∀ t y, A.quotientBoundaryMeasure (U t) (ball y r) ≤ ENNReal.ofReal ε) →
      ∀ (M : ℝ), (∀ t, (U t).variation.real univ / (Nat.card G : ℝ) ≤ M) →
      ∀ (hμ : torusOrbitArea G basis univ ≠ 0) (n : ℕ),
      DetectsCoverPower (IndicatorFilling.isAddQuotientCoveringMap_project (torusOrbitArea G basis) hμ) n
        ⟨fun t => (A.quotientMassClass (f t)).val, hf⟩ →
      quotientPolygonWidth A.frequencyPhase (n + 1) ≤ ENNReal.ofReal M := by
  let _ := A.torusMulAction
  let _ := A.orbitMetric
  let _ := A.frequencyMulAction
  let _ := quotientIndicatorMassMetric (G := G) (basis := basis)
  intro f hf U _ hU hSmall M hM hμ n hDetect
  let b : C(X, IndicatorFilling.ComplementQuotient (torusOrbitArea G basis)) :=
    ⟨fun t => (A.quotientMassClass (f t)).val, hf⟩
  refine A.quotientPolygonWidth_le_of_mass_approximations b M ?_ hμ n hDetect
  intro τ hτ
  obtain ⟨a, _, ha⟩ := A.exists_quotientMass_graph_approximation hEffective q hq hOverlap
    f hf U hU hSmall hM hτ
  exact ⟨a, ha⟩

end MinMax.FlatTorus.AffineTorusAction
