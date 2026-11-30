import MinMax.FlatTorus.FlatSweepoutDetection
import MinMax.FlatTorus.TorusIntervalInterpolation

/-!
# Mass-continuous approximation on graph parameters

When copies of the interval are glued at their endpoints, the fixed-endpoint
approximations on the edges descend to the entire graph.
-/

namespace MinMax.FlatTorus

open MeasureTheory Metric ProjectiveSignSimplices Set TopologicalSpace Topology
open scoped ENNReal unitInterval

variable {basis : LatticeBasis} {X E : Type*} [TopologicalSpace X] [TopologicalSpace E]
  [DiscreteTopology E]

/-- An interval quotient with only endpoint identifications admits a
mass-continuous replacement of a flat-continuous torus family. -/
theorem exists_massContinuous_graph_approximation
    (q : E × I → X) (hq : IsQuotientMap q)
    (hOverlap : ∀ p p' : E × I, p ≠ p' → q p = q p' →
      (p.2 = 0 ∨ p.2 = 1) ∧ (p'.2 = 0 ∨ p'.2 = 1))
    (b : C(X, IndicatorFilling.ComplementQuotient (latticeArea basis)))
    (f : X → FinitePerimeterFilling basis)
    (hf : ∀ x, (finitePerimeterIndicatorClass (f x)).val = b x)
    (U : X → VectorMeasure (Torus basis) Plane) [∀ x, IsFiniteMeasure (U x).variation]
    (hU : ∀ x (ω : SmoothTorusOneForm basis), areaDensityBoundary ω.val ω.property (f x).val.val =
      vectorMeasureOneFormEval (U x) ω.val)
    (hSmall : ∀ ε : ℝ, 0 < ε → ∃ r > 0, ∀ x y, (U x).variation (ball y r) ≤ ENNReal.ofReal ε)
    (M : ℝ) (hM : ∀ x, (U x).variation.real univ ≤ M) {τ : ℝ} (hτ : 0 < τ) :
    letI := torusIndicatorMassMetric (basis := basis)
    ∃ a : C(X, FinitePerimeterIndicatorClass basis),
      (∀ i, a (q (i, 0)) = finitePerimeterIndicatorClass (f (q (i, 0))) ∧
        a (q (i, 1)) = finitePerimeterIndicatorClass (f (q (i, 1)))) ∧
      ∀ x, torusIndicatorFlatDist (a x).val (b x) ≤ τ ∧ torusFinitePerimeterClassPerimeter (a x) ≤ M + τ := by
  classical
  let _ := torusIndicatorMassMetric (basis := basis)
  let e (i : E) : C(I, X) := ⟨fun t => q (i, t), hq.continuous.comp (continuous_const.prodMk continuous_id)⟩
  have hEdge (i : E) : ∃ a : C(I, FinitePerimeterIndicatorClass basis),
      a 0 = finitePerimeterIndicatorClass (f (e i 0)) ∧
      a 1 = finitePerimeterIndicatorClass (f (e i 1)) ∧
      ∀ t, torusIndicatorFlatDist (a t).val (b (e i t)) ≤ τ ∧
        torusFinitePerimeterClassPerimeter (a t) ≤ M + τ := by
    let _ : ∀ t : I, IsFiniteMeasure ((U ∘ e i) t).variation := fun t =>
      inferInstanceAs (IsFiniteMeasure (U (e i t)).variation)
    have hBall (ε : ℝ) (hε : 0 < ε) : ∃ r > 0, ∀ t y,
        (U (e i t)).variation (ball y r) ≤ ENNReal.ofReal ε := by
      obtain ⟨r, hr, h⟩ := hSmall ε hε
      exact ⟨r, hr, fun t y => h (e i t) y⟩
    exact exists_massContinuous_interval_approximation (b.comp (e i)) (f ∘ e i)
      (fun t => hf (e i t)) (U ∘ e i) (fun t => hU (e i t)) hBall M (fun t => hM (e i t)) hτ
  choose A hA₀ hA₁ hA using hEdge
  let B (p : E × I) := A p.1 p.2
  have hB : Continuous B := continuous_prod_of_discrete_left.mpr fun i => (A i).continuous
  have hEnd (p : E × I) (hp : p.2 = 0 ∨ p.2 = 1) : B p = finitePerimeterIndicatorClass (f (q p)) := by
    rcases p with ⟨i, t⟩
    change t = 0 ∨ t = 1 at hp
    rcases hp with rfl | rfl
    · exact hA₀ i
    · exact hA₁ i
  have hAgree (p p' : E × I) (he : q p = q p') : B p = B p' := by
    by_cases h : p = p'
    · rw [h]
    · obtain ⟨hp, hp'⟩ := hOverlap p p' h he
      rw [hEnd p hp, hEnd p' hp', he]
  choose p hp using hq.surjective
  let a (x : X) := B (p x)
  have hComp (z : E × I) : a (q z) = B z := hAgree _ _ (hp (q z))
  have hCont : Continuous a := hq.continuous_iff.mpr (by
    have h : a ∘ q = B := funext hComp
    rwa [h])
  refine ⟨⟨a, hCont⟩, fun i => ⟨(hComp (i, 0)).trans (hA₀ i), (hComp (i, 1)).trans (hA₁ i)⟩, fun x => ?_⟩
  obtain ⟨⟨i, t⟩, rfl⟩ := hq.surjective x
  change torusIndicatorFlatDist (a (q (i, t))).val (b (q (i, t))) ≤ τ ∧
    torusFinitePerimeterClassPerimeter (a (q (i, t))) ≤ M + τ
  rw [hComp]
  exact hA i t

/-- The polygon lower bound applies to flat-continuous detecting graph
families with no concentration, using their full maximal perimeter bound. -/
theorem polygonWidth_le_of_flatContinuous_graph_detection
    [CompactSpace X] [T2Space X] [PseudoMetrizableSpace X]
    (q : E × I → X) (hq : IsQuotientMap q)
    (hOverlap : ∀ p p' : E × I, p ≠ p' → q p = q p' →
      (p.2 = 0 ∨ p.2 = 1) ∧ (p'.2 = 0 ∨ p'.2 = 1))
    (b : C(X, IndicatorFilling.ComplementQuotient (latticeArea basis)))
    (f : X → FinitePerimeterFilling basis)
    (hf : ∀ x, (finitePerimeterIndicatorClass (f x)).val = b x)
    (U : X → VectorMeasure (Torus basis) Plane) [∀ x, IsFiniteMeasure (U x).variation]
    (hU : ∀ x (ω : SmoothTorusOneForm basis), areaDensityBoundary ω.val ω.property (f x).val.val =
      vectorMeasureOneFormEval (U x) ω.val)
    (hSmall : ∀ ε : ℝ, 0 < ε → ∃ r > 0, ∀ x y, (U x).variation (ball y r) ≤ ENNReal.ofReal ε)
    (M : ℝ) (hM : ∀ x, (U x).variation.real univ ≤ M)
    (hμ : latticeArea basis univ ≠ 0) (n : ℕ)
    (hDetect : DetectsCoverPower (IndicatorFilling.isAddQuotientCoveringMap_project (latticeArea basis) hμ) n b) :
    polygonWidth basis (n + 1) ≤ ENNReal.ofReal M := by
  let _ := torusIndicatorMassMetric (basis := basis)
  let ρ := (latticeArea basis).real univ / 2 / max 1 (torusFillingPoincareConstant basis)
  have hρ : 0 < ρ := div_pos ((half_pos (ENNReal.toReal_pos hμ (measure_ne_top _ _))))
    (zero_lt_one.trans_le (le_max_left _ _))
  have hApprox (δ : ℝ) (hδ : 0 < δ) : (polygonWidth basis (n + 1)).toReal ≤ M + δ := by
    let τ := min δ ρ / 2
    have hτ : 0 < τ := half_pos (lt_min hδ hρ)
    have hτρ : τ < ρ := (half_lt_self (lt_min hδ hρ)).trans_le (min_le_right _ _)
    have hτδ : τ ≤ δ := (half_le_self (lt_min hδ hρ).le).trans (min_le_left _ _)
    obtain ⟨a, _, ha⟩ := exists_massContinuous_graph_approximation q hq hOverlap b f hf U hU hSmall M hM hτ
    have hDetect' := (detectsCoverPower_iff_of_small_torusFlatDist (torusMassClassToFlat.comp a) b hμ n
      (fun x => (ha x).1.trans_lt hτρ)).mpr hDetect
    obtain ⟨x, hx⟩ := exists_polygonWidth_le_of_massContinuous_detection n hμ a hDetect'
    exact (ENNReal.toReal_mono (a x).property hx).trans ((ha x).2.trans (add_le_add le_rfl hτδ))
  have hReal : (polygonWidth basis (n + 1)).toReal ≤ M := by
    by_contra! h
    have hHalf := hApprox (((polygonWidth basis (n + 1)).toReal - M) / 2) (half_pos (sub_pos.mpr h))
    linarith only [h, hHalf]
  rw [← ENNReal.ofReal_toReal (polygonWidth_ne_top _ _)]
  exact ENNReal.ofReal_le_ofReal hReal

end MinMax.FlatTorus
