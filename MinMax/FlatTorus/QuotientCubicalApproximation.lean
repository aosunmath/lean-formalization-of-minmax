import MinMax.FlatTorus.QuotientCubicalDiscretization
import MinMax.FlatTorus.QuotientGridMassExtension

/-! # Mass approximation from compatible cubical vertex data -/

namespace MinMax.FlatTorus.AffineTorusAction

open MeasureTheory Metric Set UnitGridFace
open scoped ENNReal NNReal

variable {G : Type*} [Group G] [Finite G] {basis : LatticeBasis} (A : AffineTorusAction G basis)

set_option maxHeartbeats 2000000 in
/-- On a suitable coarse grid and its prescribed refinement, the discrete
labels produce a mass-continuous family with arbitrarily small flat error
and perimeter excess. The geometric input specifies each fine cell's
coarse parent and a parameter map into the refinement. -/
theorem exists_quotientMass_approximation_from_refined_grid
    {ι X : Type*} [DecidableEq ι] [TopologicalSpace X] [CompactSpace X]
    (hEffective : ∀ g : G, A.linear g = 1 → A.translation g = 0 → g = 1)
    (a : X → A.QuotientFinitePerimeterFilling)
    (V : X → VectorMeasure (Torus basis) Plane) [∀ x, IsFiniteMeasure (V x).variation]
    (B : ℝ≥0) (n : ℕ) {τ : ℝ} (hτ : 0 < τ) :
    letI := A.torusMulAction
    letI := A.orbitMetric
    letI := quotientIndicatorMassMetric (G := G) (basis := basis)
    letI := quotientLiftedIndicatorFlatMetric (G := G) (basis := basis)
    let π := torusOrbitProjection G basis
    let m : ℝ := Nat.card G
    let Y := FinitePerimeterQuotientIndicatorClass G basis
    Continuous (fun x => (A.quotientMassClass (a x)).val) →
    (∀ x (ω : SmoothTorusOneForm basis),
      areaDensityBoundary ω.val ω.property (liftTorusOrbitFilling (a x).val).val =
        vectorMeasureOneFormEval (V x) ω.val) →
    (∀ x, (V x).variation univ ≤ (B : ℝ≥0∞)) →
    (∀ b : ℝ, 0 < b → ∃ r > 0, ∀ x q,
      (V x).variation (π ⁻¹' ball (π q) r) ≤ ENNReal.ofReal b) →
    ∃ L : ℤ, 0 < L ∧ ∃ κ > 0,
      ∀ (K R : UnitGridComplex ι) (p : UnitGridFace ι → X)
        (parent : UnitGridFace ι → UnitGridFace ι) (e : C(X, R.skeleton n)),
        (∀ f ∈ K.faces, ∀ i ∈ f.active, ∀ upper : Bool,
          dist (A.quotientMassClass (a (p (f.fixCoordinate i upper)))).val
            (A.quotientMassClass (a (p f))).val < κ) →
        (∀ g ∈ R.faces, parent g ∈ K.faces ∧ (parent g).active.card ≤ n ∧
          g.lower ∈ (parent g).scaledVertices L ∧
          ∀ i ∈ g.active, (g.fixCoordinate i true).lower ∈ (parent g).scaledVertices L) →
        (∀ x g, g ∈ R.faces → g.active.card ≤ n → (e x).val ∈ g.carrier →
          dist (A.quotientMassClass (a (p (parent g)))).val (A.quotientMassClass (a x)).val ≤ τ / 4) →
        ∃ F : C(X, Y), ∀ x,
          dist (F x).val (A.quotientMassClass (a x)).val ≤ τ ∧
          quotientMassPerimeter (F x) ≤ (B : ℝ) / m + τ := by
  let _ := A.torusMulAction
  let _ := A.orbitMetric
  let _ := quotientIndicatorMassMetric (G := G) (basis := basis)
  let _ := quotientLiftedIndicatorFlatMetric (G := G) (basis := basis)
  intro π m Y ha hV hB hConc
  let C := max 1 (torusFillingPoincareConstant basis)
  have hC : 1 ≤ C := le_max_left _ _
  let η := τ / 4
  have hη : 0 < η := by positivity
  let ε := η / C
  have hε : 0 < ε := div_pos hη (zero_lt_one.trans_le hC)
  have hεη : ε ≤ η := div_le_self hη.le hC
  have hCε : C * ε = η := mul_div_cancel₀ _ (ne_of_gt (zero_lt_one.trans_le hC))
  obtain ⟨d, hd, hExtend⟩ := A.exists_quotientMass_extension_of_fine_grid_uniform
    (ι := ι) hEffective n hε
  obtain ⟨L, hL, κ, hκ, hLabels⟩ := A.exists_arbitrarily_fine_quotient_cubical_discretization
    (ι := ι) a V B n hη hd ha hV hB hConc
  refine ⟨L, hL, κ, hκ, fun K R p parent e hCoherent hParent hNear => ?_⟩
  obtain ⟨v, _, hBounds, hFine⟩ := hLabels K p hCoherent
  have hStep (g : UnitGridFace ι) (hg : g ∈ R.faces) (i : ι) (hi : i ∈ g.active) :
      dist (v g.lower) (v (g.fixCoordinate i true).lower) ≤ d := by
    obtain ⟨hp, hd', hLow, hHigh⟩ := hParent g hg
    apply hFine (parent g) hp hd' g.lower hLow _ (hHigh i hi)
    refine ⟨i, fun j hj => ?_, ?_⟩
    · simp [UnitGridFace.fixCoordinate, hj]
    · simp [UnitGridFace.fixCoordinate]
  obtain ⟨S, _, hS⟩ := hExtend R v hStep
  refine ⟨S.comp e, fun x => ?_⟩
  obtain ⟨g, hg, hdim, hInside⟩ := R.mem_skeleton_iff.mp (e x).property
  obtain ⟨hp, hParentDim, hLow, _⟩ := hParent g hg
  obtain ⟨hNearMass, hBoundMass⟩ := hS g hg hdim ⟨(e x).val, hInside⟩
  obtain ⟨hNearFlat, hBoundPerim⟩ := hBounds (parent g) hp hParentDim _ hLow
  have hFirst : dist (S (e x)).val (v g.lower).val ≤ η := by
    rw [dist_comm (v g.lower)] at hNearMass
    have h := quotientLiftedIndicatorFlatDist_le_massDist (S (e x)) (v g.lower)
    exact h.trans ((mul_le_mul (le_max_right _ _) hNearMass dist_nonneg (zero_le_one.trans hC)).trans_eq hCε)
  have hSecond := hNear x g hg hdim hInside
  change dist (S (e x)).val (A.quotientMassClass (a x)).val ≤ τ ∧
    quotientMassPerimeter (S (e x)) ≤ (B : ℝ) / m + τ
  constructor
  · exact (dist_triangle _ (v g.lower).val _).trans (by
      have ht := dist_triangle (v g.lower).val (A.quotientMassClass (a (p (parent g)))).val
        (A.quotientMassClass (a x)).val
      dsimp [η] at hFirst hNearFlat
      linarith)
  · linarith [hBoundMass, hBoundPerim, hεη, show η = τ / 4 from rfl]

end MinMax.FlatTorus.AffineTorusAction
