import MinMax.FlatTorus.QuotientUniformCubicalRefinement
import MinMax.VolumeSpectrum.ScaledGridGluing

/-! # A compatible refinement of one quotient cubical skeleton -/

namespace MinMax.FlatTorus.AffineTorusAction

open MeasureTheory Metric Set CubicalCollar CubicalRefinement UnitGridFace
open scoped ENNReal NNReal

variable {G : Type*} [Group G] [Finite G] {basis : LatticeBasis} (A : AffineTorusAction G basis)

/-- A quotient class has a representative with the indicated lifted
boundary mass and local variation bounds. -/
def HasQuotientBoundaryBounds (r : ℝ) (B η : ℝ≥0∞) :
    letI := A.torusMulAction
    FinitePerimeterQuotientIndicatorClass G basis → Prop := by
  let _ := A.torusMulAction
  let _ := A.orbitMetric
  let π := torusOrbitProjection G basis
  exact fun c => ∃ f : A.QuotientFinitePerimeterFilling, A.quotientMassClass f = c ∧
    ∃ U : VectorMeasure (Torus basis) Plane, IsFiniteMeasure U.variation ∧
      (∀ ω : SmoothTorusOneForm basis, areaDensityBoundary ω.val ω.property
        (liftTorusOrbitFilling f.val).val = vectorMeasureOneFormEval U ω.val) ∧
      U.variation univ ≤ B ∧
      ∀ q, U.variation (π ⁻¹' ball (π q) r) ≤ η

theorem hasQuotientBoundaryBounds_mono {r : ℝ} {B B' η η' : ℝ≥0∞}
    (hB : B ≤ B') (hη : η ≤ η') :
    letI := A.torusMulAction
    ∀ c, A.HasQuotientBoundaryBounds r B η c → A.HasQuotientBoundaryBounds r B' η' c := by
  let _ := A.torusMulAction
  rintro c ⟨f, hf, U, hFin, hU, hMass, hLocal⟩
  exact ⟨f, hf, U, hFin, hU, hMass.trans hB, fun q => (hLocal q).trans hη⟩

/-- A bound on lifted boundary mass gives the normalized quotient perimeter bound. -/
theorem quotientMassPerimeter_le_of_hasQuotientBoundaryBounds {r : ℝ} {B : ℝ≥0} {η : ℝ≥0∞} :
    letI := A.torusMulAction
    ∀ c, A.HasQuotientBoundaryBounds r B η c →
      quotientMassPerimeter c ≤ (B : ℝ) / (Nat.card G : ℝ) := by
  let _ := A.torusMulAction
  rintro c ⟨f, rfl, U, hFin, hU, hMass, _⟩
  unfold quotientMassPerimeter torusFinitePerimeterClassPerimeter
  change (torusIndicatorClassPerimeter (liftTorusOrbitFillingClass
    (IndicatorFilling.project (torusOrbitArea G basis) f.val))).toReal / (Nat.card G : ℝ) ≤ _
  rw [liftTorusOrbitFillingClass_project, torusIndicatorClassPerimeter_project,
    torusAreaDensityPerimeter_eq_variation_univ _ U hU]
  exact div_le_div_of_nonneg_right (ENNReal.toReal_mono ENNReal.coe_ne_top hMass) (Nat.cast_nonneg _)

set_option maxHeartbeats 2000000 in
/-- A whole layer of cells admits a common quotient refinement if each
coarse boundary is sufficiently flat-close to its candidate anchor.
The older skeleta are pulled back exactly by the global parent map. -/
theorem exists_quotient_cubical_layer_refinement
    {ι X : Type*} [DecidableEq ι] [TopologicalSpace X] [CompactSpace X]
    (n : ℕ) {L M : ℤ} (hL : 0 < L) (hM : 8 ≤ M)
    {r ε τ : ℝ} (hr : 0 < r) (hε : 0 < ε) (hτ : 0 < τ)
    (hSize : 2 * ((torusCutCoverCenters basis hr).card : ℤ) + 2 ≤ M * L)
    (a : X → A.QuotientFinitePerimeterFilling)
    (V : X → VectorMeasure (Torus basis) Plane) [∀ x, IsFiniteMeasure (V x).variation]
    (B η θ : ℝ≥0) :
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
    (∀ x q, (V x).variation (π ⁻¹' ball (π q) r) ≤ (θ : ℝ≥0∞)) →
    ∃ ρ > 0, ∀ (K : UnitGridComplex ι) (p : UnitGridFace ι → X) (b : (ι → ℤ) → Y),
      (∀ f ∈ K.faces, f.active.card ≤ n → ∀ z ∈ f.scaledVertices L,
        A.HasQuotientBoundaryBounds r B η (b z)) →
      (∀ f ∈ K.faces, f.active.card = n + 1 → ∀ z ∈ f.scaledBoundary L,
        dist (b z).val (A.quotientMassClass (a (p f))).val < ρ) →
      ∀ {δ : ℝ}, 0 ≤ δ →
      (∀ f ∈ K.faces, f.active.card ≤ n → ∀ z ∈ f.scaledVertices L,
        ∀ w ∈ f.scaledVertices L, latticeAdjacent z w → dist (b z) (b w) ≤ δ) →
      ∃ F : (ι → ℤ) → Y,
        (∀ f ∈ K.faces, f.active.card ≤ n → ∀ z ∈ f.scaledVertices (M * L), F z = b (parentVertex M z)) ∧
        (∀ f ∈ K.faces, f.active.card = n + 1 → ∀ z ∈ f.scaledVertices (M * L),
          dist (F z).val (A.quotientMassClass (a (p f))).val ≤ τ) ∧
        (∀ f ∈ K.faces, f.active.card ≤ n + 1 → ∀ z ∈ f.scaledVertices (M * L),
          A.HasQuotientBoundaryBounds r (ENNReal.ofReal ((B : ℝ) + ε))
            ((η : ℝ≥0∞) + (θ : ℝ≥0∞) + ENNReal.ofReal ε) (F z)) ∧
        ∀ f ∈ K.faces, f.active.card ≤ n + 1 → ∀ z ∈ f.scaledVertices (M * L),
          ∀ w ∈ f.scaledVertices (M * L), latticeAdjacent z w →
            dist (F z) (F w) ≤ max δ ((2 * n : ℕ) * (δ + ε / m) + ((η : ℝ) + (θ : ℝ) + ε) / m) := by
  classical
  let _ := A.torusMulAction
  let _ := A.orbitMetric
  let _ := quotientIndicatorMassMetric (G := G) (basis := basis)
  let _ := quotientLiftedIndicatorFlatMetric (G := G) (basis := basis)
  intro π m Y ha hV hθ
  obtain ⟨ρ, hρ, hRefine⟩ := A.exists_uniform_quotient_cubical_refinement_near_compact_family
    (d := n) hL hM hr hε hτ hSize a V B η θ ha hV hθ
  refine ⟨ρ, hρ, ?_⟩
  intro K p b hBounds hClose δ hδ hFine
  have hMP : 0 < M := by omega
  have hML : 0 < M * L := mul_pos hMP hL
  let I := {f : UnitGridFace ι // f ∈ K.faces ∧ f.active.card = n + 1}
  let newMass := ENNReal.ofReal ((B : ℝ) + ε)
  let newLocal := (η : ℝ≥0∞) + (θ : ℝ≥0∞) + ENNReal.ofReal ε
  let newStep := (2 * n : ℕ) * (δ + ε / m) + ((η : ℝ) + (θ : ℝ) + ε) / m
  have hFace (i : I) : ∃ g : (ι → ℤ) → Y,
      (∀ z ∈ i.val.scaledBoundary (M * L), g z = b (parentVertex M z)) ∧
      (∀ z ∈ i.val.scaledVertices (M * L), ∀ w ∈ i.val.scaledVertices (M * L),
        latticeAdjacent z w → dist (g z) (g w) ≤ newStep) ∧
      ∀ z ∈ i.val.scaledVertices (M * L),
        dist (g z).val (A.quotientMassClass (a (p i.val))).val ≤ τ ∧
        A.HasQuotientBoundaryBounds r newMass newLocal (g z) := by
    let e : Fin (n + 1) ≃ i.val.active :=
      (Fintype.equivFinOfCardEq ((Fintype.card_coe i.val.active).trans i.property.2)).symm
    let J := {z : Vertex n // OnBoundary L z}
    let v (j : J) := i.val.writeScaled L e j.val
    have hv (j : J) : v j ∈ i.val.scaledBoundary L :=
      i.val.writeScaled_mem_scaledBoundary hL.le e j.property
    have hc (j : J) : A.HasQuotientBoundaryBounds r B η (b (v j)) := by
      have h := hv j
      rw [i.val.scaledBoundary_eq_iUnion_fixCoordinate hL] at h
      obtain ⟨q, hq⟩ := mem_iUnion.mp h
      obtain ⟨hq', hq''⟩ := mem_iUnion.mp hq
      obtain ⟨upper, hv'⟩ := mem_iUnion.mp hq''
      refine hBounds _ (K.fix_mem i.property.1 hq' upper) ?_ _ hv'
      change (i.val.active.erase q).card ≤ n
      rw [Finset.card_erase_of_mem hq', i.property.2]
      omega
    choose f hf U hFin hU hTotal hLocal using hc
    let _ (j : J) : IsFiniteMeasure (U j).variation := hFin j
    have hEdge (j k : J) (he : AxisAdjacent j.val k.val) :
        dist (A.quotientMassClass (f j)) (A.quotientMassClass (f k)) ≤ δ := by
      rw [hf, hf]
      have hA := i.val.latticeAdjacent_writeScaled L e he
      obtain ⟨q, hq, upper, h1, h2⟩ :=
        i.val.exists_fixCoordinate_of_scaledBoundary_latticeAdjacent hL (hv j) (hv k) hA
      refine hFine _ (K.fix_mem i.property.1 hq upper) ?_ _ h1 _ h2 hA
      change (i.val.active.erase q).card ≤ n
      rw [Finset.card_erase_of_mem hq, i.property.2]
      omega
    obtain ⟨F, hBoundary, hFedge, hAll⟩ := hRefine (p i.val) f U hU hTotal hLocal
      (fun j => by rw [hf]; exact hClose i.val i.property.1 i.property.2 (v j) (hv j)) hδ hEdge
    let g (z : ι → ℤ) := A.quotientMassClass (F (i.val.readScaled (M * L) e z))
    refine ⟨g, ?_, ?_, ?_⟩
    · intro z hz
      obtain ⟨j, hj, hClass⟩ := hBoundary _ (i.val.readScaled_mem_boundary hML.le e hz)
      have hAbs : v j = parentVertex M z :=
        (congrArg (i.val.writeScaled L e) (funext hj)).trans
          (i.val.writeScaled_parent_readScaled L hMP e hz.1)
      exact hClass.trans ((hf j).trans (congrArg b hAbs))
    · intro z hz w hw hzw
      exact hFedge _ _ (i.val.readScaled_mem_cube e hz) (i.val.readScaled_mem_cube e hw)
        (i.val.readScaled_close_of_latticeAdjacent (M * L) e hzw)
    · intro z hz
      obtain ⟨_, hFlat, W, hWfin, hW, hMass, hLoc⟩ := hAll _ (i.val.readScaled_mem_cube e hz)
      exact ⟨hFlat, _, rfl, W, hWfin, hW, hMass, hLoc⟩
  choose g hgBoundary hgFine hgAll using hFace
  obtain ⟨F, hNew, hOld⟩ := K.exists_gluing_of_scaled_face_refinements n hL hMP b g hgBoundary
  refine ⟨F, hOld, ?_, ?_, ?_⟩
  · intro f hf hd z hz
    let i : I := ⟨f, hf, hd⟩
    rw [hNew i z hz]
    exact (hgAll i z hz).1
  · intro f hf hd z hz
    by_cases h : f.active.card ≤ n
    · rw [hOld f hf h z hz]
      have hB : (B : ℝ≥0∞) ≤ newMass := by
        rw [← ENNReal.ofReal_coe_nnreal]
        exact ENNReal.ofReal_le_ofReal (le_add_of_nonneg_right hε.le)
      have hη : (η : ℝ≥0∞) ≤ newLocal :=
        (le_add_right le_rfl).trans (le_add_right le_rfl)
      exact A.hasQuotientBoundaryBounds_mono hB hη _ (hBounds f hf h _ (f.parent_mem_scaledVertices hMP hz))
    · let i : I := ⟨f, hf, by omega⟩
      rw [hNew i z hz]
      exact (hgAll i z hz).2
  · intro f hf hd z hz w hw hzw
    by_cases h : f.active.card ≤ n
    · rw [hOld f hf h z hz, hOld f hf h w hw]
      exact (hFine f hf h _ (f.parent_mem_scaledVertices hMP hz)
        _ (f.parent_mem_scaledVertices hMP hw) (latticeAdjacent_parent hMP hzw)).trans (le_max_left _ _)
    · let i : I := ⟨f, hf, by omega⟩
      rw [hNew i z hz, hNew i w hw]
      exact (hgFine i z hz w hw hzw).trans (le_max_right _ _)

end MinMax.FlatTorus.AffineTorusAction
