import MinMax.FlatTorus.TorusUniformSpliceStages
import MinMax.FlatTorus.QuotientControlledMassInterpolation
import MinMax.VolumeSpectrum.IndicatorClassL1Metric

/-!
# Simultaneous splicing near a quotient anchor

Choose the representatives close to one lift of the anchor, then descend
each common splice stage to a finite-perimeter quotient class.
-/

namespace MinMax.FlatTorus.AffineTorusAction

open MeasureTheory Metric Set
open scoped ENNReal NNReal

variable {G : Type*} [Group G] [Finite G] {basis : LatticeBasis} (A : AffineTorusAction G basis)

/-- A simultaneous sequence of quotient splice stages ending at a
common anchor, with normalized mass and flat estimates. -/
def HasQuotientSpliceStages {J : Type*}
    (f : J → A.QuotientFinitePerimeterFilling) (a : A.QuotientFinitePerimeterFilling)
    (U : J → VectorMeasure (Torus basis) Plane) (V : VectorMeasure (Torus basis) Plane)
    (N : ℕ) (ε η : ℝ) : Prop :=
  letI := A.torusMulAction
  letI := quotientIndicatorMassMetric (G := G) (basis := basis)
  letI := IndicatorFilling.l1ClassMetric (torusOrbitArea G basis)
  let L := liftTorusOrbitFilling (G := G) (basis := basis)
  let m : ℝ := Nat.card G
  ∃ p : ℕ → J → A.QuotientFinitePerimeterFilling,
    (∀ j, A.quotientMassClass (p 0 j) = A.quotientMassClass (f j)) ∧
    (∀ n j, N ≤ n → p n j = a) ∧
    (∀ n j, quotientMassPerimeter (A.quotientMassClass (p n j)) ≤ ((U j).variation.real univ + ε) / m) ∧
    (∀ n j, n < N → dist (A.quotientMassClass (p n j)) (A.quotientMassClass (p (n + 1) j)) ≤ (η + ε) / m) ∧
    (∀ n j k, dist (A.quotientMassClass (p n j)) (A.quotientMassClass (p n k)) ≤
      dist (A.quotientMassClass (f j)) (A.quotientMassClass (f k)) + ε / m) ∧
    (∀ n j, quotientLiftedIndicatorFlatDist (A.quotientMassClass (p n j)).val (A.quotientMassClass a).val ≤
      max 1 (torusFillingPoincareConstant basis) *
        quotientLiftedIndicatorFlatDist (A.quotientMassClass (f j)).val (A.quotientMassClass a).val) ∧
    (∀ n j, dist (A.quotientMassClass (p n j)).val (A.quotientMassClass a).val ≤
      dist (A.quotientMassClass (f j)).val (A.quotientMassClass a).val) ∧
    ∀ n j, ∃ W : VectorMeasure (Torus basis) Plane, IsFiniteMeasure W.variation ∧
      (∀ ω : SmoothTorusOneForm basis, areaDensityBoundary ω.val ω.property (L (p n j).val).val =
        vectorMeasureOneFormEval W ω.val) ∧
      ∀ E, W.variation E ≤ (U j).variation E + V.variation E + ENNReal.ofReal ε

set_option maxHeartbeats 1500000 in
/-- At a fixed scale of local variation, finitely many quotient classes
that are sufficiently flat-close to one anchor admit simultaneous
discrete mass interpolation. The number of stages is uniformly bounded
and distances and perimeters are normalized on the quotient. -/
theorem exists_uniform_quotientSpliceStages_at_centers_near_anchor
    {J : Type*} [Fintype J] (a : A.QuotientFinitePerimeterFilling)
    (V : VectorMeasure (Torus basis) Plane) [IsFiniteMeasure V.variation]
    (B : ℝ≥0) {r ε η : ℝ} (hr : 0 < r) (hε : 0 < ε) (hη : 0 ≤ η) :
    letI := A.torusMulAction
    letI := A.orbitMetric
    let π := torusOrbitProjection G basis
    let L := liftTorusOrbitFilling (G := G) (basis := basis)
    (∀ ω : SmoothTorusOneForm basis,
      areaDensityBoundary ω.val ω.property (L a.val).val = vectorMeasureOneFormEval V ω.val) →
    ∃ ρ > 0, ∀ (f : J → A.QuotientFinitePerimeterFilling)
      (U : J → VectorMeasure (Torus basis) Plane) [∀ j, IsFiniteMeasure (U j).variation],
      (∀ j (ω : SmoothTorusOneForm basis), areaDensityBoundary ω.val ω.property (L (f j).val).val =
        vectorMeasureOneFormEval (U j) ω.val) →
      (∀ j, (U j).variation univ ≤ (B : ℝ≥0∞)) →
      (∀ j x, (U j).variation.real (π ⁻¹' ball (π x) r) +
        V.variation.real (π ⁻¹' ball (π x) r) ≤ η) →
      (∀ j, quotientLiftedIndicatorFlatDist (A.quotientMassClass (f j)).val (A.quotientMassClass a).val < ρ) →
      A.HasQuotientSpliceStages f a U V (torusCutCoverCenters basis hr).card ε η := by
  classical
  let _ := A.torusMulAction
  let _ := A.orbitMetric
  let _ := quotientIndicatorMassMetric (G := G) (basis := basis)
  let _ := IndicatorFilling.l1ClassMetric (torusOrbitArea G basis)
  intro π L hV
  let μ := latticeArea basis
  let ν := torusOrbitArea G basis
  let m : ℝ := Nat.card G
  let K := max 1 (torusFillingPoincareConstant basis)
  have hK : 0 < K := zero_lt_one.trans_le (le_max_left _ _)
  have hm : 0 < m := Nat.cast_pos.mpr Nat.card_pos
  obtain ⟨δ, hδ, hSplice⟩ := A.exists_uniform_torusSpliceStages_at_centers_near_anchor
    (J := J) (L a.val) V hV B hr hε (A.ae_affineInvariant_liftTorusOrbitFilling · a.val)
  refine ⟨δ / (m * K), div_pos hδ (mul_pos hm hK), ?_⟩
  intro f U hFin hU hB hLocal hNear
  have hCompare (j : J) :
      dist (A.quotientMassClass a).val (A.quotientMassClass (f j)).val ≤ K *
        quotientLiftedIndicatorFlatDist (A.quotientMassClass (f j)).val (A.quotientMassClass a).val := by
    change dist (IndicatorFilling.project ν a.val) (IndicatorFilling.project ν (f j).val) ≤ _
    rw [IndicatorFilling.l1ClassDist_project]
    let _ := quotientLiftedIndicatorFlatMetric (G := G) (basis := basis)
    have h := (quotientLiftedIndicatorFlatDist_comparison a.val (f j).val).2
    change _ ≤ K * dist (A.quotientMassClass a).val (A.quotientMassClass (f j)).val at h
    rwa [dist_comm (A.quotientMassClass a).val] at h
  have hLiftNorm (c : IndicatorFilling ν) : ‖(L c).val - (L a.val).val‖ = m * dist c a.val := by
    rw [← show dist (L c) (L a.val) = ‖(L c).val - (L a.val).val‖ by rw [Subtype.dist_eq, dist_eq_norm],
      dist_liftTorusOrbitFilling]
  have hOrient (j : J) : ∃ g : IndicatorFilling ν, ∃ T : VectorMeasure (Torus basis) Plane,
      IsFiniteMeasure T.variation ∧ T.variation = (U j).variation ∧
      IndicatorFilling.project ν g = IndicatorFilling.project ν (f j).val ∧
      (∀ ω : SmoothTorusOneForm basis,
        areaDensityBoundary ω.val ω.property (L g).val = vectorMeasureOneFormEval T ω.val) ∧
      ‖(L g).val - (L a.val).val‖ = m *
        dist (A.quotientMassClass a).val (A.quotientMassClass (f j)).val := by
    let b := (f j).val
    let b' := IndicatorFilling.complement ν b
    have hDist : dist (A.quotientMassClass a).val (A.quotientMassClass (f j)).val =
        min (dist a.val b) (dist a.val b') := IndicatorFilling.l1ClassDist_project ν a.val b
    by_cases h : dist a.val b ≤ dist a.val b'
    · exact ⟨b, U j, inferInstance, rfl, rfl, hU j, by rw [hLiftNorm, hDist, min_eq_left h, dist_comm b]⟩
    · rw [min_eq_right (le_of_not_ge h)] at hDist
      refine ⟨b', -U j, ?_, VectorMeasure.variation_neg _, ?_, ?_,
        by rw [hLiftNorm, hDist, dist_comm b']⟩
      · rw [VectorMeasure.variation_neg]
        infer_instance
      · exact (IndicatorFilling.project_eq_iff ν).mpr (Or.inr rfl)
      · intro ω
        rw [show L b' = IndicatorFilling.complement μ (L b) from liftTorusOrbitFilling_complement b,
          areaDensityBoundary_complement, vectorMeasureOneFormEval_neg, hU j ω]
  choose g T hTfin hTvar hg hT hLnear using hOrient
  let _ (j : J) : IsFiniteMeasure (T j).variation := hTfin j
  have hLiftClose (j : J) : ‖(L (g j)).val - (L a.val).val‖ ≤ m * (K *
      quotientLiftedIndicatorFlatDist (A.quotientMassClass (f j)).val (A.quotientMassClass a).val) := by
    rw [hLnear]
    exact mul_le_mul_of_nonneg_left (hCompare j) hm.le
  obtain ⟨P⟩ := hSplice (fun j => L (g j)) T hT
    (fun j k => A.ae_affineInvariant_liftTorusOrbitFilling k (g j))
    (fun j => by rw [hTvar]; exact hB j)
    (fun j x => by rw [hTvar]; exact hLocal j x) (fun j => (hLiftClose j).trans_lt (by
      rw [← mul_assoc]
      exact (lt_div_iff₀' (mul_pos hm hK)).mp (hNear j)))
  let E := A.quotientFillingHomeomorphInvariant
  let p₀ (n : ℕ) (j : J) := E.symm ⟨P.stage n j, P.invariant n j⟩
  have hLift (n j) : L (p₀ n j) = P.stage n j :=
    congrArg Subtype.val (E.apply_symm_apply ⟨P.stage n j, P.invariant n j⟩)
  let p (n : ℕ) (j : J) : A.QuotientFinitePerimeterFilling :=
    ⟨p₀ n j, by
      change torusAreaDensityPerimeter (L (p₀ n j)).val ≠ ∞
      rw [hLift]
      exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top (P.perimeter n j)⟩
  have hp (n j) : L (p n j).val = P.stage n j := hLift n j
  have hStart (j) : A.quotientMassClass (p 0 j) = A.quotientMassClass (f j) := by
    apply FinitePerimeterQuotientIndicatorClass.ext
    change IndicatorFilling.project ν (p 0 j).val = IndicatorFilling.project ν (f j).val
    have he : (p 0 j).val = g j := liftTorusOrbitFilling_injective ((hp 0 j).trans (P.start j))
    rw [he, hg]
  have hStep (n t : ℕ) (j k : J) :
      dist (A.quotientMassClass (p n j)) (A.quotientMassClass (p t k)) =
        (torusFillingMassCost (P.stage n j) (P.stage t k)).toReal / m := by
    change (torusFillingMassCost (L (p n j).val) (L (p t k).val)).toReal / m = _
    rw [hp, hp]
  refine ⟨p, hStart, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro n j hn
    apply Subtype.ext
    exact liftTorusOrbitFilling_injective ((hp n j).trans (P.finish n j hn))
  · intro n j
    have hh := ENNReal.toReal_mono ENNReal.ofReal_ne_top (P.perimeter n j)
    rw [ENNReal.toReal_ofReal (add_nonneg measureReal_nonneg hε.le), hTvar] at hh
    change (torusAreaDensityPerimeter (L (p n j).val).val).toReal / m ≤ _
    rw [hp]
    exact div_le_div_of_nonneg_right hh hm.le
  · intro n j hn
    rw [hStep]
    have hh := ENNReal.toReal_mono ENNReal.ofReal_ne_top (P.vertical n j hn)
    rw [ENNReal.toReal_ofReal (add_nonneg hη hε.le)] at hh
    exact div_le_div_of_nonneg_right hh hm.le
  · intro n j k
    have hInit := hStep 0 0 j k
    rw [hStart, hStart, P.start, P.start] at hInit
    rw [hStep, hInit, ← add_div]
    have hh := ENNReal.toReal_mono ENNReal.ofReal_ne_top (P.horizontal n j k)
    rw [ENNReal.toReal_ofReal (add_nonneg ENNReal.toReal_nonneg hε.le)] at hh
    exact div_le_div_of_nonneg_right hh hm.le
  · intro n j
    change torusFillingFlatCost (L (p n j).val) (L a.val) / m ≤ _
    rw [hp, div_le_iff₀ hm, mul_comm _ m]
    exact ((torusFillingFlatCost_comparison _ _).1.trans (min_le_left _ _)).trans
      ((P.near n j).trans (hLiftClose j))
  · intro n j
    have hNorm := P.near n j
    rw [← hp, hLnear, hLiftNorm] at hNorm
    have h := (le_of_mul_le_mul_left hNorm hm)
    change dist (IndicatorFilling.project ν (p n j).val) (IndicatorFilling.project ν a.val) ≤
      dist _ _
    rw [IndicatorFilling.l1ClassDist_project, dist_comm (A.quotientMassClass (f j)).val]
    exact (min_le_left _ _).trans h
  · intro n j
    have hLiftStage : liftTorusOrbitFilling (p n j).val = P.stage n j := hp n j
    rw [hLiftStage, ← hTvar j]
    exact P.local_variation n j

/-- Uniform simultaneous quotient splicing near a fixed anchor. -/
theorem exists_uniform_quotientSpliceStages_near_anchor
    {J : Type*} [Fintype J] (a : A.QuotientFinitePerimeterFilling)
    (V : VectorMeasure (Torus basis) Plane) [IsFiniteMeasure V.variation]
    (B : ℝ≥0) {r ε η : ℝ} (hr : 0 < r) (hε : 0 < ε) (hη : 0 ≤ η) :
    letI := A.torusMulAction
    letI := A.orbitMetric
    let π := torusOrbitProjection G basis
    let L := liftTorusOrbitFilling (G := G) (basis := basis)
    (∀ ω : SmoothTorusOneForm basis,
      areaDensityBoundary ω.val ω.property (L a.val).val = vectorMeasureOneFormEval V ω.val) →
    ∃ ρ > 0, ∃ M > 0, ∀ (f : J → A.QuotientFinitePerimeterFilling)
      (U : J → VectorMeasure (Torus basis) Plane) [∀ j, IsFiniteMeasure (U j).variation],
      (∀ j (ω : SmoothTorusOneForm basis), areaDensityBoundary ω.val ω.property (L (f j).val).val =
        vectorMeasureOneFormEval (U j) ω.val) →
      (∀ j, (U j).variation univ ≤ (B : ℝ≥0∞)) →
      (∀ j x, (U j).variation.real (π ⁻¹' ball (π x) r) +
        V.variation.real (π ⁻¹' ball (π x) r) ≤ η) →
      (∀ j, quotientLiftedIndicatorFlatDist (A.quotientMassClass (f j)).val (A.quotientMassClass a).val < ρ) →
      ∃ N ≤ M, A.HasQuotientSpliceStages f a U V N ε η := by
  let _ := A.torusMulAction
  let _ := A.orbitMetric
  intro π L hV
  obtain ⟨ρ, hρ, hStage⟩ := A.exists_uniform_quotientSpliceStages_at_centers_near_anchor
    (J := J) a V B hr hε hη hV
  refine ⟨ρ, hρ, _, torusCutCoverCenters_card_pos basis hr, ?_⟩
  intro f U _ hU hB hLocal hNear
  exact ⟨_, le_rfl, hStage f U hU hB hLocal hNear⟩

set_option maxHeartbeats 1500000 in
/-- A compact family of candidate anchors supplies a common flat scale and
a common bound on the number of stages. Input labels can be any quotient
fillings satisfying the same perimeter and local variation bounds. -/
theorem exists_uniform_quotientSpliceStages_at_centers_near_compact_family
    {J X : Type*} [Fintype J] [TopologicalSpace X] [CompactSpace X]
    (a : X → A.QuotientFinitePerimeterFilling)
    (V : X → VectorMeasure (Torus basis) Plane) [∀ x, IsFiniteMeasure (V x).variation]
    (B : ℝ≥0) {r ε τ η θ : ℝ} (hr : 0 < r) (hε : 0 < ε) (hτ : 0 < τ) (hηθ : 0 ≤ η + θ) :
    letI := A.torusMulAction
    letI := A.orbitMetric
    letI := quotientLiftedIndicatorFlatMetric (G := G) (basis := basis)
    let π := torusOrbitProjection G basis
    let L := liftTorusOrbitFilling (G := G) (basis := basis)
    Continuous (fun x => (A.quotientMassClass (a x)).val) →
    (∀ x (ω : SmoothTorusOneForm basis),
      areaDensityBoundary ω.val ω.property (L (a x).val).val = vectorMeasureOneFormEval (V x) ω.val) →
    (∀ x q, (V x).variation.real (π ⁻¹' ball (π q) r) ≤ θ) →
    ∃ ρ > 0, ∀ (x : X) (f : J → A.QuotientFinitePerimeterFilling)
      (U : J → VectorMeasure (Torus basis) Plane) [∀ j, IsFiniteMeasure (U j).variation],
      (∀ j (ω : SmoothTorusOneForm basis), areaDensityBoundary ω.val ω.property (L (f j).val).val =
        vectorMeasureOneFormEval (U j) ω.val) →
      (∀ j, (U j).variation univ ≤ (B : ℝ≥0∞)) →
      (∀ j q, (U j).variation.real (π ⁻¹' ball (π q) r) ≤ η) →
      (∀ j, dist (A.quotientMassClass (f j)).val (A.quotientMassClass (a x)).val < ρ) →
      ∃ y : X, dist (A.quotientMassClass (a x)).val (A.quotientMassClass (a y)).val < τ ∧
        A.HasQuotientSpliceStages f (a y) U (V y) (torusCutCoverCenters basis hr).card ε (η + θ) := by
  classical
  let _ := A.torusMulAction
  let _ := A.orbitMetric
  let _ := quotientLiftedIndicatorFlatMetric (G := G) (basis := basis)
  intro π L ha hV hθ
  have hAnchor (x : X) :=
    A.exists_uniform_quotientSpliceStages_at_centers_near_anchor (J := J) (a x) (V x) B hr hε hηθ (hV x)
  choose δ hδ hStage using hAnchor
  let z (x : X) := (A.quotientMassClass (a x)).val
  let W (x : X) := ball (z x) (min (δ x) τ)
  have hK : IsCompact (range z) := isCompact_range ha
  have hCover : range z ⊆ ⋃ x, W x := by
    rintro _ ⟨x, rfl⟩
    exact mem_iUnion.mpr ⟨x, mem_ball_self (lt_min (hδ x) hτ)⟩
  obtain ⟨ρ, hρ, hBall⟩ := lebesgue_number_lemma_of_metric hK (fun x : X => isOpen_ball) hCover
  refine ⟨ρ, hρ, ?_⟩
  intro x f U hFin hU hB hη hNear
  obtain ⟨y, hy⟩ := hBall (z x) (mem_range_self x)
  refine ⟨y, (mem_ball.mp (hy (mem_ball_self hρ))).trans_le (min_le_right _ _), ?_⟩
  exact hStage y f U hU hB
    (fun j q => add_le_add (hη j q) (hθ y q))
    (fun j => (mem_ball.mp (hy (mem_ball.mpr (hNear j)))).trans_le (min_le_left _ _))

/-- Uniform simultaneous splicing near a compact family of anchors. -/
theorem exists_uniform_quotientSpliceStages_near_compact_family
    {J X : Type*} [Fintype J] [TopologicalSpace X] [CompactSpace X]
    (a : X → A.QuotientFinitePerimeterFilling)
    (V : X → VectorMeasure (Torus basis) Plane) [∀ x, IsFiniteMeasure (V x).variation]
    (B : ℝ≥0) {r ε τ η θ : ℝ} (hr : 0 < r) (hε : 0 < ε) (hτ : 0 < τ) (hηθ : 0 ≤ η + θ) :
    letI := A.torusMulAction
    letI := A.orbitMetric
    letI := quotientLiftedIndicatorFlatMetric (G := G) (basis := basis)
    let π := torusOrbitProjection G basis
    let L := liftTorusOrbitFilling (G := G) (basis := basis)
    Continuous (fun x => (A.quotientMassClass (a x)).val) →
    (∀ x (ω : SmoothTorusOneForm basis),
      areaDensityBoundary ω.val ω.property (L (a x).val).val = vectorMeasureOneFormEval (V x) ω.val) →
    (∀ x q, (V x).variation.real (π ⁻¹' ball (π q) r) ≤ θ) →
    ∃ ρ > 0, ∃ M > 0, ∀ (x : X) (f : J → A.QuotientFinitePerimeterFilling)
      (U : J → VectorMeasure (Torus basis) Plane) [∀ j, IsFiniteMeasure (U j).variation],
      (∀ j (ω : SmoothTorusOneForm basis), areaDensityBoundary ω.val ω.property (L (f j).val).val =
        vectorMeasureOneFormEval (U j) ω.val) →
      (∀ j, (U j).variation univ ≤ (B : ℝ≥0∞)) →
      (∀ j q, (U j).variation.real (π ⁻¹' ball (π q) r) ≤ η) →
      (∀ j, dist (A.quotientMassClass (f j)).val (A.quotientMassClass (a x)).val < ρ) →
      ∃ y : X, dist (A.quotientMassClass (a x)).val (A.quotientMassClass (a y)).val < τ ∧
        ∃ N ≤ M, A.HasQuotientSpliceStages f (a y) U (V y) N ε (η + θ) := by
  let _ := A.torusMulAction
  let _ := A.orbitMetric
  let _ := quotientLiftedIndicatorFlatMetric (G := G) (basis := basis)
  intro π L ha hV hθ
  obtain ⟨ρ, hρ, hStage⟩ := A.exists_uniform_quotientSpliceStages_at_centers_near_compact_family
    (J := J) a V B hr hε hτ hηθ ha hV hθ
  refine ⟨ρ, hρ, _, torusCutCoverCenters_card_pos basis hr, ?_⟩
  intro x f U _ hU hB hη hNear
  obtain ⟨y, hy, hStage'⟩ := hStage x f U hU hB hη hNear
  exact ⟨y, hy, _, le_rfl, hStage'⟩

end MinMax.FlatTorus.AffineTorusAction
