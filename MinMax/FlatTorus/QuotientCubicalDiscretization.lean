import MinMax.FlatTorus.QuotientCubicalLayer

/-! # Discrete quotient interpolation over all cubical skeleta -/

namespace MinMax.FlatTorus.AffineTorusAction

open MeasureTheory Metric Set CubicalRefinement UnitGridFace
open scoped ENNReal NNReal

variable {G : Type*} [Group G] [Finite G] {basis : LatticeBasis} (A : AffineTorusAction G basis)

/-- The lifted local variation bound after a given number of cell attachments. -/
def cubicalLocalVariationBound (θ ε : ℝ≥0) (n : ℕ) : ℝ≥0 :=
  θ + n * (θ + ε)

/-- The normalized bound on mass jumps after a given number of cell attachments. -/
noncomputable def cubicalMassJumpBound (m : ℝ) (θ ε : ℝ≥0) : ℕ → ℝ
  | 0 => 0
  | n + 1 =>
    let δ := cubicalMassJumpBound m θ ε n
    max δ ((2 * n : ℕ) * (δ + (ε : ℝ) / m) +
      ((cubicalLocalVariationBound θ ε n : ℝ) + (θ : ℝ) + (ε : ℝ)) / m)

theorem cubicalMassJumpBound_nonneg (m : ℝ) (θ ε : ℝ≥0) (n : ℕ) :
    0 ≤ cubicalMassJumpBound m θ ε n := by
  induction n with
  | zero => exact le_rfl
  | succ n ih => exact ih.trans (le_max_left _ _)

/-- A dimension-dependent coefficient bounding the accumulated mass jumps. -/
noncomputable def cubicalMassJumpFactor : ℕ → ℝ
  | 0 => 0
  | n + 1 =>
    let c := cubicalMassJumpFactor n
    max c ((2 * n : ℕ) * (c + 1) + ((n : ℝ) + 2))

theorem cubicalMassJumpFactor_nonneg (n : ℕ) : 0 ≤ cubicalMassJumpFactor n := by
  induction n with
  | zero => exact le_rfl
  | succ n ih => exact ih.trans (le_max_left _ _)

/-- Small cutting errors and small local variation make every final
edge arbitrarily fine, with a factor depending only on the dimension. -/
theorem cubicalMassJumpBound_le (m : ℝ) (hm : 1 ≤ m) (θ ε : ℝ≥0) (n : ℕ) :
    cubicalMassJumpBound m θ ε n ≤ cubicalMassJumpFactor n * ((θ : ℝ) + (ε : ℝ)) := by
  let s : ℝ := (θ : ℝ) + (ε : ℝ)
  have hs : 0 ≤ s := add_nonneg θ.coe_nonneg ε.coe_nonneg
  induction n with
  | zero => simp [cubicalMassJumpBound, cubicalMassJumpFactor]
  | succ n ih =>
    let c := cubicalMassJumpFactor n
    let d := cubicalMassJumpBound m θ ε n
    have he : (ε : ℝ) / m ≤ s :=
      (div_le_self ε.coe_nonneg hm).trans (le_add_of_nonneg_left θ.coe_nonneg)
    let b : ℝ := (cubicalLocalVariationBound θ ε n : ℝ) + (θ : ℝ) + (ε : ℝ)
    have hb : 0 ≤ b := by dsimp [b]; positivity
    have hlocal : b ≤ ((n : ℝ) + 2) * s := by
      simp only [b, cubicalLocalVariationBound, NNReal.coe_add, NNReal.coe_mul, NNReal.coe_natCast, s]
      linarith only [ε.coe_nonneg]
    have hb' := (div_le_self hb hm).trans hlocal
    change max d ((2 * n : ℕ) * (d + (ε : ℝ) / m) + b / m) ≤
      max c ((2 * n : ℕ) * (c + 1) + ((n : ℝ) + 2)) * s
    refine max_le (ih.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hs)) ?_
    calc
      (2 * n : ℕ) * (d + (ε : ℝ) / m) + b / m ≤
          (2 * n : ℕ) * (c * s + s) + ((n : ℝ) + 2) * s :=
        add_le_add (mul_le_mul_of_nonneg_left (add_le_add ih he) (Nat.cast_nonneg _)) hb'
      _ = ((2 * n : ℕ) * (c + 1) + ((n : ℝ) + 2)) * s := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right _ _) hs

set_option maxHeartbeats 2200000 in
/-- The quotient refinements assemble over every dimension of a finite
cubical complex. Adjacent coarse face anchors need only be close in the
flat metric. The resulting labeling fixes the zero-dimensional faces and
has quantitative mass-jump, perimeter, and flat-distance bounds. -/
theorem exists_quotient_cubical_discretization
    {ι X : Type*} [DecidableEq ι] [TopologicalSpace X] [CompactSpace X]
    {M : ℤ} (hM : 8 ≤ M) {r : ℝ} (hr : 0 < r)
    (hSize : 2 * ((torusCutCoverCenters basis hr).card : ℤ) + 2 ≤ M)
    (a : X → A.QuotientFinitePerimeterFilling)
    (V : X → VectorMeasure (Torus basis) Plane) [∀ x, IsFiniteMeasure (V x).variation]
    (B θ ε : ℝ≥0) (hε : 0 < ε) (n : ℕ) :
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
    (∀ x q, (V x).variation (π ⁻¹' ball (π q) r) ≤ (θ : ℝ≥0∞)) →
    ∀ {τ : ℝ}, 0 < τ → ∃ κ > 0, ∀ (K : UnitGridComplex ι) (p : UnitGridFace ι → X),
      (∀ f ∈ K.faces, ∀ i ∈ f.active, ∀ upper : Bool,
        dist (A.quotientMassClass (a (p (f.fixCoordinate i upper)))).val
          (A.quotientMassClass (a (p f))).val < κ) →
      ∃ F : (ι → ℤ) → Y,
        (∀ f ∈ K.faces, f.active.card = 0 → ∀ z ∈ f.scaledVertices (M ^ n),
          F z = A.quotientMassClass (a (p f))) ∧
        (∀ f ∈ K.faces, f.active.card ≤ n → ∀ z ∈ f.scaledVertices (M ^ n),
          dist (F z).val (A.quotientMassClass (a (p f))).val ≤ τ ∧
          A.HasQuotientBoundaryBounds r ((B + n * ε : ℝ≥0) : ℝ≥0∞)
            (cubicalLocalVariationBound θ ε n : ℝ≥0∞) (F z)) ∧
        ∀ f ∈ K.faces, f.active.card ≤ n → ∀ z ∈ f.scaledVertices (M ^ n),
          ∀ w ∈ f.scaledVertices (M ^ n), latticeAdjacent z w →
            dist (F z) (F w) ≤ cubicalMassJumpBound m θ ε n := by
  classical
  let _ := A.torusMulAction
  let _ := A.orbitMetric
  let _ := quotientIndicatorMassMetric (G := G) (basis := basis)
  let _ := quotientLiftedIndicatorFlatMetric (G := G) (basis := basis)
  intro π m Y ha hV hB hθ
  have hMP : 0 < M := by omega
  have hεR : 0 < (ε : ℝ) := hε
  induction n with
  | zero =>
    intro τ hτ
    refine ⟨1, zero_lt_one, fun K p _ => ?_⟩
    let F (z : ι → ℤ) : Y := if h : ∃ f ∈ K.faces, f.active.card = 0 ∧ z ∈ f.scaledVertices 1
      then A.quotientMassClass (a (p h.choose))
      else A.quotientMassClass A.emptyQuotientFinitePerimeterFilling
    have hVertex (f : UnitGridFace ι) (hf : f ∈ K.faces) (hd : f.active.card = 0)
        (z : ι → ℤ) (hz : z ∈ f.scaledVertices 1) : F z = A.quotientMassClass (a (p f)) := by
      have h : ∃ f ∈ K.faces, f.active.card = 0 ∧ z ∈ f.scaledVertices 1 := ⟨f, hf, hd, hz⟩
      have hEq : h.choose = f := by
        by_contra hn
        obtain ⟨_, i, hi, _⟩ := f.inter_scaledVertices_subset_scaledBoundary_of_card_le
          (L := 1) zero_lt_one (fun hEq => hn hEq.symm)
          (h.choose_spec.2.1.trans_le (Nat.zero_le _)) ⟨hz, h.choose_spec.2.2⟩
        simp [Finset.card_eq_zero.mp hd] at hi
      simp only [F, dite_eq_left h, hEq]
    simp only [pow_zero]
    refine ⟨F, hVertex, ?_, ?_⟩
    · intro f hf hd z hz
      rw [hVertex f hf (Nat.eq_zero_of_le_zero hd) z hz, dist_self]
      refine ⟨hτ.le, a (p f), rfl, V (p f), inferInstance, hV (p f), ?_, ?_⟩
      · simpa using hB (p f)
      · simpa [cubicalLocalVariationBound] using hθ (p f)
    · intro f hf hd z hz w hw _
      rw [hVertex f hf (Nat.eq_zero_of_le_zero hd) z hz,
        hVertex f hf (Nat.eq_zero_of_le_zero hd) w hw, dist_self]
      exact le_rfl
  | succ n ih =>
    intro τ hτ
    let L : ℤ := M ^ n
    have hL : 0 < L := pow_pos hMP _
    have hL₁ : 1 ≤ L := by omega
    have hSize' : 2 * ((torusCutCoverCenters basis hr).card : ℤ) + 2 ≤ M * L :=
      hSize.trans (by simpa using mul_le_mul_of_nonneg_left hL₁ hMP.le)
    let Bn : ℝ≥0 := B + n * ε
    let ηn := cubicalLocalVariationBound θ ε n
    obtain ⟨ρ, hρ, hLayer⟩ := A.exists_quotient_cubical_layer_refinement
      (ι := ι) n hL hM hr hεR hτ hSize' a V Bn ηn θ ha hV hθ
    let τ' := min τ (ρ / 3)
    have hτ' : 0 < τ' := lt_min hτ (by positivity)
    obtain ⟨κ, hκ, hPrev⟩ := ih hτ'
    refine ⟨min κ (ρ / 3), lt_min hκ (by positivity), fun K p hp => ?_⟩
    obtain ⟨b, hbVertex, hbAll, hbFine⟩ := hPrev K p fun f hf i hi upper =>
      (hp f hf i hi upper).trans_le (min_le_left _ _)
    have hBoundary (f : UnitGridFace ι) (hf : f ∈ K.faces) (hd : f.active.card = n + 1)
        (z : ι → ℤ) (hz : z ∈ f.scaledBoundary L) :
        dist (b z).val (A.quotientMassClass (a (p f))).val < ρ := by
      rw [f.scaledBoundary_eq_iUnion_fixCoordinate hL] at hz
      obtain ⟨i, hi⟩ := mem_iUnion.mp hz
      obtain ⟨hi', hi''⟩ := mem_iUnion.mp hi
      obtain ⟨upper, hChild⟩ := mem_iUnion.mp hi''
      let child := f.fixCoordinate i upper
      have hd' : child.active.card ≤ n := by
        change (f.active.erase i).card ≤ n
        rw [Finset.card_erase_of_mem hi', hd]
        omega
      have h₁ := (hbAll child (K.fix_mem hf hi' upper) hd' z hChild).1.trans (min_le_right _ _)
      have h₂ := (hp f hf i hi' upper).trans_le (min_le_right _ _)
      exact (dist_triangle _ (A.quotientMassClass (a (p child))).val _).trans_lt (by linarith)
    obtain ⟨F, hPrior, hFlat, hBounds, hFine⟩ := hLayer K p b
      (fun f hf hd z hz => (hbAll f hf hd z hz).2) hBoundary
      (cubicalMassJumpBound_nonneg m θ ε n) hbFine
    have hMassEq : ENNReal.ofReal ((Bn : ℝ) + (ε : ℝ)) = ((B + (n + 1 : ℕ) * ε : ℝ≥0) : ℝ≥0∞) := by
      calc
        _ = ENNReal.ofReal ((B + (n + 1 : ℕ) * ε : ℝ≥0) : ℝ) := by
          congr 1
          simp only [Bn, NNReal.coe_add, NNReal.coe_mul, NNReal.coe_natCast, NNReal.coe_one,
            Nat.cast_add, Nat.cast_one]
          ring
        _ = _ := ENNReal.ofReal_coe_nnreal
    have hLocalEq : (ηn : ℝ≥0∞) + (θ : ℝ≥0∞) + ENNReal.ofReal (ε : ℝ) =
        (cubicalLocalVariationBound θ ε (n + 1) : ℝ≥0∞) := by
      rw [ENNReal.ofReal_coe_nnreal, ← ENNReal.coe_add, ← ENNReal.coe_add]
      congr 1
      simp only [ηn, cubicalLocalVariationBound, Nat.cast_add, Nat.cast_one]
      ring
    rw [pow_succ']
    refine ⟨F, ?_, ?_, hFine⟩
    · intro f hf hd z hz
      have hd' : f.active.card ≤ n := hd.trans_le (Nat.zero_le n)
      exact (hPrior f hf hd' z hz).trans
        (hbVertex f hf hd _ (f.parent_mem_scaledVertices hMP hz))
    · intro f hf hd z hz
      constructor
      · by_cases h : f.active.card ≤ n
        · rw [hPrior f hf h z hz]
          exact (hbAll f hf h _ (f.parent_mem_scaledVertices hMP hz)).1.trans (min_le_left _ _)
        · exact hFlat f hf (by omega) z hz
      · rw [← hMassEq, ← hLocalEq]
        exact hBounds f hf hd z hz

set_option maxHeartbeats 2200000 in
/-- Uniform absence of concentration gives arbitrarily mass-fine vertex
data with the original normalized perimeter bound up to any tolerance. -/
theorem exists_arbitrarily_fine_quotient_cubical_discretization
    {ι X : Type*} [DecidableEq ι] [TopologicalSpace X] [CompactSpace X]
    (a : X → A.QuotientFinitePerimeterFilling)
    (V : X → VectorMeasure (Torus basis) Plane) [∀ x, IsFiniteMeasure (V x).variation]
    (B : ℝ≥0) (n : ℕ) {τ d : ℝ} (hτ : 0 < τ) (hd : 0 < d) :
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
    ∃ L : ℤ, 0 < L ∧ ∃ κ > 0, ∀ (K : UnitGridComplex ι) (p : UnitGridFace ι → X),
      (∀ f ∈ K.faces, ∀ i ∈ f.active, ∀ upper : Bool,
        dist (A.quotientMassClass (a (p (f.fixCoordinate i upper)))).val
          (A.quotientMassClass (a (p f))).val < κ) →
      ∃ F : (ι → ℤ) → Y,
        (∀ f ∈ K.faces, f.active.card = 0 → ∀ z ∈ f.scaledVertices L,
          F z = A.quotientMassClass (a (p f))) ∧
        (∀ f ∈ K.faces, f.active.card ≤ n → ∀ z ∈ f.scaledVertices L,
          dist (F z).val (A.quotientMassClass (a (p f))).val ≤ τ ∧
          quotientMassPerimeter (F z) ≤ (B : ℝ) / m + τ) ∧
        ∀ f ∈ K.faces, f.active.card ≤ n → ∀ z ∈ f.scaledVertices L,
          ∀ w ∈ f.scaledVertices L, latticeAdjacent z w → dist (F z) (F w) ≤ d := by
  let _ := A.torusMulAction
  let _ := A.orbitMetric
  let _ := quotientIndicatorMassMetric (G := G) (basis := basis)
  let _ := quotientLiftedIndicatorFlatMetric (G := G) (basis := basis)
  intro π m Y ha hV hB hConc
  have hm : 1 ≤ m := by
    have hcard : 1 ≤ Nat.card G := Nat.succ_le_of_lt Nat.card_pos
    change (1 : ℝ) ≤ (Nat.card G : ℝ)
    exact_mod_cast hcard
  let c := cubicalMassJumpFactor n
  have hc : 0 ≤ c := cubicalMassJumpFactor_nonneg n
  let s := min (d / (2 * (c + 1))) (τ / ((n : ℝ) + 1))
  have hs : 0 < s := lt_min (div_pos hd (by positivity)) (div_pos hτ (by positivity))
  let ε := s.toNNReal
  have he : (ε : ℝ) = s := Real.coe_toNNReal _ hs.le
  have hε : 0 < ε := by exact_mod_cast (he.symm ▸ hs : 0 < (ε : ℝ))
  obtain ⟨r, hr, hLocal⟩ := hConc (ε : ℝ) (he.symm ▸ hs)
  simp only [ENNReal.ofReal_coe_nnreal] at hLocal
  let M : ℤ := max 8 (2 * ((torusCutCoverCenters basis hr).card : ℤ) + 2)
  have hM : 8 ≤ M := le_max_left _ _
  obtain ⟨κ, hκ, hDiscrete⟩ := A.exists_quotient_cubical_discretization (ι := ι)
    hM hr (le_max_right _ _) a V B ε ε hε n ha hV hB hLocal hτ
  refine ⟨M ^ n, pow_pos (by omega) _, κ, hκ, fun K p hp => ?_⟩
  obtain ⟨F, hVertex, hBounds, hFine⟩ := hDiscrete K p hp
  have hτBudget : (n : ℝ) * (ε : ℝ) ≤ τ := by
    have h := (le_div_iff₀ (by positivity : 0 < (n : ℝ) + 1)).mp (min_le_right
      (d / (2 * (c + 1))) (τ / ((n : ℝ) + 1)))
    rw [he]
    linarith only [h, hs]
  have hPerimeter : ((B + n * ε : ℝ≥0) : ℝ) / m ≤ (B : ℝ) / m + τ := by
    simp only [NNReal.coe_add, NNReal.coe_mul, NNReal.coe_natCast, add_div]
    exact add_le_add le_rfl
      ((div_le_self (mul_nonneg (Nat.cast_nonneg _) ε.coe_nonneg) hm).trans hτBudget)
  have hFineBudget : cubicalMassJumpBound m ε ε n ≤ d := by
    apply (cubicalMassJumpBound_le m hm ε ε n).trans
    have h := (le_div_iff₀ (by positivity : 0 < 2 * (c + 1))).mp (min_le_left
      (d / (2 * (c + 1))) (τ / ((n : ℝ) + 1)))
    change c * ((ε : ℝ) + (ε : ℝ)) ≤ d
    rw [he]
    linarith only [h, hs]
  refine ⟨F, hVertex, ?_, ?_⟩
  · intro f hf hdim z hz
    obtain ⟨hFlat, hMass⟩ := hBounds f hf hdim z hz
    exact ⟨hFlat, (A.quotientMassPerimeter_le_of_hasQuotientBoundaryBounds _ hMass).trans hPerimeter⟩
  · intro f hf hdim z hz w hw hzw
    exact (hFine f hf hdim z hz w hw hzw).trans hFineBudget

end MinMax.FlatTorus.AffineTorusAction
