import MinMax.FlatTorus.TorusWeakSpliceDiscretization

/-!
# Uniform simultaneous splicing near a fixed anchor

For a fixed number of labels, a common flat neighborhood of the anchor
admits finite splice paths with a uniform bound on the number of steps.
-/

namespace MinMax.FlatTorus.AffineTorusAction

open Filter MeasureTheory Metric Set Topology
open scoped ENNReal NNReal

variable {G : Type*} [Group G] [Finite G] {basis : LatticeBasis} (A : AffineTorusAction G basis)

/-- Simultaneous stages with a terminal anchor and estimates on each
individual slice, each vertical jump, and each horizontal pair. -/
structure TorusSpliceStages {J : Type*}
    (f : J → IndicatorFilling (latticeArea basis))
    (a : IndicatorFilling (latticeArea basis))
    (U : J → VectorMeasure (Torus basis) Plane) (V : VectorMeasure (Torus basis) Plane)
    (N : ℕ) (ε η : ℝ) where
  stage : ℕ → J → IndicatorFilling (latticeArea basis)
  start (j) : stage 0 j = f j
  finish (n j) : N ≤ n → stage n j = a
  invariant (n j) : letI := A.torusMulAction
    ∀ g : G, ∀ᵐ x ∂latticeArea basis, (stage n j).val (g⁻¹ • x) = (stage n j).val x
  perimeter (n j) : torusAreaDensityPerimeter (stage n j).val ≤
    ENNReal.ofReal ((U j).variation.real univ + ε)
  vertical (n j) : n < N → torusFillingMassCost (stage n j) (stage (n + 1) j) ≤
    ENNReal.ofReal (η + ε)
  horizontal (n j k) : torusFillingMassCost (stage n j) (stage n k) ≤
    ENNReal.ofReal ((torusFillingMassCost (f j) (f k)).toReal + ε)
  near (n j) : ‖(stage n j).val - a.val‖ ≤ ‖(f j).val - a.val‖
  local_variation (n j) : ∃ W : VectorMeasure (Torus basis) Plane, IsFiniteMeasure W.variation ∧
    (∀ ω : SmoothTorusOneForm basis, areaDensityBoundary ω.val ω.property (stage n j).val =
      vectorMeasureOneFormEval W ω.val) ∧
    ∀ E, W.variation E ≤ (U j).variation E + V.variation E + ENNReal.ofReal ε

/-- At a fixed scale of local variation, a finite invariant family in a
sufficiently small `L¹` neighborhood of the anchor admits simultaneous
splicing with a uniform bound on the number of stages. -/
theorem exists_uniform_torusSpliceStages_at_centers_near_anchor
    {J : Type*} [Fintype J] (a : IndicatorFilling (latticeArea basis))
    (V : VectorMeasure (Torus basis) Plane) [IsFiniteMeasure V.variation]
    (hV : ∀ ω : SmoothTorusOneForm basis, areaDensityBoundary ω.val ω.property a.val =
      vectorMeasureOneFormEval V ω.val) (B : ℝ≥0) {r ε η : ℝ} (hr : 0 < r) (hε : 0 < ε) :
    letI := A.torusMulAction
    letI := A.orbitMetric
    let π := torusOrbitProjection G basis
    let N := (torusCutCoverCenters basis hr).card
    (∀ g : G, ∀ᵐ x ∂latticeArea basis, a.val (g⁻¹ • x) = a.val x) →
    ∃ ρ > 0,
    ∀ (f : J → IndicatorFilling (latticeArea basis)) (U : J → VectorMeasure (Torus basis) Plane)
      [∀ j, IsFiniteMeasure (U j).variation],
      (∀ j (ω : SmoothTorusOneForm basis), areaDensityBoundary ω.val ω.property (f j).val =
        vectorMeasureOneFormEval (U j) ω.val) →
      (∀ j (g : G), ∀ᵐ x ∂latticeArea basis, (f j).val (g⁻¹ • x) = (f j).val x) →
      (∀ j, (U j).variation univ ≤ (B : ℝ≥0∞)) →
      (∀ j x, (U j).variation.real (π ⁻¹' ball (π x) r) +
        V.variation.real (π ⁻¹' ball (π x) r) ≤ η) →
      (∀ j, ‖(f j).val - a.val‖ < ρ) →
      Nonempty (A.TorusSpliceStages f a U V N ε η) := by
  classical
  let _ := A.torusMulAction
  let _ := A.orbitMetric
  intro π N ha
  by_contra! hFailure
  have hBad (n : ℕ) := hFailure (1 / ((n : ℝ) + 1)) (by positivity)
  choose f U hFin hU hf hB hLocal hNear hFail using hBad
  let _ (n : ℕ) (j : J) : IsFiniteMeasure (U n j).variation := hFin n j
  have hρ : Tendsto (fun n : ℕ => (1 : ℝ) / ((n : ℝ) + 1)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  obtain ⟨k, _, p, hEnd, hInv, hPer, hVert, hHorz, hNorm, hVar⟩ :=
    A.exists_simultaneous_splice_stages_of_l1_tendsto_at_centers f a U V
      (fun j => squeeze_zero (fun _ => norm_nonneg _) (fun n => (hNear n j).le) hρ)
      hU hV hB hr hε hf ha hLocal
  let S (t : ℕ) : Finset (Fin N) := Finset.univ.filter fun i => i.val < t
  have hS0 : S 0 = ∅ := by ext i; simp [S]
  have hSN {t : ℕ} (ht : N ≤ t) : S t = Finset.univ := by
    ext i
    simpa [S] using i.isLt.trans_le ht
  have hSucc {t : ℕ} (ht : t < N) : S (t + 1) = insert (⟨t, ht⟩ : Fin N) (S t) := by
    ext i
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]
    omega
  have hNotMem {t : ℕ} (ht : t < N) : (⟨t, ht⟩ : Fin N) ∉ S t := by simp [S]
  exact (hFail (k 0)).false
    { stage := fun t j => p 0 (S t) j
      start := fun j => by rw [hS0, (hEnd 0 j).1]
      finish := fun t j ht => by rw [hSN ht, (hEnd 0 j).2]
      invariant := fun n j => hInv 0 (S n) j
      perimeter := fun n j => hPer 0 (S n) j
      vertical := fun t j ht => by
        rw [hSucc ht]
        exact hVert 0 (S t) _ (hNotMem ht) j
      horizontal := fun n j k => hHorz 0 (S n) j k
      near := fun n j => hNorm 0 (S n) j
      local_variation := fun n j => hVar 0 (S n) j }

/-- A uniform bound on the number of invariant splice stages near
one filling anchor. -/
theorem exists_uniform_torusSpliceStages_near_anchor
    {J : Type*} [Fintype J] (a : IndicatorFilling (latticeArea basis))
    (V : VectorMeasure (Torus basis) Plane) [IsFiniteMeasure V.variation]
    (hV : ∀ ω : SmoothTorusOneForm basis, areaDensityBoundary ω.val ω.property a.val =
      vectorMeasureOneFormEval V ω.val) (B : ℝ≥0) {r ε η : ℝ} (hr : 0 < r) (hε : 0 < ε) :
    letI := A.torusMulAction
    letI := A.orbitMetric
    let π := torusOrbitProjection G basis
    (∀ g : G, ∀ᵐ x ∂latticeArea basis, a.val (g⁻¹ • x) = a.val x) →
    ∃ ρ > 0, ∃ M > 0,
    ∀ (f : J → IndicatorFilling (latticeArea basis)) (U : J → VectorMeasure (Torus basis) Plane)
      [∀ j, IsFiniteMeasure (U j).variation],
      (∀ j (ω : SmoothTorusOneForm basis), areaDensityBoundary ω.val ω.property (f j).val =
        vectorMeasureOneFormEval (U j) ω.val) →
      (∀ j (g : G), ∀ᵐ x ∂latticeArea basis, (f j).val (g⁻¹ • x) = (f j).val x) →
      (∀ j, (U j).variation univ ≤ (B : ℝ≥0∞)) →
      (∀ j x, (U j).variation.real (π ⁻¹' ball (π x) r) +
        V.variation.real (π ⁻¹' ball (π x) r) ≤ η) →
      (∀ j, ‖(f j).val - a.val‖ < ρ) →
      ∃ N ≤ M, Nonempty (A.TorusSpliceStages f a U V N ε η) := by
  let _ := A.torusMulAction
  let _ := A.orbitMetric
  intro π ha
  obtain ⟨ρ, hρ, hStages⟩ := A.exists_uniform_torusSpliceStages_at_centers_near_anchor
    (J := J) a V hV B hr hε ha
  refine ⟨ρ, hρ, _, torusCutCoverCenters_card_pos basis hr, ?_⟩
  intro f U _ hU hf hb hLocal hNear
  exact ⟨_, le_rfl, hStages f U hU hf hb hLocal hNear⟩

end MinMax.FlatTorus.AffineTorusAction
