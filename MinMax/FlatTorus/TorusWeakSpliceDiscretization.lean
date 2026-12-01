import MinMax.FlatTorus.TorusInvariantNullCutPartition
import MinMax.FlatTorus.TorusSpliceVariationBounds
import MinMax.FlatTorus.TorusVariationWeakLimits
import MinMax.VolumeSpectrum.FiniteMeasureContinuitySets

/-!
# Simultaneous finite splicing at a weak variation limit

Use one invariant partition for a rapidly converging subsequence. Weak
continuity on its null-frontier cells gives the regional perimeter
comparisons for simultaneous splicing to the anchor.
-/

namespace MinMax.FlatTorus.AffineTorusAction

open Filter MeasureTheory Metric Set Topology
open scoped ENNReal NNReal BigOperators

variable {G : Type*} [Group G] [Finite G] {basis : LatticeBasis} (A : AffineTorusAction G basis)

set_option maxHeartbeats 2200000 in
/-- A finite family of bounded-perimeter invariant fillings converging
in `L¹` to a common invariant anchor admits simultaneous splice stages
along a subsequence. The stages preserve the local variation bounds up
to the anchor's variation and the prescribed error. -/
theorem exists_simultaneous_splice_stages_of_l1_tendsto_at_centers
    {J : Type*} [Fintype J]
    (f₀ : ℕ → J → IndicatorFilling (latticeArea basis)) (a : IndicatorFilling (latticeArea basis))
    (U₀ : ℕ → J → VectorMeasure (Torus basis) Plane) (V : VectorMeasure (Torus basis) Plane)
    [∀ n j, IsFiniteMeasure (U₀ n j).variation] [IsFiniteMeasure V.variation]
    (hNear₀ : ∀ j, Tendsto (fun n => ‖(f₀ n j).val - a.val‖) atTop (𝓝 0))
    (hU₀ : ∀ n j (ω : SmoothTorusOneForm basis), areaDensityBoundary ω.val ω.property (f₀ n j).val =
      vectorMeasureOneFormEval (U₀ n j) ω.val)
    (hV : ∀ ω : SmoothTorusOneForm basis, areaDensityBoundary ω.val ω.property a.val =
      vectorMeasureOneFormEval V ω.val) {B : ℝ≥0}
    (hMass : ∀ n j, (U₀ n j).variation univ ≤ (B : ℝ≥0∞)) {r ε η : ℝ}
    (hr : 0 < r) (hε : 0 < ε) :
    letI := A.torusMulAction
    letI := A.orbitMetric
    let π := torusOrbitProjection G basis
    let N := (torusCutCoverCenters basis hr).card
    (∀ n j (g : G), ∀ᵐ x ∂latticeArea basis, (f₀ n j).val (g⁻¹ • x) = (f₀ n j).val x) →
    (∀ g : G, ∀ᵐ x ∂latticeArea basis, a.val (g⁻¹ • x) = a.val x) →
    (∀ n j x, (U₀ n j).variation.real (π ⁻¹' ball (π x) r) +
      V.variation.real (π ⁻¹' ball (π x) r) ≤ η) →
    ∃ k : ℕ → ℕ, StrictMono k ∧
      ∃ p : ℕ → Finset (Fin N) → J → IndicatorFilling (latticeArea basis),
        (∀ n j, p n ∅ j = f₀ (k n) j ∧ p n Finset.univ j = a) ∧
        (∀ n T j (g : G), ∀ᵐ x ∂latticeArea basis, (p n T j).val (g⁻¹ • x) = (p n T j).val x) ∧
        (∀ n T j, torusAreaDensityPerimeter (p n T j).val ≤
          ENNReal.ofReal ((U₀ (k n) j).variation.real univ + ε)) ∧
        (∀ n T i, i ∉ T → ∀ j, torusFillingMassCost (p n T j) (p n (insert i T) j) ≤
          ENNReal.ofReal (η + ε)) ∧
        (∀ n T j l, torusFillingMassCost (p n T j) (p n T l) ≤
          ENNReal.ofReal ((torusFillingMassCost (f₀ (k n) j) (f₀ (k n) l)).toReal + ε)) ∧
        (∀ n T j, ‖(p n T j).val - a.val‖ ≤ ‖(f₀ (k n) j).val - a.val‖) ∧
        ∀ n T j, ∃ W : VectorMeasure (Torus basis) Plane, IsFiniteMeasure W.variation ∧
          (∀ ω : SmoothTorusOneForm basis, areaDensityBoundary ω.val ω.property (p n T j).val =
            vectorMeasureOneFormEval W ω.val) ∧
          ∀ E, W.variation E ≤ (U₀ (k n) j).variation E + V.variation E + ENNReal.ofReal ε := by
  classical
  let _ := A.torusMulAction
  let _ := A.orbitMetric
  intro π N hfInv₀ haInv hLocal₀
  have hN : 0 < N := torusCutCoverCenters_card_pos basis hr
  obtain ⟨ν, s, hs, hWeak⟩ := exists_subseq_torusVectorMeasure_variations_weak_finite
    (fun j n => U₀ n j) (fun j n => hMass n j)
  let f (n : ℕ) (j : J) := f₀ (s n) j
  let U (n : ℕ) (j : J) := U₀ (s n) j
  let _ (n : ℕ) (j : J) : IsFiniteMeasure (U n j).variation :=
    inferInstanceAs (IsFiniteMeasure (U₀ (s n) j).variation)
  have hNear (j : J) : Tendsto (fun n => ‖(f n j).val - a.val‖) atTop (𝓝 0) :=
    (hNear₀ j).comp hs.tendsto_atTop
  have hU (n : ℕ) (j : J) (ω : SmoothTorusOneForm basis) :
      areaDensityBoundary ω.val ω.property (f n j).val = vectorMeasureOneFormEval (U n j) ω.val :=
    hU₀ (s n) j ω
  have hDom (j : J) : V.variation ≤ (ν j : Measure (Torus basis)) := by
    refine torusVectorMeasure_variation_le_weak_limit_of_smooth_tests
      (fun n => U n j) V (ν j)
      (fun n => ENNReal.toReal_mono ENNReal.coe_ne_top (hMass (s n) j)) (hWeak j) ?_
    intro ω hω
    have hF : Tendsto (fun n => (f n j).val) atTop (𝓝 a.val) :=
      tendsto_iff_norm_sub_tendsto_zero.mpr (hNear j)
    have hEval := ((areaDensityBoundary ω hω).continuous.tendsto a.val).comp hF
    change Tendsto (fun n => areaDensityBoundary ω hω (f n j).val) atTop
      (𝓝 (areaDensityBoundary ω hω a.val)) at hEval
    simpa only [hU _ _ (⟨ω, hω⟩ : SmoothTorusOneForm basis),
      hV (⟨ω, hω⟩ : SmoothTorusOneForm basis)] using hEval
  let K := (ℕ × J) ⊕ (J ⊕ Unit)
  let μ : K → Measure (Torus basis) :=
    Sum.elim (fun z => (U z.1 z.2).variation) (Sum.elim (fun j => (ν j : Measure (Torus basis))) fun _ => V.variation)
  let _ (i : K) : IsFiniteMeasure (μ i) := by
    rcases i with z | j | _
    · exact inferInstanceAs (IsFiniteMeasure (U z.1 z.2).variation)
    · exact inferInstanceAs (IsFiniteMeasure (ν j : Measure (Torus basis)))
    · exact inferInstanceAs (IsFiniteMeasure V.variation)
  obtain ⟨k₀, hk₀, o, S, C, hS, hSep, hCover, hNull, hCut⟩ :=
    A.exists_common_invariant_torusCutPartition_of_l1_at_centers μ f a hNear hr
  let D (i : Fin N) := ε / (2 * (N : ℝ))
  have hNR : 0 < (N : ℝ) := by exact_mod_cast hN
  have hD (i : Fin N) : 0 < D i := div_pos hε (by positivity)
  have hDSum : ∑ i : Fin N, D i = ε / 2 := by
    simp only [D, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp
  let E (n : ℕ) := 2 * ∑ i : Fin N, ((1 / 2 : ℝ) ^ n) * C i
  have hELim : Tendsto E atTop (𝓝 0) := by
    have hPow : Tendsto (fun n : ℕ => (1 / 2 : ℝ) ^ n) atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
    simpa only [E, ← Finset.mul_sum, ← mul_assoc, mul_zero, zero_mul] using
      ((tendsto_const_nhds (x := (2 : ℝ))).mul hPow).mul
        (tendsto_const_nhds (x := ∑ i : Fin N, C i))
  have hEEventually : ∀ᶠ n in atTop, E n < ε / 2 :=
    hELim.eventually (Iio_mem_nhds (half_pos hε))
  have hRegEventually (i : Fin N) (j : J) :
      ∀ᶠ n in atTop, V.variation.real (S i) ≤ (U (k₀ n) j).variation.real (S i) + D i := by
    have hFront : (ν j : Measure (Torus basis)) (frontier (S i)) = 0 := by
      have h := hNull {i} (Sum.inr (Sum.inl j))
      change (ν j : Measure (Torus basis)) (frontier (⋃ i' ∈ ({i} : Finset (Fin N)), S i')) = 0 at h
      simpa only [Finset.mem_singleton, iUnion_iUnion_eq_left] using h
    have hFront' : ν j (frontier (S i)) = 0 := by
      change ((ν j : Measure (Torus basis)) (frontier (S i))).toNNReal = 0
      rw [hFront, ENNReal.toNNReal_zero]
    have hConv := tendsto_finiteMeasure_apply_of_null_frontier ((hWeak j).comp hk₀.tendsto_atTop) hFront'
    have hReal : Tendsto (fun n => (U (k₀ n) j).variation.real (S i)) atTop
        (𝓝 ((ν j : Measure (Torus basis)).real (S i))) :=
      (NNReal.continuous_coe.tendsto _).comp hConv
    have hLe : V.variation.real (S i) ≤ (ν j : Measure (Torus basis)).real (S i) :=
      ENNReal.toReal_mono (measure_ne_top _ _) (Measure.le_iff'.mp (hDom j) _)
    have hLt : V.variation.real (S i) - D i < (ν j : Measure (Torus basis)).real (S i) := by
      linarith only [hLe, hD i]
    exact (hReal.eventually (Ioi_mem_nhds hLt)).mono (fun _ hn => by
      linarith only [hn])
  have hReg : ∀ᶠ n in atTop, ∀ i j, V.variation.real (S i) ≤ (U (k₀ n) j).variation.real (S i) + D i :=
    eventually_all.mpr (fun i => eventually_all.mpr (fun j => hRegEventually i j))
  obtain ⟨n₀, hn₀⟩ := eventually_atTop.mp (hEEventually.and hReg)
  let k (n : ℕ) := k₀ (n + n₀)
  have hk : StrictMono k := fun _ _ h => hk₀ (Nat.add_lt_add_right h n₀)
  let c (n : ℕ) (i : Fin N) := ((1 / 2 : ℝ) ^ (n + n₀)) * C i
  have hc (n : ℕ) (i : Fin N) : 0 ≤ c n i := mul_nonneg (by positivity) (hS i).2.2.1
  have hError (n : ℕ) : 2 * ∑ i, c n i < ε / 2 := (hn₀ (n + n₀) (Nat.le_add_left _ _)).1
  have hStages (n : ℕ) := exists_torusSimultaneousSpliceStages S (fun i => (hS i).1) hSep hCover
    (f (k n)) a (U (k n)) V (hU (k n)) hV (c n) D (hc n) (fun i => (hD i).le)
    (hCut (n + n₀))
    (fun i j => (add_le_add (measureReal_mono (hS i).2.1 (measure_ne_top _ _))
      (measureReal_mono (hS i).2.1 (measure_ne_top _ _))).trans (hLocal₀ (s (k n)) j (o i)))
    (hn₀ (n + n₀) (Nat.le_add_left _ _)).2
  choose p hEnd hVal hPer hVert hHorz hNorm using hStages
  refine ⟨s ∘ k, hs.comp hk, p, hEnd, ?_, ?_, ?_, ?_, hNorm, ?_⟩
  · intro n T j g
    have hInv (x : Torus basis) : g⁻¹ • x ∈ ⋃ i ∈ T, S i ↔ x ∈ ⋃ i ∈ T, S i := by
      simp only [mem_iUnion]
      exact exists_congr fun i => exists_congr fun _ => (hS i).2.2.2 g⁻¹ x
    rw [hVal]
    exact ae_densitySplice_comp_eq _ _ _ _ _ (A.measurePreserving_flatArea_torusMulAction g⁻¹).quasiMeasurePreserving
      hInv (hfInv₀ (s (k n)) j g) (haInv g)
  · intro n T j
    change torusAreaDensityPerimeter (p n T j).val ≤ ENNReal.ofReal ((U (k n) j).variation.real univ + ε)
    exact (hPer n T j).trans (ENNReal.ofReal_le_ofReal (by rw [hDSum]; linarith only [hError n]))
  · intro n T i hi j
    exact (hVert n T i hi j).trans (ENNReal.ofReal_le_ofReal (by linarith only [hError n, hε]))
  · intro n T j l
    change torusFillingMassCost (p n T j) (p n T l) ≤
      ENNReal.ofReal ((torusFillingMassCost (f (k n) j) (f (k n) l)).toReal + ε)
    exact (hHorz n T j l).trans (ENNReal.ofReal_le_ofReal (by linarith only [hError n, hε]))
  · intro n T j
    let w := torusFillingFamilyMismatch (f (k n)) a
    have hw : Integrable w (latticeArea basis) := integrable_torusFillingFamilyMismatch _ _
    have hCutT := HasTorusSpliceCutoffs.finset_union T S (c n) hw (torusFillingFamilyMismatch_nonneg _ _)
      (fun i _ => hCut (n + n₀) i)
    have hInt : Integrable (fun x => |a.val x - (f (k n) j).val x|) (latticeArea basis) :=
      ((L1.integrable_coeFn a.val).sub (L1.integrable_coeFn (f (k n) j).val)).abs
    have hCutT' := hCutT.mono_weight hInt hw (Eventually.of_forall (abs_sub_torusFilling_le_familyMismatch _ _ j))
    obtain ⟨W, hWfin, hW, _, hWV⟩ := exists_torusBoundary_splice_with_local_variation_bound
      (f (k n) j).val a.val (U (k n) j) V (hU (k n) j) hV _
      (MeasurableSet.biUnion T.countable_toSet fun i _ => (hS i).1)
      (Finset.sum_nonneg fun i _ => hc n i) hCutT'
      (hNull T (Sum.inl (k n, j))) (hNull T (Sum.inr (Sum.inr ())))
    refine ⟨W, hWfin, fun ω => by rw [hVal]; exact hW ω, fun E => (hWV E).trans ?_⟩
    have hSum := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ T) (fun i _ _ => hc n i)
    exact add_le_add le_rfl (ENNReal.ofReal_le_ofReal (by linarith only [hSum, hError n, hε]))

/-- Simultaneous splice stages along a subsequence of families tending
in `L¹` to a common invariant anchor. -/
theorem exists_simultaneous_splice_stages_of_l1_tendsto
    {J : Type*} [Fintype J]
    (f₀ : ℕ → J → IndicatorFilling (latticeArea basis)) (a : IndicatorFilling (latticeArea basis))
    (U₀ : ℕ → J → VectorMeasure (Torus basis) Plane) (V : VectorMeasure (Torus basis) Plane)
    [∀ n j, IsFiniteMeasure (U₀ n j).variation] [IsFiniteMeasure V.variation]
    (hNear₀ : ∀ j, Tendsto (fun n => ‖(f₀ n j).val - a.val‖) atTop (𝓝 0))
    (hU₀ : ∀ n j (ω : SmoothTorusOneForm basis), areaDensityBoundary ω.val ω.property (f₀ n j).val =
      vectorMeasureOneFormEval (U₀ n j) ω.val)
    (hV : ∀ ω : SmoothTorusOneForm basis, areaDensityBoundary ω.val ω.property a.val =
      vectorMeasureOneFormEval V ω.val) {B : ℝ≥0}
    (hMass : ∀ n j, (U₀ n j).variation univ ≤ (B : ℝ≥0∞)) {r ε η : ℝ}
    (hr : 0 < r) (hε : 0 < ε) :
    letI := A.torusMulAction
    letI := A.orbitMetric
    let π := torusOrbitProjection G basis
    (∀ n j (g : G), ∀ᵐ x ∂latticeArea basis, (f₀ n j).val (g⁻¹ • x) = (f₀ n j).val x) →
    (∀ g : G, ∀ᵐ x ∂latticeArea basis, a.val (g⁻¹ • x) = a.val x) →
    (∀ n j x, (U₀ n j).variation.real (π ⁻¹' ball (π x) r) +
      V.variation.real (π ⁻¹' ball (π x) r) ≤ η) →
    ∃ k : ℕ → ℕ, StrictMono k ∧ ∃ N > 0,
      ∃ p : ℕ → Finset (Fin N) → J → IndicatorFilling (latticeArea basis),
        (∀ n j, p n ∅ j = f₀ (k n) j ∧ p n Finset.univ j = a) ∧
        (∀ n T j (g : G), ∀ᵐ x ∂latticeArea basis, (p n T j).val (g⁻¹ • x) = (p n T j).val x) ∧
        (∀ n T j, torusAreaDensityPerimeter (p n T j).val ≤
          ENNReal.ofReal ((U₀ (k n) j).variation.real univ + ε)) ∧
        (∀ n T i, i ∉ T → ∀ j, torusFillingMassCost (p n T j) (p n (insert i T) j) ≤
          ENNReal.ofReal (η + ε)) ∧
        (∀ n T j l, torusFillingMassCost (p n T j) (p n T l) ≤
          ENNReal.ofReal ((torusFillingMassCost (f₀ (k n) j) (f₀ (k n) l)).toReal + ε)) ∧
        (∀ n T j, ‖(p n T j).val - a.val‖ ≤ ‖(f₀ (k n) j).val - a.val‖) ∧
        ∀ n T j, ∃ W : VectorMeasure (Torus basis) Plane, IsFiniteMeasure W.variation ∧
          (∀ ω : SmoothTorusOneForm basis, areaDensityBoundary ω.val ω.property (p n T j).val =
            vectorMeasureOneFormEval W ω.val) ∧
          ∀ E, W.variation E ≤ (U₀ (k n) j).variation E + V.variation E + ENNReal.ofReal ε := by
  let _ := A.torusMulAction
  let _ := A.orbitMetric
  intro π hf ha hLocal
  obtain ⟨k, hk, p, hStage⟩ := A.exists_simultaneous_splice_stages_of_l1_tendsto_at_centers
    f₀ a U₀ V hNear₀ hU₀ hV hMass hr hε hf ha hLocal
  exact ⟨k, hk, _, torusCutCoverCenters_card_pos basis hr, p, hStage⟩

end MinMax.FlatTorus.AffineTorusAction
