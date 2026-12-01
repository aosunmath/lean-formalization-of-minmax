import MinMax.FlatTorus.TorusInvariantCutCover
import MinMax.FlatTorus.TorusSimultaneousSplice
import MinMax.VolumeSpectrum.IntegrableWeightEnvelope
import Mathlib.Order.Disjointed

/-!
# Invariant cut partitions with null frontiers

Disjoint a finite invariant cut cover. Both the weighted trace estimates
and the zero-frontier property survive under the finite set operations.
-/

namespace MinMax.FlatTorus.AffineTorusAction

open Filter MeasureTheory Metric Set Topology

variable {G : Type*} [Group G] [Finite G] {basis : LatticeBasis} (A : AffineTorusAction G basis)

set_option maxHeartbeats 1300000 in
/-- For a nonnegative integrable weight, obtain a finite invariant
partition into small cut sets. Every partial union has null frontier
for all the given finite measures. -/
theorem exists_finite_invariant_torusCutPartition_null_frontiers_at_centers
    {J : Type*} [Countable J] (ν : J → Measure (Torus basis)) [∀ j, IsFiniteMeasure (ν j)]
    {r : ℝ} (hr : 0 < r) (w : Torus basis → ℝ) (hw : Integrable w (latticeArea basis))
    (hw₀ : ∀ x, 0 ≤ w x) {B : ℝ} (hB : 0 < B)
    (hMismatch : (∫ x, w x ∂latticeArea basis) < B / 2) :
    letI := A.torusMulAction
    letI := A.orbitMetric
    let π := torusOrbitProjection G basis
    let N := (torusCutCoverCenters basis hr).card
    ∃ (p : Fin N → Torus basis) (S : Fin N → Set (Torus basis)) (C : Fin N → ℝ),
      (∀ i, MeasurableSet (S i) ∧ S i ⊆ π ⁻¹' ball (π (p i)) r ∧ 0 ≤ C i ∧
        HasTorusSpliceCutoffs w (S i) (C i) ∧ (∀ (g : G) (x : Torus basis), g • x ∈ S i ↔ x ∈ S i)) ∧
      Pairwise (fun i k => Disjoint (S i) (S k)) ∧
      (⋃ i, S i) = univ ∧
      ∀ (T : Finset (Fin N)) (j : J), (ν j) (frontier (⋃ i ∈ T, S i)) = 0 := by
  classical
  let _ := A.torusMulAction
  let _ := A.orbitMetric
  let s := torusCutCoverCenters basis hr
  obtain ⟨C, hC, hCut⟩ := A.exists_finite_invariant_torusCutCover_null_frontiers_at_centers ν hr
  obtain ⟨Q, hQ, hCover⟩ := hCut w hw hw₀ B hB hMismatch
  let e := s.equivFin.symm
  let p (i : Fin s.card) := (e i).val
  let R (i : Fin s.card) := Q (p i)
  let S := disjointed R
  let c (i : Fin s.card) := C (p i) * B
  let d (i : Fin s.card) := c i + ∑ k ∈ Finset.Iio i, c k
  have hR (i : Fin s.card) := hQ (p i) (e i).property
  have hRM (i : Fin s.card) : MeasurableSet (R i) := (hR i).2.2.1
  have hRI (i : Fin s.card) (g : G) (x : Torus basis) : g • x ∈ R i ↔ x ∈ R i :=
    (hR i).2.2.2.2.1 g x
  have hc (i : Fin s.card) : 0 ≤ c i := mul_nonneg (hC (p i) (e i).property) hB.le
  have hEq (i : Fin s.card) : S i = R i \ (⋃ k ∈ Finset.Iio i, R k) := by
    change disjointed R i = _
    rw [disjointed_apply, Finset.sup_set_eq_biUnion]
  have hSubset (i : Fin s.card) : S i ⊆ R i := disjointed_subset R i
  have hRNull (i : Fin s.card) (j : J) : (ν j) (frontier (R i)) = 0 := (hR i).2.2.2.2.2 j
  have hSNull (i : Fin s.card) (j : J) : (ν j) (frontier (S i)) = 0 := by
    let T := ⋃ k ∈ Finset.Iio i, R k
    have hNull : (ν j) (frontier T) = 0 :=
      measure_mono_null ((Finset.Iio i).frontier_biUnion_subset R)
        ((measure_biUnion_null_iff (Finset.Iio i).countable_toSet).2 fun k _ => hRNull k j)
    rw [hEq i, Set.sdiff_eq]
    have hSub : frontier (R i ∩ Tᶜ) ⊆ frontier (R i) ∪ frontier T := by
      exact (frontier_inter_subset _ _).trans (union_subset_union inter_subset_left
        (by rw [← frontier_compl T]; exact inter_subset_right))
    exact measure_mono_null hSub (measure_union_null (hRNull i j) hNull)
  refine ⟨p, S, d, fun i => ?_, disjoint_disjointed R, ?_, fun T j => ?_⟩
  · let T := ⋃ k ∈ Finset.Iio i, R k
    have hTM : MeasurableSet T := MeasurableSet.biUnion (Finset.Iio i).countable_toSet fun k _ => hRM k
    have hTC : HasTorusSpliceCutoffs w T (∑ k ∈ Finset.Iio i, c k) :=
      HasTorusSpliceCutoffs.finset_union (Finset.Iio i) R c hw hw₀ fun k _ => (hR k).2.2.2.1
    refine ⟨by rw [hEq i]; exact (hRM i).diff hTM, (hSubset i).trans (hR i).2.1,
      add_nonneg (hc i) (Finset.sum_nonneg (fun k _ => hc k)), ?_, ?_⟩
    · rw [hEq i, Set.sdiff_eq]
      exact ((hR i).2.2.2.1).inter hw hw₀ hTC.compl
    · intro g x
      rw [hEq i]
      simp only [Set.mem_sdiff, mem_iUnion, hRI]
  · change (⋃ i, disjointed R i) = univ
    rw [iUnion_disjointed]
    apply eq_univ_of_forall
    intro y
    have h : y ∈ ⋃ x ∈ s, Q x := hCover ▸ mem_univ _
    obtain ⟨x, hx⟩ := mem_iUnion.mp h
    obtain ⟨hxs, hxy⟩ := mem_iUnion.mp hx
    obtain ⟨i, hi⟩ := e.surjective ⟨x, hxs⟩
    refine mem_iUnion.mpr ⟨i, ?_⟩
    change y ∈ Q (e i).val
    rw [hi]
    exact hxy
  · exact measure_mono_null (T.frontier_biUnion_subset S)
      ((measure_biUnion_null_iff T.countable_toSet).2 fun i _ => hSNull i j)

/-- Null-frontier invariant partitions at a prescribed radius. -/
theorem exists_finite_invariant_torusCutPartition_null_frontiers
    {J : Type*} [Countable J] (ν : J → Measure (Torus basis)) [∀ j, IsFiniteMeasure (ν j)]
    {r : ℝ} (hr : 0 < r) (w : Torus basis → ℝ) (hw : Integrable w (latticeArea basis))
    (hw₀ : ∀ x, 0 ≤ w x) {B : ℝ} (hB : 0 < B)
    (hMismatch : (∫ x, w x ∂latticeArea basis) < B / 2) :
    letI := A.torusMulAction
    letI := A.orbitMetric
    let π := torusOrbitProjection G basis
    ∃ N > 0, ∃ (p : Fin N → Torus basis) (S : Fin N → Set (Torus basis)) (C : Fin N → ℝ),
      (∀ i, MeasurableSet (S i) ∧ S i ⊆ π ⁻¹' ball (π (p i)) r ∧ 0 ≤ C i ∧
        HasTorusSpliceCutoffs w (S i) (C i) ∧ (∀ (g : G) (x : Torus basis), g • x ∈ S i ↔ x ∈ S i)) ∧
      Pairwise (fun i k => Disjoint (S i) (S k)) ∧
      (⋃ i, S i) = univ ∧
      ∀ (T : Finset (Fin N)) (j : J), (ν j) (frontier (⋃ i ∈ T, S i)) = 0 := by
  obtain ⟨p, S, C, hS, hDisjoint, hAll, hNull⟩ :=
    A.exists_finite_invariant_torusCutPartition_null_frontiers_at_centers ν hr w hw hw₀ hB hMismatch
  exact ⟨_, torusCutCoverCenters_card_pos basis hr, p, S, C, hS, hDisjoint, hAll, hNull⟩

set_option maxHeartbeats 1000000 in
/-- One invariant partition works along a subsequence of any finite
family whose oriented fillings approach a common anchor in `L¹`.
The cutoff costs along that subsequence decrease geometrically. -/
theorem exists_common_invariant_torusCutPartition_of_l1_at_centers
    {J K : Type*} [Fintype J] [Countable K]
    (ν : K → Measure (Torus basis)) [∀ k, IsFiniteMeasure (ν k)]
    (f : ℕ → J → IndicatorFilling (latticeArea basis)) (a : IndicatorFilling (latticeArea basis))
    (hNear : ∀ j, Tendsto (fun n => ‖(f n j).val - a.val‖) atTop (𝓝 0))
    {r : ℝ} (hr : 0 < r) :
    letI := A.torusMulAction
    letI := A.orbitMetric
    let π := torusOrbitProjection G basis
    let N := (torusCutCoverCenters basis hr).card
    ∃ k : ℕ → ℕ, StrictMono k ∧
      ∃ (p : Fin N → Torus basis) (S : Fin N → Set (Torus basis)) (C : Fin N → ℝ),
        (∀ i, MeasurableSet (S i) ∧ S i ⊆ π ⁻¹' ball (π (p i)) r ∧ 0 ≤ C i ∧
          (∀ (g : G) (x : Torus basis), g • x ∈ S i ↔ x ∈ S i)) ∧
        Pairwise (fun i j => Disjoint (S i) (S j)) ∧
        (⋃ i, S i) = univ ∧
        (∀ (T : Finset (Fin N)) (j : K), (ν j) (frontier (⋃ i ∈ T, S i)) = 0) ∧
        ∀ n i, HasTorusSpliceCutoffs (torusFillingFamilyMismatch (f (k n)) a) (S i)
          (((1 / 2 : ℝ) ^ n) * C i) := by
  let _ := A.torusMulAction
  let _ := A.orbitMetric
  let w (n : ℕ) := torusFillingFamilyMismatch (f n) a
  have hw (n : ℕ) : Integrable (w n) (latticeArea basis) := integrable_torusFillingFamilyMismatch (f n) a
  have hw₀ (n : ℕ) (x : Torus basis) : 0 ≤ w n x := torusFillingFamilyMismatch_nonneg (f n) a x
  have hSum : Tendsto (fun n => ∑ j : J, ‖(f n j).val - a.val‖) atTop (𝓝 0) := by
    simpa only [Finset.sum_const_zero] using tendsto_finsetSum Finset.univ (fun j _ => hNear j)
  have hLim : Tendsto (fun n => ∫ x, w n x ∂latticeArea basis) atTop (𝓝 0) := by
    simpa only [w, integral_torusFillingFamilyMismatch, mul_zero] using (tendsto_const_nhds (x := (2 : ℝ))).mul hSum
  obtain ⟨k, W, hk, hW, hW₀, hWIntegral, hDom⟩ :=
    exists_integrable_weight_envelope_subsequence w hw hw₀ hLim (B := 1) one_pos
  obtain ⟨p, S, C, hS, hDisjoint, hCover, hNull⟩ :=
    A.exists_finite_invariant_torusCutPartition_null_frontiers_at_centers ν hr W hW hW₀ (B := 2) (by norm_num)
      (by linarith)
  refine ⟨k, hk, p, S, C, fun i => ⟨(hS i).1, (hS i).2.1, (hS i).2.2.1,
    (hS i).2.2.2.2⟩, hDisjoint, hCover, hNull, fun n i => ?_⟩
  exact (((hS i).2.2.2.1).mul_weight (by positivity : 0 ≤ (1 / 2 : ℝ) ^ n)).mono_weight
    (hw (k n)) (hW.const_mul _) (hDom n)

/-- A common finite invariant cut partition for a subsequence of nearby fillings. -/
theorem exists_common_invariant_torusCutPartition_of_l1
    {J K : Type*} [Fintype J] [Countable K]
    (ν : K → Measure (Torus basis)) [∀ k, IsFiniteMeasure (ν k)]
    (f : ℕ → J → IndicatorFilling (latticeArea basis)) (a : IndicatorFilling (latticeArea basis))
    (hNear : ∀ j, Tendsto (fun n => ‖(f n j).val - a.val‖) atTop (𝓝 0))
    {r : ℝ} (hr : 0 < r) :
    letI := A.torusMulAction
    letI := A.orbitMetric
    let π := torusOrbitProjection G basis
    ∃ k : ℕ → ℕ, StrictMono k ∧
      ∃ N > 0, ∃ (p : Fin N → Torus basis) (S : Fin N → Set (Torus basis)) (C : Fin N → ℝ),
        (∀ i, MeasurableSet (S i) ∧ S i ⊆ π ⁻¹' ball (π (p i)) r ∧ 0 ≤ C i ∧
          (∀ (g : G) (x : Torus basis), g • x ∈ S i ↔ x ∈ S i)) ∧
        Pairwise (fun i j => Disjoint (S i) (S j)) ∧
        (⋃ i, S i) = univ ∧
        (∀ (T : Finset (Fin N)) (j : K), (ν j) (frontier (⋃ i ∈ T, S i)) = 0) ∧
        ∀ n i, HasTorusSpliceCutoffs (torusFillingFamilyMismatch (f (k n)) a) (S i)
          (((1 / 2 : ℝ) ^ n) * C i) := by
  obtain ⟨k, hk, p, S, C, hS, hDisjoint, hAll, hNull, hCut⟩ :=
    A.exists_common_invariant_torusCutPartition_of_l1_at_centers ν f a hNear hr
  exact ⟨k, hk, _, torusCutCoverCenters_card_pos basis hr, p, S, C, hS, hDisjoint, hAll, hNull, hCut⟩

end MinMax.FlatTorus.AffineTorusAction
