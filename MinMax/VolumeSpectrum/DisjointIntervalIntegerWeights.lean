import MinMax.VolumeSpectrum.IntervalStepSets

/-! # Common interval refinements for integer step weights -/

namespace MinMax

open Filter MeasureTheory Set unitInterval

/-- A finite sum of integer step weights on an interval agrees almost
everywhere with a single integer weight on each cell of one common cut set. -/
theorem exists_intervalCells_integer_weight_representation
    [MeasurableSpace I] (μ : Measure I) [NullSingletonClass μ] (K : Finset ℤ) (T : ℤ → Set I)
    (hT : ∀ k ∈ K, IsIntervalStepSet (T k)) :
    ∃ (cuts : Finset I) (w : I × I → ℤ),
      0 ∈ cuts ∧ 1 ∈ cuts ∧
      (fun t => ∑ k ∈ K, (k : ℝ) * (T k).indicator 1 t) =ᵐ[μ]
        fun t => ∑ p ∈ intervalCells cuts, (w p : ℝ) * (Ioo p.1 p.2).indicator 1 t := by
  classical
  let U (k : ℤ) := if hk : k ∈ K then (hT k hk).choose else ∅
  have hU (k : ℤ) (hk : k ∈ K) := (hT k hk).choose_spec
  have hSpec (k : ℤ) (hk : k ∈ K) :
      0 ∈ U k ∧ 1 ∈ U k ∧
      ∀ p ∈ intervalCells (U k), ∀ x ∈ Ioo p.1 p.2, ∀ y ∈ Ioo p.1 p.2, x ∈ T k ↔ y ∈ T k := by
    simpa only [U, dite_eq_left hk] using hU k hk
  let cuts := insert 0 (insert 1 (K.biUnion U))
  have hzero : 0 ∈ cuts := by simp [cuts]
  have hone : 1 ∈ cuts := by simp [cuts]
  have hSub (k : ℤ) (hk : k ∈ K) : U k ⊆ cuts := fun u hu =>
    Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_biUnion.mpr ⟨k, hk, hu⟩))
  let sample (p : I × I) : I :=
    if h : p.1 < p.2 then (nonempty_Ioo.mpr h).choose else 0
  have hSample {p : I × I} (hp : p ∈ intervalCells cuts) : sample p ∈ Ioo p.1 p.2 := by
    have h := (mem_intervalCells.mp hp).2.2.1
    simpa only [sample, dite_eq_left h] using (nonempty_Ioo.mpr h).choose_spec
  let w (p : I × I) : ℤ := ∑ k ∈ K, if sample p ∈ T k then k else 0
  refine ⟨cuts, w, hzero, hone, ?_⟩
  have hAE : ∀ᵐ t ∂μ, t ∉ (cuts : Set I) := by
    rw [ae_iff, show {t : I | ¬ t ∉ (cuts : Set I)} = (cuts : Set I) by ext t; simp]
    exact cuts.finite_toSet.countable.measure_zero μ
  filter_upwards [hAE] with t ht
  have hCover : t ∈ ⋃ p ∈ intervalCells cuts, Ioo p.1 p.2 := by
    rwa [iUnion_intervalCells_eq_compl cuts hzero hone]
  obtain ⟨p, hp, htp⟩ := mem_iUnion₂.mp hCover
  have hMem (k : ℤ) (hk : k ∈ K) : t ∈ T k ↔ sample p ∈ T k := by
    obtain ⟨h0, h1, hConst⟩ := hSpec k hk
    obtain ⟨q, hq, hincl⟩ := intervalCell_subset_of_refinement h0 h1 (hSub k hk) hp
    exact hConst q hq t (hincl htp) (sample p) (hincl (hSample hp))
  have hWeight : (∑ k ∈ K, (k : ℝ) * (T k).indicator 1 t) = (w p : ℝ) := by
    simp only [w, Int.cast_sum]
    apply Finset.sum_congr rfl
    intro k hk
    by_cases ht' : t ∈ T k
    · simp [ht', (hMem k hk).mp ht']
    · have hs' : sample p ∉ T k := fun h => ht' ((hMem k hk).mpr h)
      simp [ht', hs']
  rw [hWeight, Finset.sum_eq_single p]
  · simp [htp]
  · intro q hq hqp
    have htq : t ∉ Ioo q.1 q.2 := fun h =>
      disjoint_left.mp (intervalCells_pairwiseDisjoint cuts hq hp hqp) h htp
    simp [htq]
  · exact fun h => (h hp).elim

end MinMax
