import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Topology.Order.Lattice

/-! # Layer decomposition of a finite nonnegative vector -/

open scoped BigOperators NNReal
open Set MeasureTheory

namespace MinMax.FiniteLevelSetLayers

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The indices whose height strictly exceeds the level. -/
noncomputable def levelSet (h : ι → ℝ≥0) (t : ℝ) : Finset ι :=
  Finset.univ.filter fun i => t < (h i : ℝ)

/-- The highest coordinate outside the set, with value zero if there are none. -/
noncomputable def lower (h : ι → ℝ≥0) (S : Finset ι) : ℝ≥0 :=
  Sᶜ.sup h

/-- The lowest coordinate inside a nonempty set. -/
noncomputable def upper (h : ι → ℝ≥0) (S : Finset ι) (hS : S.Nonempty) : ℝ≥0 :=
  S.inf' hS h

/-- The levels realizing a nonempty set of indices. -/
noncomputable def interval (h : ι → ℝ≥0) (S : Finset ι) : Set ℝ :=
  if hS : S.Nonempty then Ico (lower h S : ℝ) (upper h S hS : ℝ) else ∅

/-- The length of the interval of levels realizing this set. -/
noncomputable def length (h : ι → ℝ≥0) (S : Finset ι) : ℝ :=
  if hS : S.Nonempty then max 0 ((upper h S hS : ℝ) - (lower h S : ℝ)) else 0

omit [DecidableEq ι] in
theorem levelSet_antitone (h : ι → ℝ≥0) : Antitone (levelSet h) := by
  intro a b hab i hi
  simp only [levelSet, Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
  exact hab.trans_lt hi

theorem mem_interval_iff (h : ι → ℝ≥0) {S : Finset ι} (hS : S.Nonempty) {t : ℝ} :
    t ∈ interval h S ↔ 0 ≤ t ∧ levelSet h t = S := by
  rw [interval, dite_eq_left hS]
  constructor
  · rintro ⟨hl, hu⟩
    refine ⟨NNReal.coe_nonneg _ |>.trans hl, Finset.ext fun i => ?_⟩
    simp only [levelSet, Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨fun hi => by_contra fun hiS => ?_, fun hi => ?_⟩
    · have hle : h i ≤ lower h S := Finset.le_sup (Finset.mem_compl.mpr hiS)
      exact (not_lt_of_ge ((NNReal.coe_le_coe.mpr hle).trans hl)) hi
    · have hle : upper h S hS ≤ h i := Finset.inf'_le h hi
      exact hu.trans_le (NNReal.coe_le_coe.mpr hle)
  · rintro ⟨ht, hEq⟩
    refine ⟨?_, ?_⟩
    · lift t to ℝ≥0 using ht
      exact NNReal.coe_le_coe.mpr (Finset.sup_le_iff.mpr fun i hi => by
        apply NNReal.coe_le_coe.mp
        apply le_of_not_gt
        intro hti
        have hm : i ∈ levelSet h t := by
          simp only [levelSet, Finset.mem_filter, Finset.mem_univ, true_and]
          exact hti
        exact (Finset.mem_compl.mp hi) (hEq ▸ hm))
    · obtain ⟨i, hi, hmin⟩ := Finset.exists_mem_eq_inf' hS h
      rw [upper, hmin]
      have hm : i ∈ levelSet h t := hEq.symm ▸ hi
      simpa [levelSet] using hm

theorem measurableSet_interval (h : ι → ℝ≥0) (S : Finset ι) :
    MeasurableSet (interval h S) := by
  classical
  by_cases hS : S.Nonempty
  · simp [interval, hS]
  · simp [interval, hS]

theorem volume_interval (h : ι → ℝ≥0) (S : Finset ι) :
    volume (interval h S) = ENNReal.ofReal (length h S) := by
  classical
  by_cases hS : S.Nonempty
  · simp [interval, length, hS, Real.volume_Ico, ENNReal.ofReal_max]
  · simp [interval, length, hS]

theorem length_nonneg (h : ι → ℝ≥0) (S : Finset ι) : 0 ≤ length h S := by
  unfold length
  split <;> simp

theorem continuous_length (S : Finset ι) : Continuous fun h : ι → ℝ≥0 => length h S := by
  classical
  by_cases hS : S.Nonempty
  · have hLower : Continuous fun h : ι → ℝ≥0 => lower h S :=
      Continuous.finset_sup_apply fun i _ => continuous_apply i
    have hUpper : Continuous fun h : ι → ℝ≥0 => upper h S hS :=
      Continuous.finset_inf'_apply hS fun i _ => continuous_apply i
    simp only [length, dite_eq_left hS]
    have hU : Continuous fun h : ι → ℝ≥0 => (upper h S hS : ℝ) := continuous_subtype_val.comp hUpper
    have hL : Continuous fun h : ι → ℝ≥0 => (lower h S : ℝ) := continuous_subtype_val.comp hLower
    exact continuous_const.max (hU.sub hL)
  · simp only [length, dite_eq_right hS]
    exact continuous_const

theorem interval_nonempty_of_length_pos (h : ι → ℝ≥0) {S : Finset ι} (hp : 0 < length h S) :
    (interval h S).Nonempty := by
  classical
  by_cases hS : S.Nonempty
  · rw [length, dite_eq_left hS, lt_max_iff] at hp
    rw [interval, dite_eq_left hS]
    exact nonempty_Ico.mpr (sub_pos.mp (hp.resolve_left (lt_irrefl _)))
  · simp [length, hS] at hp

/-- Positive layers have nested supports. -/
theorem subset_or_subset_of_length_pos (h : ι → ℝ≥0) {S T : Finset ι}
    (hS : S.Nonempty) (hT : T.Nonempty) (s : 0 < length h S) (t : 0 < length h T) :
    S ⊆ T ∨ T ⊆ S := by
  obtain ⟨a, ha⟩ := interval_nonempty_of_length_pos h s
  obtain ⟨b, hb⟩ := interval_nonempty_of_length_pos h t
  rw [← ((mem_interval_iff h hS).mp ha).2, ← ((mem_interval_iff h hT).mp hb).2]
  rcases le_total a b with hab | hba
  · exact Or.inr (levelSet_antitone h hab)
  · exact Or.inl (levelSet_antitone h hba)

/-- A coordinate is the sum of the lengths of all layers that contain it. -/
theorem sum_length_containing (h : ι → ℝ≥0) (i : ι) :
    ∑ S ∈ ((Finset.univ : Finset (Finset ι)).filter (i ∈ ·)), length h S = (h i : ℝ) := by
  classical
  let F := (Finset.univ : Finset (Finset ι)).filter (i ∈ ·)
  change ∑ S ∈ F, length h S = (h i : ℝ)
  have nonempty_of_mem {S : Finset ι} (hS : S ∈ F) : S.Nonempty :=
    ⟨i, (Finset.mem_filter.mp hS).2⟩
  have hu : (⋃ S ∈ F, interval h S) = Ico 0 (h i : ℝ) := by
    ext t
    simp only [mem_iUnion, mem_Ico]
    constructor
    · rintro ⟨S, hS, ht⟩
      obtain ⟨ht0, hEq⟩ := (mem_interval_iff h (nonempty_of_mem hS)).mp ht
      exact ⟨ht0, by
        have hm : i ∈ levelSet h t := hEq.symm ▸ (Finset.mem_filter.mp hS).2
        simpa [levelSet] using hm⟩
    · rintro ⟨ht0, ht⟩
      have hF : levelSet h t ∈ F := by simp [F, levelSet, ht]
      exact ⟨_, hF, (mem_interval_iff h (nonempty_of_mem hF)).mpr ⟨ht0, rfl⟩⟩
  have hd : (F : Set (Finset ι)).PairwiseDisjoint (interval h) := by
    intro S hS T hT hST
    refine disjoint_left.mpr fun t htS htT => hST ?_
    exact ((mem_interval_iff h (nonempty_of_mem hS)).mp htS).2.symm.trans
      ((mem_interval_iff h (nonempty_of_mem hT)).mp htT).2
  have hm := measure_biUnion_finset (μ := volume) hd fun S _ => measurableSet_interval h S
  rw [hu, Real.volume_Ico, sub_zero] at hm
  simp only [volume_interval] at hm
  rw [← ENNReal.ofReal_sum_of_nonneg fun S _ => length_nonneg h S] at hm
  simpa only [ENNReal.toReal_ofReal (NNReal.coe_nonneg _),
    ENNReal.toReal_ofReal (Finset.sum_nonneg fun S _ => length_nonneg h S)] using
    (congrArg ENNReal.toReal hm).symm

/-- The cardinality-weighted sum of all layer lengths is the total height. -/
theorem sum_card_mul_length (h : ι → ℝ≥0) :
    ∑ S : Finset ι, (S.card : ℝ) * length h S = ∑ i, (h i : ℝ) := by
  classical
  calc
    ∑ S : Finset ι, (S.card : ℝ) * length h S =
        ∑ S : Finset ι, ∑ i ∈ S, length h S := by
      apply Finset.sum_congr rfl
      intro S _
      simp
    _ = ∑ i, ∑ S : Finset ι, if i ∈ S then length h S else 0 := by
      simp_rw [show ∀ S : Finset ι, (∑ i ∈ S, length h S) =
          ∑ i : ι, if i ∈ S then length h S else 0 by
        intro S
        rw [← Finset.sum_filter]
        apply Finset.sum_congr
        · ext i
          simp
        · simp]
      exact Finset.sum_comm
    _ = ∑ i, ∑ S ∈ ((Finset.univ : Finset (Finset ι)).filter (i ∈ ·)), length h S := by
      apply Finset.sum_congr rfl
      intro i _
      rw [Finset.sum_filter]
    _ = ∑ i, (h i : ℝ) := by
      apply Finset.sum_congr rfl
      intro i _
      exact sum_length_containing h i

/-- Summing the weights of a nested family over the sets containing each
coordinate recovers exactly those weights as the lengths of the layers. -/
theorem length_of_chain_weights (F : Finset (Finset ι))
    (hF : ∀ {S T}, S ∈ F → T ∈ F → S ⊆ T ∨ T ⊆ S)
    (hNonempty : ∀ S ∈ F, S.Nonempty) (w : Finset ι → ℝ≥0) (S : Finset ι) :
    let h (i : ι) := ∑ T ∈ F.filter (i ∈ ·), w T
    length h S = if S ∈ F then (w S : ℝ) else 0 := by
  classical
  intro h
  let w' (T : Finset ι) : ℝ := if T ∈ F then (w T : ℝ) else 0
  have hLe (T : Finset ι) : w' T ≤ length h T := by
    by_cases hT : T ∈ F
    · let lowerSets := F.filter (T ⊂ ·)
      let upperSets := F.filter (T ⊆ ·)
      let a : ℝ≥0 := ∑ U ∈ lowerSets, w U
      let b : ℝ≥0 := ∑ U ∈ upperSets, w U
      have hSets : upperSets = insert T lowerSets := by
        ext U
        change (U ∈ F.filter (T ⊆ ·)) ↔ U ∈ insert T (F.filter (T ⊂ ·))
        simp only [Finset.mem_filter, Finset.mem_insert, Finset.ssubset_iff_subset_ne]
        constructor
        · rintro ⟨hU, hTU⟩
          by_cases he : U = T
          · exact Or.inl he
          · exact Or.inr ⟨hU, hTU, Ne.symm he⟩
        · rintro (rfl | ⟨hU, hTU, _⟩)
          · exact ⟨hT, le_rfl⟩
          · exact ⟨hU, hTU⟩
      have ha : T ∉ lowerSets := fun hmem => (Finset.mem_filter.mp hmem).2.ne rfl
      have hab : b = w T + a := by rw [show b = ∑ U ∈ upperSets, w U from rfl, hSets, Finset.sum_insert ha]
      have hInside : Ico (a : ℝ) (b : ℝ) ⊆ interval h T := by
        intro t ht
        apply (mem_interval_iff h (hNonempty T hT)).mpr
        refine ⟨(NNReal.coe_nonneg a).trans ht.1, Finset.ext fun i => ?_⟩
        simp only [levelSet, Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · intro hi
          by_contra hiT
          have hle : h i ≤ a := Finset.sum_le_sum_of_subset_of_nonneg
            (fun U hU => by
              obtain ⟨hUF, hiU⟩ := Finset.mem_filter.mp hU
              have hn : ¬ U ⊆ T := fun hsub => hiT (hsub hiU)
              have hsub := (hF hT hUF).resolve_right hn
              exact Finset.mem_filter.mpr ⟨hUF, Finset.ssubset_iff_subset_ne.mpr
                ⟨hsub, fun he => hiT (he ▸ hiU)⟩⟩) fun _ _ _ => zero_le
          exact (not_lt_of_ge ((NNReal.coe_le_coe.mpr hle).trans ht.1)) hi
        · intro hi
          have hle : b ≤ h i := Finset.sum_le_sum_of_subset_of_nonneg
            (fun U hU => by
              obtain ⟨hUF, hTU⟩ := Finset.mem_filter.mp hU
              exact Finset.mem_filter.mpr ⟨hUF, hTU hi⟩) fun _ _ _ => zero_le
          exact ht.2.trans_le (NNReal.coe_le_coe.mpr hle)
      have hv := measure_mono (μ := volume) hInside
      rw [Real.volume_Ico, volume_interval, hab, NNReal.coe_add, add_sub_cancel_right] at hv
      simpa only [w', ite_eq_left hT, ENNReal.ofReal_le_ofReal_iff (length_nonneg h T)] using hv
    · simpa only [w', ite_eq_right hT] using length_nonneg h T
  change length h S = w' S
  by_cases hs : S.Nonempty
  · obtain ⟨i, hi⟩ := hs
    let B := (Finset.univ : Finset (Finset ι)).filter (i ∈ ·)
    have hiB : S ∈ B := by simp [B, hi]
    have hsum : ∑ T ∈ B, w' T = (h i : ℝ) := by
      rw [show h i = ∑ T ∈ F.filter (i ∈ ·), w T from rfl, NNReal.coe_sum]
      have hEq : B.filter (· ∈ F) = F.filter (i ∈ ·) := by
        ext T
        simp [B, and_comm]
      rw [← hEq]
      exact (Finset.sum_filter (s := B) (p := fun T => T ∈ F) (f := fun T => (w T : ℝ))).symm
    have hzero : ∑ T ∈ B, (length h T - w' T) = 0 := by
      rw [Finset.sum_sub_distrib, sum_length_containing, hsum, sub_self]
    exact sub_eq_zero.mp ((Finset.sum_eq_zero_iff_of_nonneg fun T _ => sub_nonneg.mpr (hLe T)).mp hzero S hiB)
  · have hn : S ∉ F := fun hm => hs (hNonempty S hm)
    simp [length, w', hs, hn]

end MinMax.FiniteLevelSetLayers
