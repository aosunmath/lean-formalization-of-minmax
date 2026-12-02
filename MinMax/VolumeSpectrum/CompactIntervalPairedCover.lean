import Mathlib.Topology.UnitInterval
import Mathlib.Topology.UniformSpace.HeineCantor
import Mathlib.Order.Interval.Set.Disjoint

/-!
# Fine interval covers of compact parameter sets

This module constructs finite families of closed intervals whose endpoints lie
in a compact subset of `[0, 1]`.  The intervals have arbitrarily small mesh,
cover the compact set, and have pairwise disjoint interiors.  It also constructs
one family whose source and target intervals are simultaneously fine under a
continuous strictly monotone or strictly antitone transition.

## Main results

* `MinMax.exists_compactIntervalCover` — a fine ordered cover of one compact set.
* `MinMax.exists_paired_compactIntervalCover` — simultaneous source and image covers.
-/

open Metric Set

namespace MinMax

/-- A finite family of oriented closed intervals covering `K`, with endpoints
in `K`, mesh less than `δ`, and ordered by its natural-number indices. -/
structure CompactIntervalCover (K : Set ℝ) (δ : ℝ) where
  /-- The finite set of active interval indices. -/
  indices : Finset ℕ
  /-- The left endpoint of each indexed interval. -/
  left : ℕ → ℝ
  /-- The right endpoint of each indexed interval. -/
  right : ℕ → ℝ
  left_mem : ∀ i ∈ indices, left i ∈ K
  right_mem : ∀ i ∈ indices, right i ∈ K
  left_le_right : ∀ i ∈ indices, left i ≤ right i
  mesh_lt : ∀ i ∈ indices, right i - left i < δ
  cover : ∀ x ∈ K, ∃ i ∈ indices, x ∈ Icc (left i) (right i)
  ordered : ∀ i ∈ indices, ∀ j ∈ indices, i < j → right i ≤ left j

/-- The open interiors in an ordered compact interval cover are pairwise disjoint. -/
theorem CompactIntervalCover.pairwiseDisjoint_interior
    {K : Set ℝ} {δ : ℝ} (C : CompactIntervalCover K δ) :
    (C.indices : Set ℕ).Pairwise fun i j =>
      Disjoint (Ioo (C.left i) (C.right i)) (Ioo (C.left j) (C.right j)) := by
  intro i hi j hj hij
  rcases lt_or_gt_of_ne hij with hij | hji
  · rw [Set.disjoint_left]
    intro x hxi hxj
    exact (not_lt_of_ge (C.ordered i hi j hj hij)) (lt_trans hxj.1 hxi.2)
  · rw [Set.disjoint_left]
    intro x hxi hxj
    exact (not_lt_of_ge (C.ordered j hj i hi hji)) (lt_trans hxi.1 hxj.2)

private lemma exists_mem_adjacent_interval
    (t : ℕ → ℝ) (n : ℕ) {x : ℝ}
    (hx : x ∈ Icc (t 0) (t (n + 1))) :
    ∃ i < n + 1, x ∈ Icc (t i) (t (i + 1)) := by
  induction n with
  | zero =>
      exact ⟨0, by omega, hx⟩
  | succ n ih =>
      by_cases hxt : x ≤ t (n + 1)
      · obtain ⟨i, hi, hxi⟩ := ih ⟨hx.1, hxt⟩
        exact ⟨i, lt_trans hi (by omega), hxi⟩
      · exact ⟨n + 1, by omega, ⟨le_of_not_ge hxt, hx.2⟩⟩

/-- A compact subset of `[0, 1]` has a finite cover by arbitrarily short
closed intervals with endpoints in the set and pairwise disjoint interiors.
Degenerate intervals are permitted. -/
theorem exists_compactIntervalCover
    {K : Set ℝ} (hK : IsCompact K) (hKI : K ⊆ Icc (0 : ℝ) 1)
    {δ : ℝ} (hδ : 0 < δ) :
    Nonempty (CompactIntervalCover K δ) := by
  classical
  let c : unitInterval → Set unitInterval := fun x => ball x (δ / 2)
  have hcOpen : ∀ x, IsOpen (c x) := fun x => isOpen_ball
  have hcCover : (univ : Set unitInterval) ⊆ ⋃ x, c x := by
    intro x hx
    exact mem_iUnion_of_mem x (mem_ball_self (half_pos hδ))
  obtain ⟨t, ht0, htmono, ⟨m, hm⟩, htcell⟩ :=
    exists_monotone_Icc_subset_open_cover_unitInterval hcOpen hcCover
  let cell : ℕ → Set ℝ := fun i => K ∩ Icc (t i : ℝ) (t (i + 1) : ℝ)
  have hcellCompact (i : ℕ) : IsCompact (cell i) :=
    hK.inter_right isClosed_Icc
  have hmin (i : ℕ) (hi : (cell i).Nonempty) :
      ∃ x ∈ cell i, ∀ y ∈ cell i, x ≤ y := by
    obtain ⟨x, hx, hxmin⟩ :=
      (hcellCompact i).exists_isMinOn hi (f := id) continuousOn_id
    exact ⟨x, hx, fun y hy => hxmin hy⟩
  have hmax (i : ℕ) (hi : (cell i).Nonempty) :
      ∃ x ∈ cell i, ∀ y ∈ cell i, y ≤ x := by
    obtain ⟨x, hx, hxmax⟩ :=
      (hcellCompact i).exists_isMaxOn hi (f := id) continuousOn_id
    exact ⟨x, hx, fun y hy => hxmax hy⟩
  let a : ℕ → ℝ := fun i =>
    if hi : (cell i).Nonempty then Classical.choose (hmin i hi) else 0
  let b : ℕ → ℝ := fun i =>
    if hi : (cell i).Nonempty then Classical.choose (hmax i hi) else 0
  let s : Finset ℕ := (Finset.range (m + 1)).filter fun i => (cell i).Nonempty
  have ha_mem (i : ℕ) (hi : (cell i).Nonempty) : a i ∈ cell i := by
    simpa only [a, dite_eq_left hi] using (Classical.choose_spec (hmin i hi)).1
  have hb_mem (i : ℕ) (hi : (cell i).Nonempty) : b i ∈ cell i := by
    simpa only [b, dite_eq_left hi] using (Classical.choose_spec (hmax i hi)).1
  have ha_min (i : ℕ) (hi : (cell i).Nonempty) :
      ∀ y ∈ cell i, a i ≤ y := by
    simpa only [a, dite_eq_left hi] using (Classical.choose_spec (hmin i hi)).2
  have hb_max (i : ℕ) (hi : (cell i).Nonempty) :
      ∀ y ∈ cell i, y ≤ b i := by
    simpa only [b, dite_eq_left hi] using (Classical.choose_spec (hmax i hi)).2
  have hs_iff (i : ℕ) : i ∈ s ↔ i < m + 1 ∧ (cell i).Nonempty := by
    simp [s]
  refine ⟨{
    indices := s
    left := a
    right := b
    left_mem := ?_
    right_mem := ?_
    left_le_right := ?_
    mesh_lt := ?_
    cover := ?_
    ordered := ?_
  }⟩
  · intro i hi
    exact (ha_mem i (hs_iff i |>.mp hi).2).1
  · intro i hi
    exact (hb_mem i (hs_iff i |>.mp hi).2).1
  · intro i hi
    have hne := (hs_iff i).mp hi |>.2
    exact ha_min i hne _ (hb_mem i hne)
  · intro i hi
    have hne := (hs_iff i).mp hi |>.2
    obtain ⟨q, hq⟩ := htcell i
    let ai : unitInterval := ⟨a i, hKI (ha_mem i hne).1⟩
    let bi : unitInterval := ⟨b i, hKI (hb_mem i hne).1⟩
    have hai : ai ∈ Icc (t i) (t (i + 1)) := (ha_mem i hne).2
    have hbi : bi ∈ Icc (t i) (t (i + 1)) := (hb_mem i hne).2
    have haiq : dist ai q < δ / 2 := hq hai
    have hbiq : dist bi q < δ / 2 := hq hbi
    have hab : a i ≤ b i := ha_min i hne _ (hb_mem i hne)
    calc
      b i - a i = |a i - b i| := by
        rw [abs_of_nonpos (sub_nonpos.mpr hab)]
        ring
      _ = dist ai bi := by
        change |a i - b i| = dist (a i) (b i)
        exact (Real.dist_eq (a i) (b i)).symm
      _ ≤ dist ai q + dist q bi := dist_triangle _ _ _
      _ < δ / 2 + δ / 2 := by
        exact add_lt_add haiq (by simpa [dist_comm] using hbiq)
      _ = δ := by ring
  · intro x hx
    have htm1 : t (m + 1) = 1 := hm (m + 1) (by omega)
    have hxpart : x ∈ Icc ((t 0 : unitInterval) : ℝ) (t (m + 1) : ℝ) := by
      simpa [ht0, htm1] using hKI hx
    obtain ⟨i, hi, hxi⟩ :=
      exists_mem_adjacent_interval (fun n => (t n : ℝ)) m hxpart
    have hne : (cell i).Nonempty := ⟨x, hx, hxi⟩
    refine ⟨i, (hs_iff i).mpr ⟨hi, hne⟩, ?_⟩
    exact ⟨ha_min i hne x ⟨hx, hxi⟩, hb_max i hne x ⟨hx, hxi⟩⟩
  · intro i hi j hj hij
    have hnei := (hs_iff i).mp hi |>.2
    have hnej := (hs_iff j).mp hj |>.2
    calc
      b i ≤ (t (i + 1) : ℝ) := (hb_mem i hnei).2.2
      _ ≤ (t j : ℝ) := htmono (by omega)
      _ ≤ a j := (ha_mem j hnej).2.1

/-- A continuous strict order-preserving or order-reversing map on `K` admits
one interval cover that is fine in both the source and target.  Image intervals
are unoriented, so the same statement covers both order directions. -/
theorem exists_paired_compactIntervalCover
    {K : Set ℝ} (hK : IsCompact K) (hKI : K ⊆ Icc (0 : ℝ) 1)
    {φ : ℝ → ℝ} (hφ : ContinuousOn φ K) (hφI : MapsTo φ K (Icc (0 : ℝ) 1))
    (horder : StrictMonoOn φ K ∨ StrictAntiOn φ K)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ C : CompactIntervalCover K δ,
      (∀ i ∈ C.indices,
        φ (C.left i) ∈ Icc (0 : ℝ) 1 ∧
        φ (C.right i) ∈ Icc (0 : ℝ) 1 ∧
        |φ (C.right i) - φ (C.left i)| < δ) ∧
      (∀ y ∈ φ '' K, ∃ i ∈ C.indices,
        y ∈ uIcc (φ (C.left i)) (φ (C.right i))) ∧
      (C.indices : Set ℕ).Pairwise fun i j =>
        Disjoint
          (Ioo (min (φ (C.left i)) (φ (C.right i)))
            (max (φ (C.left i)) (φ (C.right i))))
          (Ioo (min (φ (C.left j)) (φ (C.right j)))
            (max (φ (C.left j)) (φ (C.right j)))) := by
  obtain ⟨ρ, hρ, hρmod⟩ := Metric.uniformContinuousOn_iff.mp
    (hK.uniformContinuousOn_of_continuous hφ) δ hδ
  let η := min δ (ρ / 2)
  have hη : 0 < η := lt_min hδ (half_pos hρ)
  obtain ⟨C⟩ := exists_compactIntervalCover hK hKI hη
  let D : CompactIntervalCover K δ := {
    indices := C.indices
    left := C.left
    right := C.right
    left_mem := C.left_mem
    right_mem := C.right_mem
    left_le_right := C.left_le_right
    mesh_lt := fun i hi => lt_of_lt_of_le (C.mesh_lt i hi) (min_le_left _ _)
    cover := C.cover
    ordered := C.ordered
  }
  refine ⟨D, ?_, ?_, ?_⟩
  · intro i hi
    change i ∈ C.indices at hi
    change
      φ (C.left i) ∈ Icc (0 : ℝ) 1 ∧
      φ (C.right i) ∈ Icc (0 : ℝ) 1 ∧
      |φ (C.right i) - φ (C.left i)| < δ
    refine ⟨hφI (C.left_mem i hi), hφI (C.right_mem i hi), ?_⟩
    have hdistSource : dist (C.left i) (C.right i) < ρ := by
      calc
        dist (C.left i) (C.right i) = C.right i - C.left i := by
          rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr (C.left_le_right i hi))]
          ring
        _ < η := C.mesh_lt i hi
        _ ≤ ρ / 2 := min_le_right _ _
        _ < ρ := half_lt_self hρ
    have hdistTarget := hρmod (C.left i) (C.left_mem i hi)
      (C.right i) (C.right_mem i hi) hdistSource
    simpa only [Real.dist_eq, abs_sub_comm] using hdistTarget
  · intro y hy
    rcases hy with ⟨x, hx, rfl⟩
    obtain ⟨i, hi, hxi⟩ := C.cover x hx
    refine ⟨i, hi, ?_⟩
    rcases horder with hmono | hanti
    · exact Set.mem_uIcc.mpr <| Or.inl ⟨
        hmono.monotoneOn (C.left_mem i hi) hx hxi.1,
        hmono.monotoneOn hx (C.right_mem i hi) hxi.2⟩
    · exact Set.mem_uIcc.mpr <| Or.inr ⟨
        hanti.antitoneOn hx (C.right_mem i hi) hxi.2,
        hanti.antitoneOn (C.left_mem i hi) hx hxi.1⟩
  · change (C.indices : Set ℕ).Pairwise _
    have hdisjoint_of_lt : ∀ i ∈ C.indices, ∀ j ∈ C.indices, i < j →
        Disjoint
          (Ioo (min (φ (C.left i)) (φ (C.right i)))
            (max (φ (C.left i)) (φ (C.right i))))
          (Ioo (min (φ (C.left j)) (φ (C.right j)))
            (max (φ (C.left j)) (φ (C.right j)))) := by
      intro i hi j hj hij
      rw [Set.disjoint_left]
      intro y hyi hyj
      rcases horder with hmono | hanti
      · have hii : φ (C.left i) ≤ φ (C.right i) :=
          hmono.monotoneOn (C.left_mem i hi) (C.right_mem i hi)
            (C.left_le_right i hi)
        have hjj : φ (C.left j) ≤ φ (C.right j) :=
          hmono.monotoneOn (C.left_mem j hj) (C.right_mem j hj)
            (C.left_le_right j hj)
        have hijφ : φ (C.right i) ≤ φ (C.left j) :=
          hmono.monotoneOn (C.right_mem i hi) (C.left_mem j hj)
            (C.ordered i hi j hj hij)
        have hyi' : y ∈ Ioo (φ (C.left i)) (φ (C.right i)) := by
          simpa [min_eq_left hii, max_eq_right hii] using hyi
        have hyj' : y ∈ Ioo (φ (C.left j)) (φ (C.right j)) := by
          simpa [min_eq_left hjj, max_eq_right hjj] using hyj
        exact (not_lt_of_ge hijφ) (lt_trans hyj'.1 hyi'.2)
      · have hii : φ (C.right i) ≤ φ (C.left i) :=
          hanti.antitoneOn (C.left_mem i hi) (C.right_mem i hi)
            (C.left_le_right i hi)
        have hjj : φ (C.right j) ≤ φ (C.left j) :=
          hanti.antitoneOn (C.left_mem j hj) (C.right_mem j hj)
            (C.left_le_right j hj)
        have hijφ : φ (C.left j) ≤ φ (C.right i) :=
          hanti.antitoneOn (C.right_mem i hi) (C.left_mem j hj)
            (C.ordered i hi j hj hij)
        have hyi' : y ∈ Ioo (φ (C.right i)) (φ (C.left i)) := by
          simpa [min_eq_right hii, max_eq_left hii] using hyi
        have hyj' : y ∈ Ioo (φ (C.right j)) (φ (C.left j)) := by
          simpa [min_eq_right hjj, max_eq_left hjj] using hyj
        exact (not_lt_of_ge hijφ) (lt_trans hyi'.1 hyj'.2)
    intro i hi j hj hij
    rcases lt_or_gt_of_ne hij with hij | hji
    · exact hdisjoint_of_lt i hi j hj hij
    · exact (hdisjoint_of_lt j hj i hi hji).symm

end MinMax
