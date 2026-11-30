import MinMax.FlatTorus.PlanarDyadicCells

/-!
# Differences of ordered dyadic prefixes

Adjacent prefixes differ by one square. A finer prefix differs from its
completed coarse prefix by a prefix inside that same square.
-/

namespace MinMax.FlatTorus

open Set

theorem planarDyadicCell_subset_square (o : Plane) {r : ℝ} (hr : 0 ≤ r)
    (n k : ℕ) (hk : k < 4 ^ n) : planarDyadicCell o r n k ⊆ planarDyadicSquare o r := by
  intro p hp
  rw [← planarDyadicPrefix_full o hr n]
  exact mem_iUnion.mpr ⟨⟨k, hk⟩, hp⟩

theorem planarDyadicPrefix_subset_square (o : Plane) {r : ℝ} (hr : 0 ≤ r)
    (n k : ℕ) (hk : k ≤ 4 ^ n) : planarDyadicPrefix o r n k ⊆ planarDyadicSquare o r := by
  rw [← planarDyadicPrefix_full o hr n]
  exact planarDyadicPrefix_mono o r n hk

theorem disjoint_planarDyadicPrefix_nextCell (o : Plane) {r : ℝ} (hr : 0 ≤ r)
    (n k : ℕ) (hk : k < 4 ^ n) :
    Disjoint (planarDyadicPrefix o r n k) (planarDyadicCell o r n k) := by
  apply disjoint_left.mpr
  intro p hp hc
  obtain ⟨i, hi⟩ := mem_iUnion.mp hp
  exact disjoint_left.mp (disjoint_planarDyadicCells o hr n (i.property.trans hk) hk
    (ne_of_lt i.property)) hi hc

theorem planarDyadicPrefix_succ (o : Plane) (r : ℝ) (n k : ℕ) :
    planarDyadicPrefix o r n (k + 1) =
      planarDyadicPrefix o r n k ∪ planarDyadicCell o r n k := by
  ext p
  constructor
  · intro hp
    by_cases hs : p ∈ planarDyadicPrefix o r n k
    · exact Or.inl hs
    · exact Or.inr (planarDyadicPrefix_succ_sdiff_subset o r n k ⟨hp, hs⟩)
  · rintro (hp | hp)
    · exact planarDyadicPrefix_mono o r n (Nat.le_succ k) hp
    · exact mem_iUnion.mpr ⟨⟨k, Nat.lt_succ_self k⟩, hp⟩

/-- The additional part in a finer prefix is disjoint from its completed
coarse cells and lies within the next coarse square. -/
theorem planarDyadicPrefix_refine_disjoint (o : Plane) {r : ℝ} (hr : 0 ≤ r)
    (n m k t : ℕ) (hk : k < 4 ^ n) (ht : t ≤ 4 ^ m) :
    Disjoint (planarDyadicPrefix o r n k)
      (planarDyadicPrefix (planarDyadicCellOrigin o r n k) (r / 2 ^ n) m t) :=
  (disjoint_planarDyadicPrefix_nextCell o hr n k hk).mono_right
    (planarDyadicPrefix_subset_square _ (div_nonneg hr (by positivity)) m t ht)

theorem planarDyadicPrefix_refine_sdiff (o : Plane) {r : ℝ} (hr : 0 ≤ r)
    (n m k t : ℕ) (hk : k < 4 ^ n) (ht : t ≤ 4 ^ m) :
    planarDyadicPrefix o r (n + m) (4 ^ m * k + t) \ planarDyadicPrefix o r n k =
      planarDyadicPrefix (planarDyadicCellOrigin o r n k) (r / 2 ^ n) m t := by
  rw [planarDyadicPrefix_refine o hr n m k t ht]
  have h := disjoint_left.mp (planarDyadicPrefix_refine_disjoint o hr n m k t hk ht)
  ext p
  constructor
  · rintro ⟨(hp | hp), hNot⟩
    · exact False.elim (hNot hp)
    · exact hp
  · intro hp
    exact ⟨Or.inr hp, fun hc => h hc hp⟩

end MinMax.FlatTorus
