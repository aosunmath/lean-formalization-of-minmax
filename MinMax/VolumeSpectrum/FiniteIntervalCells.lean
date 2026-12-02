import Mathlib.Topology.UnitInterval
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Prod

/-! # The open cells between finitely many cuts of the unit interval -/

namespace MinMax

open Set unitInterval

/-- The consecutive pairs of cuts of the unit interval. -/
noncomputable def intervalCells (cuts : Finset I) : Finset (I × I) := by
  classical
  exact (cuts.product cuts).filter fun p => p.1 < p.2 ∧ Disjoint (cuts : Set I) (Ioo p.1 p.2)

theorem mem_intervalCells {cuts : Finset I} {p : I × I} :
    p ∈ intervalCells cuts ↔
      p.1 ∈ cuts ∧ p.2 ∈ cuts ∧ p.1 < p.2 ∧ Disjoint (cuts : Set I) (Ioo p.1 p.2) := by
  classical
  rcases p with ⟨a, b⟩
  have h : (a, b) ∈ cuts.product cuts ↔ a ∈ cuts ∧ b ∈ cuts := Finset.mem_product
  simp only [intervalCells, Finset.mem_filter, h, and_assoc]

theorem intervalCells_pairwiseDisjoint (cuts : Finset I) :
    (intervalCells cuts : Set (I × I)).PairwiseDisjoint (fun p => Ioo p.1 p.2) := by
  intro p hp q hq hpq
  obtain ⟨hp₀, hp₁, _, hP⟩ := mem_intervalCells.mp hp
  obtain ⟨hq₀, hq₁, _, hQ⟩ := mem_intervalCells.mp hq
  apply Set.disjoint_left.mpr
  intro t ht hs
  have hStart : p.1 = q.1 := by
    rcases lt_trichotomy p.1 q.1 with h | h | h
    · exact (Set.disjoint_left.mp hP hq₀ ⟨h, hs.1.trans ht.2⟩).elim
    · exact h
    · exact (Set.disjoint_left.mp hQ hp₀ ⟨h, ht.1.trans hs.2⟩).elim
  have hFinish : p.2 = q.2 := by
    rcases lt_trichotomy p.2 q.2 with h | h | h
    · exact (Set.disjoint_left.mp hQ hp₁ ⟨hs.1.trans ht.2, h⟩).elim
    · exact h
    · exact (Set.disjoint_left.mp hP hq₁ ⟨ht.1.trans hs.2, h⟩).elim
  exact hpq (Prod.ext hStart hFinish)

/-- The cells cover the unit interval away from the cuts. -/
theorem iUnion_intervalCells_eq_compl (cuts : Finset I) (h₀ : (0 : I) ∈ cuts) (h₁ : (1 : I) ∈ cuts) :
    (⋃ p ∈ intervalCells cuts, Ioo p.1 p.2) = (cuts : Set I)ᶜ := by
  classical
  ext u
  constructor
  · intro hu hCut
    obtain ⟨p, hp, hu⟩ := mem_iUnion₂.mp hu
    exact Set.disjoint_left.mp (mem_intervalCells.mp hp).2.2.2 hCut hu
  · intro hu
    have hne₀ : u ≠ 0 := fun h => hu (h.symm ▸ h₀)
    have hne₁ : u ≠ 1 := fun h => hu (h.symm ▸ h₁)
    let L := cuts.filter (fun x => x < u)
    let R := cuts.filter (fun x => u < x)
    let hL : L.Nonempty := ⟨0, Finset.mem_filter.mpr ⟨h₀, lt_of_le_of_ne bot_le hne₀.symm⟩⟩
    let hR : R.Nonempty := ⟨1, Finset.mem_filter.mpr ⟨h₁, lt_of_le_of_ne le_top hne₁⟩⟩
    let a := L.max' hL
    let b := R.min' hR
    obtain ⟨ha, hau⟩ := Finset.mem_filter.mp (L.max'_mem hL)
    obtain ⟨hb, hub⟩ := Finset.mem_filter.mp (R.min'_mem hR)
    have hDis : Disjoint (cuts : Set I) (Ioo a b) := by
      apply Set.disjoint_left.mpr
      intro x hx hx'
      rcases lt_trichotomy x u with h | h | h
      · exact hx'.1.not_ge (L.le_max' x (Finset.mem_filter.mpr ⟨hx, h⟩))
      · exact hu (h ▸ hx)
      · exact hx'.2.not_ge (R.min'_le x (Finset.mem_filter.mpr ⟨hx, h⟩))
    exact mem_iUnion₂.mpr ⟨(a, b), mem_intervalCells.mpr ⟨ha, hb, hau.trans hub, hDis⟩, hau, hub⟩

/-- An interval with endpoints among the cuts either contains a cell or
has empty intersection with its interior. -/
theorem intervalCell_subset_Icc_or_disjoint {cuts : Finset I} {p : I × I}
    (hp : p ∈ intervalCells cuts) {a b : I} (ha : a ∈ cuts) (hb : b ∈ cuts) :
    Ioo p.1 p.2 ⊆ Icc a b ∨ Disjoint (Ioo p.1 p.2) (Icc a b) := by
  have hP := (mem_intervalCells.mp hp).2.2.2
  by_cases h : Disjoint (Ioo p.1 p.2) (Icc a b)
  · exact Or.inr h
  obtain ⟨t, ht, ht'⟩ := not_disjoint_iff_nonempty_inter.mp h
  left
  intro u hu
  constructor
  · by_contra! hlt
    exact Set.disjoint_left.mp hP ha ⟨hu.1.trans hlt, ht'.1.trans_lt ht.2⟩
  · by_contra! hlt
    exact Set.disjoint_left.mp hP hb ⟨ht.1.trans_le ht'.2, hlt.trans hu.2⟩

/-- On an open cell, the same alternatives hold with open interval tests. -/
theorem intervalCell_subset_Ioo_or_disjoint {cuts : Finset I} {p : I × I}
    (hp : p ∈ intervalCells cuts) {a b : I} (ha : a ∈ cuts) (hb : b ∈ cuts) :
    Ioo p.1 p.2 ⊆ Ioo a b ∨ Disjoint (Ioo p.1 p.2) (Ioo a b) := by
  have hP := Set.disjoint_left.mp (mem_intervalCells.mp hp).2.2.2
  rcases intervalCell_subset_Icc_or_disjoint hp ha hb with h | h
  · left
    intro t ht
    exact ⟨lt_of_le_of_ne (h ht).1 (fun he => hP ha (he.symm ▸ ht)),
      lt_of_le_of_ne (h ht).2 (fun he => hP hb (he ▸ ht))⟩
  · exact Or.inr (h.mono_right Ioo_subset_Icc_self)

end MinMax
