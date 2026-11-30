import MinMax.FlatTorus.PlanarDyadicSquares
import MinMax.VolumeSpectrum.QuaternaryPrefixes

/-!
# Ordered dyadic cells in a planar square

The four children are consecutively indexed. An aligned block in a finer
mesh is exactly the corresponding coarser square.
-/

namespace MinMax.FlatTorus

open Set

private noncomputable def planarDyadicChildBits : Fin 4 ≃ (Fin 2 → Bool) :=
  (Fintype.equivFinOfCardEq card_planarDyadicChildren).symm

/-- Lower corner of an ordered dyadic cell. -/
noncomputable def planarDyadicCellOrigin (o : Plane) (r : ℝ) : ℕ → ℕ → Plane
  | 0, _ => o
  | n + 1, k => planarDyadicChildOrigin (planarDyadicCellOrigin o r n (k / 4))
      (r / 2 ^ n) (planarDyadicChildBits ⟨k % 4, Nat.mod_lt _ (by decide)⟩)

/-- A half-open cell in the ordered mesh of depth `n`. -/
def planarDyadicCell (o : Plane) (r : ℝ) (n k : ℕ) : Set Plane :=
  planarDyadicSquare (planarDyadicCellOrigin o r n k) (r / 2 ^ n)

@[simp] theorem planarDyadicCell_zero (o : Plane) (r : ℝ) (k : ℕ) :
    planarDyadicCell o r 0 k = planarDyadicSquare o r := by
  simp [planarDyadicCell, planarDyadicCellOrigin]

private theorem planarDyadicCell_succ (o : Plane) (r : ℝ) (n k : ℕ) (i : Fin 4) :
    planarDyadicCell o r (n + 1) (4 * k + (i : ℕ)) =
      planarDyadicSquare
        (planarDyadicChildOrigin (planarDyadicCellOrigin o r n k) (r / 2 ^ n)
          (planarDyadicChildBits i))
        ((r / 2 ^ n) / 2) := by
  have hi := i.isLt
  have hDiv : (4 * k + (i : ℕ)) / 4 = k := by omega
  have hMod : (4 * k + (i : ℕ)) % 4 = (i : ℕ) := by omega
  have hIndex : (⟨(4 * k + (i : ℕ)) % 4, Nat.mod_lt _ (by decide)⟩ : Fin 4) = i :=
    Fin.ext hMod
  unfold planarDyadicCell
  rw [planarDyadicCellOrigin, hDiv, hIndex, pow_succ, div_div]

/-- Each cell is exactly the union of its four consecutive children. -/
theorem iUnion_planarDyadicCell_children (o : Plane) {r : ℝ} (hr : 0 ≤ r) (n k : ℕ) :
    (⋃ i : Fin 4, planarDyadicCell o r (n + 1) (4 * k + (i : ℕ))) =
      planarDyadicCell o r n k := by
  have hSide : 0 ≤ r / (2 : ℝ) ^ n := div_nonneg hr (by positivity)
  rw [show planarDyadicCell o r n k =
      planarDyadicSquare (planarDyadicCellOrigin o r n k) (r / 2 ^ n) from rfl,
    ← iUnion_planarDyadicChildren _ hSide]
  ext p
  simp only [mem_iUnion, planarDyadicCell_succ]
  constructor
  · rintro ⟨i, hi⟩
    exact ⟨planarDyadicChildBits i, hi⟩
  · rintro ⟨j, hj⟩
    exact ⟨planarDyadicChildBits.symm j, by simpa only [Equiv.apply_symm_apply] using hj⟩

/-- Every child lies in the parent whose index is its quotient by four. -/
theorem planarDyadicCell_subset_parent (o : Plane) {r : ℝ} (hr : 0 ≤ r) (n k : ℕ) :
    planarDyadicCell o r (n + 1) k ⊆ planarDyadicCell o r n (k / 4) := by
  intro p hp
  rw [← iUnion_planarDyadicCell_children o hr]
  exact mem_iUnion.mpr ⟨⟨k % 4, Nat.mod_lt _ (by decide)⟩, by
    have he : 4 * (k / 4) + k % 4 = k := by omega
    simpa only [Fin.val_mk, he] using hp⟩

/-- Distinct mesh cells at the same depth are disjoint. -/
theorem disjoint_planarDyadicCells (o : Plane) {r : ℝ} (hr : 0 ≤ r)
    (n : ℕ) {i j : ℕ} (hi : i < 4 ^ n) (hj : j < 4 ^ n) (hne : i ≠ j) :
    Disjoint (planarDyadicCell o r n i) (planarDyadicCell o r n j) := by
  induction n generalizing i j with
  | zero =>
      simp only [pow_zero] at hi hj
      omega
  | succ n ih =>
      by_cases hParent : i / 4 = j / 4
      · let a : Fin 4 := ⟨i % 4, Nat.mod_lt _ (by decide)⟩
        let b : Fin 4 := ⟨j % 4, Nat.mod_lt _ (by decide)⟩
        have ha : 4 * (i / 4) + (a : ℕ) = i := by dsimp [a]; omega
        have hb : 4 * (i / 4) + (b : ℕ) = j := by rw [hParent]; dsimp [b]; omega
        have hab : a ≠ b := fun he => hne (ha.symm.trans (he ▸ hb))
        rw [← ha, ← hb, planarDyadicCell_succ, planarDyadicCell_succ]
        exact disjoint_planarDyadicChildren _ _ (fun he => hab (planarDyadicChildBits.injective he))
      · have hi' : i / 4 < 4 ^ n := by rw [pow_succ] at hi; omega
        have hj' : j / 4 < 4 ^ n := by rw [pow_succ] at hj; omega
        exact (ih hi' hj' hParent).mono (planarDyadicCell_subset_parent o hr n i)
          (planarDyadicCell_subset_parent o hr n j)

/-- A whole aligned block of finer cells covers exactly its ancestor. -/
theorem mem_planarDyadicCell_subdivision_iff (o : Plane) {r : ℝ} (hr : 0 ≤ r)
    (n m k : ℕ) (p : Plane) :
    p ∈ planarDyadicCell o r n k ↔
      ∃ j < 4 ^ m, p ∈ planarDyadicCell o r (n + m) (4 ^ m * k + j) := by
  induction m with
  | zero => simp
  | succ m ih =>
      constructor
      · intro hp
        obtain ⟨j, hj, hp'⟩ := ih.mp hp
        rw [← iUnion_planarDyadicCell_children o hr] at hp'
        obtain ⟨i, hi⟩ := mem_iUnion.mp hp'
        have ht : 4 * j + (i : ℕ) < 4 ^ (m + 1) := by
          have hi' := i.isLt
          rw [pow_succ]
          omega
        refine ⟨4 * j + (i : ℕ), ht, ?_⟩
        have hIndex : 4 ^ (m + 1) * k + (4 * j + (i : ℕ)) =
            4 * (4 ^ m * k + j) + (i : ℕ) := by rw [pow_succ]; ring
        simpa only [Nat.add_succ, hIndex] using hi
      · rintro ⟨j, hj, hp⟩
        have hj' : j / 4 < 4 ^ m := by rw [pow_succ] at hj; omega
        refine ih.mpr ⟨j / 4, hj', ?_⟩
        have hIndex : (4 ^ (m + 1) * k + j) / 4 = 4 ^ m * k + j / 4 := by
          rw [pow_succ, show (4 ^ m * 4) * k = 4 * (4 ^ m * k) by ring]
          omega
        have h := planarDyadicCell_subset_parent o hr (n + m) (4 ^ (m + 1) * k + j) hp
        simpa only [hIndex] using h

private theorem planarDyadicCellOrigin_refine (o : Plane) (r : ℝ) (n k m j : ℕ)
    (hj : j < 4 ^ m) :
    planarDyadicCellOrigin (planarDyadicCellOrigin o r n k) (r / 2 ^ n) m j =
      planarDyadicCellOrigin o r (n + m) (4 ^ m * k + j) := by
  induction m generalizing j with
  | zero =>
      have hZero : j = 0 := by simp only [pow_zero] at hj; omega
      simp [hZero, planarDyadicCellOrigin]
  | succ m ih =>
      have hj' : j / 4 < 4 ^ m := by rw [pow_succ] at hj; omega
      have hIndex : (4 ^ (m + 1) * k + j) / 4 = 4 ^ m * k + j / 4 := by
        rw [pow_succ, show (4 ^ m * 4) * k = 4 * (4 ^ m * k) by ring]
        omega
      have hDigit : (⟨(4 ^ (m + 1) * k + j) % 4, Nat.mod_lt _ (by decide)⟩ : Fin 4) =
          ⟨j % 4, Nat.mod_lt _ (by decide)⟩ := by
        apply Fin.ext
        change (4 ^ (m + 1) * k + j) % 4 = j % 4
        rw [pow_succ, show (4 ^ m * 4) * k = 4 * (4 ^ m * k) by ring]
        omega
      have hSide : (r / (2 : ℝ) ^ n) / 2 ^ m = r / 2 ^ (n + m) := by
        rw [pow_add, div_div]
      simp only [Nat.add_succ, planarDyadicCellOrigin]
      rw [hIndex, hDigit, ih (j / 4) hj', hSide]
      rfl

/-- Refining a cell internally gives the same squares as the aligned block
in the fine mesh of the original square. -/
theorem planarDyadicCell_refine (o : Plane) (r : ℝ) (n k m j : ℕ) (hj : j < 4 ^ m) :
    planarDyadicCell (planarDyadicCellOrigin o r n k) (r / 2 ^ n) m j =
      planarDyadicCell o r (n + m) (4 ^ m * k + j) := by
  unfold planarDyadicCell
  rw [planarDyadicCellOrigin_refine o r n k m j hj, pow_add, div_div]

/-- Union of the first `k` half-open cells at the given depth. -/
def planarDyadicPrefix (o : Plane) (r : ℝ) (n k : ℕ) : Set Plane :=
  ⋃ i : {i // i < k}, planarDyadicCell o r n i.val

@[simp] theorem planarDyadicPrefix_zero (o : Plane) (r : ℝ) (n : ℕ) :
    planarDyadicPrefix o r n 0 = ∅ := by
  ext p
  simp [planarDyadicPrefix]

theorem planarDyadicPrefix_full (o : Plane) {r : ℝ} (hr : 0 ≤ r) (n : ℕ) :
    planarDyadicPrefix o r n (4 ^ n) = planarDyadicSquare o r := by
  ext p
  have h := mem_planarDyadicCell_subdivision_iff o hr 0 n 0 p
  simpa [planarDyadicPrefix, Subtype.exists] using h.symm

theorem planarDyadicPrefix_succ_sdiff_subset (o : Plane) (r : ℝ) (n k : ℕ) :
    planarDyadicPrefix o r n (k + 1) \ planarDyadicPrefix o r n k ⊆
      planarDyadicCell o r n k := by
  intro p hp
  obtain ⟨i, hi⟩ := mem_iUnion.mp hp.1
  have hEq : i.val = k := by
    by_contra h
    have hiLt : i.val < k := by have hi' := i.property; omega
    exact hp.2 (mem_iUnion.mpr ⟨⟨i.val, hiLt⟩, hi⟩)
  rwa [hEq] at hi

theorem planarDyadicPrefix_mono (o : Plane) (r : ℝ) (n : ℕ) {k l : ℕ} (h : k ≤ l) :
    planarDyadicPrefix o r n k ⊆ planarDyadicPrefix o r n l := by
  intro p hp
  obtain ⟨i, hi⟩ := mem_iUnion.mp hp
  exact mem_iUnion.mpr ⟨⟨i.val, i.property.trans_le h⟩, hi⟩

/-- A finer prefix consists of the completed coarse prefix and an internal
prefix of its next coarse cell. -/
theorem planarDyadicPrefix_refine (o : Plane) {r : ℝ} (hr : 0 ≤ r)
    (n m k t : ℕ) (ht : t ≤ 4 ^ m) :
    planarDyadicPrefix o r (n + m) (4 ^ m * k + t) =
      planarDyadicPrefix o r n k ∪
        planarDyadicPrefix (planarDyadicCellOrigin o r n k) (r / 2 ^ n) m t := by
  ext p
  let q : ℕ := 4 ^ m
  have hq : 0 < q := by dsimp [q]; positivity
  constructor
  · intro hp
    obtain ⟨i, hi⟩ := mem_iUnion.mp hp
    by_cases h : i.val < q * k
    · left
      have hDiv : i.val / q < k := (Nat.div_lt_iff_lt_mul hq).mpr (h.trans_eq (Nat.mul_comm q k))
      have hMod : i.val % q < q := Nat.mod_lt _ hq
      have hIndex : q * (i.val / q) + i.val % q = i.val := by
        rw [Nat.add_comm]
        exact Nat.mod_add_div _ _
      refine mem_iUnion.mpr ⟨⟨i.val / q, hDiv⟩, (mem_planarDyadicCell_subdivision_iff
        o hr n m (i.val / q) p).mpr ⟨i.val % q, hMod, ?_⟩⟩
      change p ∈ planarDyadicCell o r (n + m) (q * (i.val / q) + i.val % q)
      rwa [hIndex]
    · right
      let j := i.val - q * k
      have hIndex : q * k + j = i.val := by dsimp [j]; omega
      have hj : j < t := by have hi' : i.val < q * k + t := i.property; omega
      refine mem_iUnion.mpr ⟨⟨j, hj⟩, ?_⟩
      rw [planarDyadicCell_refine o r n k m j (hj.trans_le ht)]
      change p ∈ planarDyadicCell o r (n + m) (q * k + j)
      rwa [hIndex]
  · rintro (hp | hp)
    · obtain ⟨i, hi⟩ := mem_iUnion.mp hp
      obtain ⟨j, hj, hjP⟩ := (mem_planarDyadicCell_subdivision_iff o hr n m i.val p).mp hi
      have hIndex : q * i.val + j < q * k + t := by
        have h := Nat.mul_le_mul_left q (Nat.succ_le_of_lt i.property)
        change q * (i.val + 1) ≤ q * k at h
        rw [Nat.mul_add, mul_one] at h
        omega
      exact mem_iUnion.mpr ⟨⟨q * i.val + j, hIndex⟩, hjP⟩
    · obtain ⟨j, hj⟩ := mem_iUnion.mp hp
      rw [planarDyadicCell_refine o r n k m j.val (j.property.trans_le ht)] at hj
      exact mem_iUnion.mpr ⟨⟨q * k + j.val, Nat.add_lt_add_left j.property _⟩, hj⟩

private theorem quaternaryBlock_start (k j d : ℕ) :
    quaternaryPrefixFloor k (j + 1) + d * 4 ^ j =
      4 ^ j * (4 * (k / 4 ^ (j + 1)) + d) := by
  unfold quaternaryPrefixFloor
  rw [pow_succ]
  ring

/-- A proper prefix of the fine mesh is the union of coarser squares from
its quaternary digits, with at most three squares of each size. -/
theorem mem_planarDyadicPrefix_iff_digitCells (o : Plane) {r : ℝ} (hr : 0 ≤ r)
    (n k : ℕ) (hk : k < 4 ^ n) (p : Plane) :
    p ∈ planarDyadicPrefix o r n k ↔
      ∃ j < n, ∃ d < quaternaryPrefixDigit k j,
        p ∈ planarDyadicCell o r (n - j) (4 * (k / 4 ^ (j + 1)) + d) := by
  constructor
  · intro hp
    obtain ⟨i, hi⟩ := mem_iUnion.mp hp
    obtain ⟨j, hj, d, hd, hLo, hHi⟩ := (lt_quaternaryPrefix_iff k n i.val hk).mp i.property
    let a := 4 * (k / 4 ^ (j + 1)) + d
    have hStart : quaternaryPrefixFloor k (j + 1) + d * 4 ^ j = 4 ^ j * a :=
      quaternaryBlock_start k j d
    have hEnd : quaternaryPrefixFloor k (j + 1) + (d + 1) * 4 ^ j = 4 ^ j * a + 4 ^ j := by
      rw [Nat.add_mul, one_mul, ← add_assoc, hStart]
    rw [hStart] at hLo
    rw [hEnd] at hHi
    let m := i.val - 4 ^ j * a
    have hmEq : 4 ^ j * a + m = i.val := by omega
    have hm : m < 4 ^ j := by omega
    refine ⟨j, hj, d, hd, (mem_planarDyadicCell_subdivision_iff o hr (n - j) j a p).mpr
      ⟨m, hm, ?_⟩⟩
    rwa [Nat.sub_add_cancel (Nat.le_of_lt hj), hmEq]
  · rintro ⟨j, hj, d, hd, hp⟩
    let a := 4 * (k / 4 ^ (j + 1)) + d
    obtain ⟨m, hm, hp'⟩ := (mem_planarDyadicCell_subdivision_iff o hr (n - j) j a p).mp hp
    let i := 4 ^ j * a + m
    have hStart : quaternaryPrefixFloor k (j + 1) + d * 4 ^ j = 4 ^ j * a :=
      quaternaryBlock_start k j d
    have hEnd : quaternaryPrefixFloor k (j + 1) + (d + 1) * 4 ^ j = 4 ^ j * a + 4 ^ j := by
      rw [Nat.add_mul, one_mul, ← add_assoc, hStart]
    have hi : i < k := by
      apply (lt_quaternaryPrefix_iff k n i hk).mpr
      refine ⟨j, hj, d, hd, ?_, ?_⟩
      · rw [hStart]
        exact Nat.le_add_right _ _
      · rw [hEnd]
        exact Nat.add_lt_add_left hm _
    rw [Nat.sub_add_cancel (Nat.le_of_lt hj)] at hp'
    exact mem_iUnion.mpr ⟨⟨i, hi⟩, hp'⟩

/-- A proper prefix's coarse squares at different digits are disjoint. -/
theorem disjoint_planarDyadicPrefix_digitCells (o : Plane) {r : ℝ} (hr : 0 ≤ r)
    (n k : ℕ) (hk : k < 4 ^ n) {j l d e : ℕ}
    (hj : j < n) (hl : l < n)
    (hd : d < quaternaryPrefixDigit k j) (he : e < quaternaryPrefixDigit k l)
    (hne : (j, d) ≠ (l, e)) :
    Disjoint (planarDyadicCell o r (n - j) (4 * (k / 4 ^ (j + 1)) + d))
      (planarDyadicCell o r (n - l) (4 * (k / 4 ^ (l + 1)) + e)) := by
  apply disjoint_left.mpr
  intro p hp hq
  have hLeaf (s c : ℕ) (hs : s < n) (hc : c < quaternaryPrefixDigit k s)
      (hp' : p ∈ planarDyadicCell o r (n - s) (4 * (k / 4 ^ (s + 1)) + c)) :
      ∃ i < k, p ∈ planarDyadicCell o r n i ∧
        i ∈ Ico (quaternaryPrefixFloor k (s + 1) + c * 4 ^ s)
          (quaternaryPrefixFloor k (s + 1) + (c + 1) * 4 ^ s) := by
    let a := 4 * (k / 4 ^ (s + 1)) + c
    obtain ⟨m, hm, hMem⟩ := (mem_planarDyadicCell_subdivision_iff o hr (n - s) s a p).mp hp'
    let i := 4 ^ s * a + m
    have hStart : quaternaryPrefixFloor k (s + 1) + c * 4 ^ s = 4 ^ s * a :=
      quaternaryBlock_start k s c
    have hEnd : quaternaryPrefixFloor k (s + 1) + (c + 1) * 4 ^ s = 4 ^ s * a + 4 ^ s := by
      rw [Nat.add_mul, one_mul, ← add_assoc, hStart]
    have hBlock : i ∈ Ico (quaternaryPrefixFloor k (s + 1) + c * 4 ^ s)
        (quaternaryPrefixFloor k (s + 1) + (c + 1) * 4 ^ s) := by
      rw [hStart, hEnd]
      exact ⟨Nat.le_add_right _ _, Nat.add_lt_add_left hm _⟩
    refine ⟨i, (lt_quaternaryPrefix_iff k n i hk).mpr ⟨s, hs, c, hc, hBlock⟩, ?_, hBlock⟩
    rwa [Nat.sub_add_cancel (Nat.le_of_lt hs)] at hMem
  obtain ⟨i, hi, hiP, hiBlock⟩ := hLeaf j d hj hd hp
  obtain ⟨i', hi', hi'P, hi'Block⟩ := hLeaf l e hl he hq
  have hh : i = i' := by
    by_contra h
    exact Set.disjoint_left.mp (disjoint_planarDyadicCells o hr n (hi.trans hk) (hi'.trans hk) h)
      hiP hi'P
  rw [← hh] at hi'Block
  obtain ⟨h1, h2⟩ := quaternaryPrefix_digitBlock_unique k i j l d e hd he hiBlock hi'Block
  exact hne (Prod.ext h1 h2)

end MinMax.FlatTorus
