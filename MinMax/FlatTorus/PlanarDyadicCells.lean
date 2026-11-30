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

end MinMax.FlatTorus
