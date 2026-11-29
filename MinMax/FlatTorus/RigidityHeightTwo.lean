import MinMax.FlatTorus.RigidityBalancedCosts
import MinMax.FlatTorus.RigidityDirectionFamilies

/-!
# The height-two lines for the rigidity appendix

The two types of height-two families lie above the three lines of slope
one third. A balanced minimizing pair realizes every index of a progression.
-/

namespace MinMax.FlatTorus.DirectionFamily

open Set PrimitiveDirection

theorem admissible_two_heightOne_iff (ρ : ℕ) {k l : ℤ} (hkl : l ≤ k) :
    Admissible (List.replicate ρ unitHorizontal ++ [heightOne k, heightOne l]) ↔
      ρ % 2 = (k - l).toNat % 2 := by
  have hH : horizontalSum (List.replicate ρ unitHorizontal ++ [heightOne k, heightOne l]) =
      (ρ : ℤ) + (k + l) := by
    rw [horizontalSum_replicate_append]
    simp [horizontalSum, heightOne]
  have hV : height (List.replicate ρ unitHorizontal ++ [heightOne k, heightOne l]) = 2 := by
    simp [height_append, heightOne]
  have hCast : ((k - l).toNat : ℤ) = k - l := Int.toNat_of_nonneg (sub_nonneg.mpr hkl)
  constructor
  · rintro ⟨⟨s, hs⟩, _⟩
    rw [hH] at hs
    omega
  · intro hMod
    rw [Admissible, hH, hV]
    exact ⟨⟨((ρ : ℤ) + (k + l)) / 2, by omega⟩, ⟨1, by decide⟩⟩

private theorem odd_index_of_height_two {e : PrimitiveDirection} (he : e.vertical = 2) :
    e.horizontal % 2 = 1 := by
  have h := e.coprime
  rw [he, Nat.coprime_two_right] at h
  obtain ⟨t, ht⟩ := h
  omega

private theorem odd_horizontal_count_of_admissible_height_two (ρ : ℕ) {e : PrimitiveDirection}
    (he : e.vertical = 2) (h : Admissible (List.replicate ρ unitHorizontal ++ [e])) : ρ % 2 = 1 := by
  have hOdd := odd_index_of_height_two he
  obtain ⟨s, hs⟩ := h.1
  rw [horizontalSum_replicate_append] at hs
  simp only [horizontalSum, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero] at hs
  omega

private theorem shearLength_height_two_le_of_odd (A x : ℝ) (hx : x ∈ Icc 0 (1 / 2))
    {k : ℤ} (hk : k % 2 = 1) : shearLength (2 * A) (2 * x - 1) ≤ shearLength (2 * A) (k + 2 * x) := by
  apply shearLength_le_of_abs_le (2 * A)
  rw [abs_of_nonpos (by linarith [hx.2] : 2 * x - 1 ≤ 0), neg_sub]
  rcases le_or_gt k 0 with h | h
  · have hk₀ : (k : ℝ) ≤ -1 := by exact_mod_cast (show k ≤ -1 by omega)
    exact (show 1 - 2 * x ≤ -((k : ℝ) + 2 * x) by linarith).trans (neg_le_abs _)
  · have hk₁ : (1 : ℝ) ≤ k := by exact_mod_cast (show 1 ≤ k by omega)
    exact (show 1 - 2 * x ≤ (k : ℝ) + 2 * x by linarith [hx.1]).trans (le_abs_self _)

theorem cost_sub_pointIndex_div_three_two_heightOne (A x : ℝ) (ρ : ℕ) {k l : ℤ} (hkl : l ≤ k) :
    let r := List.replicate ρ unitHorizontal ++ [heightOne k, heightOne l]
    cost A x r - (pointIndex r : ℝ) / 3 = shearPairCost A x k l := by
  intro r
  dsimp [r]
  rw [cost_two_heightOne, pointIndex_two_heightOne ρ hkl]
  have hCast : ((k - l).toNat : ℝ) = ((k - l : ℤ) : ℝ) := by
    exact_mod_cast (Int.toNat_of_nonneg (sub_nonneg.mpr hkl))
  simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, hCast, shearPairCost]
  ring

theorem pointIndex_mod_six_two_heightOne (ρ : ℕ) {k l : ℤ} (hkl : l ≤ k)
    (h : Admissible (List.replicate ρ unitHorizontal ++ [heightOne k, heightOne l])) :
    pointIndex (List.replicate ρ unitHorizontal ++ [heightOne k, heightOne l]) % 6 =
      (4 * ((k - l).toNat % 3) + 2) % 6 := by
  rw [pointIndex_two_heightOne ρ hkl]
  have hρ := (admissible_two_heightOne_iff ρ hkl).mp h
  omega

/-- In height two the lattice index has one of three residues, and the cost
lies above the corresponding residue line. -/
theorem exists_unique_height_two_residue {A x : ℝ} (hA : 0 < A) (hx : x ∈ Icc 0 (1 / 2))
    (hShortest : 1 ≤ x ^ 2 + A ^ 2) {r : List PrimitiveDirection} (hr : Admissible r) (h : height r = 2) :
    ∃! j : Fin 3, pointIndex r % 6 = (4 * j.val + 2) % 6 ∧
      (pointIndex r : ℝ) / 3 + shearResidueCost A x j ≤ cost A x r := by
  have hUnique (j : Fin 3) (hj : pointIndex r % 6 = (4 * j.val + 2) % 6)
      (i : Fin 3) (hi : pointIndex r % 6 = (4 * i.val + 2) % 6 ∧
        (pointIndex r : ℝ) / 3 + shearResidueCost A x i ≤ cost A x r) : i = j := by
    exact Fin.ext (by have := j.isLt; have := i.isLt; omega)
  rcases exists_perm_of_height_eq_two h with ⟨ρ, e, he, hp⟩ | ⟨ρ, k, l, hkl, hp⟩
  · have hAdm : Admissible (List.replicate ρ unitHorizontal ++ [e]) := by
      unfold Admissible
      rwa [← horizontalSum_perm hp, ← height_perm hp]
    have hρ := odd_horizontal_count_of_admissible_height_two ρ he hAdm
    have hIndex := (pointIndex_perm hp).trans (pointIndex_one_heightTwo ρ he)
    have hCost := (cost_perm A x hp).trans (cost_one_heightTwo A x ρ he)
    have hi : pointIndex r % 6 = (4 * (2 : Fin 3).val + 2) % 6 := by
      rw [hIndex]
      change (3 * ρ + 1) % 6 = 4
      omega
    refine ⟨2, ⟨hi, ?_⟩, hUnique 2 hi⟩
    have hβ := shearResidueCost_le_pairCost hA hx (k := 1) (l := -1) (by norm_num)
      (show (1 - (-1 : ℤ)).toNat % 3 = (2 : Fin 3).val by decide)
    have hβ' : shearResidueCost A x 2 ≤ shearDiagonalSum A x - 4 / 3 := by
      norm_num [shearPairCost, shearDiagonalSum, sub_eq_add_neg] at hβ ⊢
      exact hβ
    have hLen := shearLength_height_two_le_of_odd A x hx (odd_index_of_height_two he)
    have hDiag := shearDiagonalSum_le_one_add_doubleVector hA hx hShortest
    rw [hIndex, hCost]
    push_cast
    linarith only [hβ', hLen, hDiag]
  · let q := List.replicate ρ unitHorizontal ++ [heightOne k, heightOne l]
    have hAdm : Admissible q := by
      unfold Admissible
      rwa [← horizontalSum_perm hp, ← height_perm hp]
    let j : Fin 3 := ⟨(k - l).toNat % 3, Nat.mod_lt _ (by decide)⟩
    have hi : pointIndex r % 6 = (4 * j.val + 2) % 6 := by
      rw [pointIndex_perm hp]
      exact pointIndex_mod_six_two_heightOne ρ hkl hAdm
    refine ⟨j, ⟨hi, ?_⟩, hUnique j hi⟩
    have hβ := shearResidueCost_le_pairCost hA hx hkl (j := j) rfl
    have hCost : cost A x q - (pointIndex q : ℝ) / 3 = shearPairCost A x k l :=
      cost_sub_pointIndex_div_three_two_heightOne A x ρ hkl
    rw [pointIndex_perm hp, cost_perm A x hp]
    change (pointIndex q : ℝ) / 3 + shearResidueCost A x j ≤ cost A x q
    linarith only [hCost, hβ]

/-- A minimizing pair realizes the complete progression of its height-two line. -/
theorem exists_heightTwo_progression (A x : ℝ) (j : Fin 3) :
    ∃ d n : ℕ, n % 3 = j.val ∧ d % 6 = (4 * j.val + 2) % 6 ∧ d ≤ n + 5 ∧
      (2 * (n : ℝ) - 2) / 3 ≤ shearResidueCost A x j ∧
      ∀ t : ℕ, ∃ r : List PrimitiveDirection, Admissible r ∧ height r = 2 ∧ pointIndex r = d + 6 * t ∧
        cost A x r = ((d + 6 * t : ℕ) : ℝ) / 3 + shearResidueCost A x j := by
  obtain ⟨k, l, hkl, hMod, hCost⟩ := exists_shearPairCost_eq_shearResidueCost A x j
  let n := (k - l).toNat
  let d := 3 * (n % 2) + n + 2
  have hCast : (n : ℝ) = ((k - l : ℤ) : ℝ) := by
    exact_mod_cast (Int.toNat_of_nonneg (sub_nonneg.mpr hkl))
  refine ⟨d, n, hMod, ?_, by dsimp [d]; omega, ?_, fun t => ?_⟩
  · change n % 3 = j.val at hMod
    dsimp only [d]
    omega
  · rw [hCast, ← hCost]
    exact linear_le_shearPairCost A x k l
  · let ρ := n % 2 + 2 * t
    let r := List.replicate ρ unitHorizontal ++ [heightOne k, heightOne l]
    have hr : Admissible r := (admissible_two_heightOne_iff ρ hkl).mpr (by dsimp [ρ, n]; omega)
    have hIndex : pointIndex r = d + 6 * t := by
      rw [pointIndex_two_heightOne ρ hkl]
      dsimp [ρ, d, n]
      omega
    have hEq : cost A x r - (pointIndex r : ℝ) / 3 = shearPairCost A x k l :=
      cost_sub_pointIndex_div_three_two_heightOne A x ρ hkl
    rw [hIndex, hCost] at hEq
    exact ⟨r, hr, by simp [r, height_append, heightOne], hIndex, by linarith only [hEq]⟩

end MinMax.FlatTorus.DirectionFamily
