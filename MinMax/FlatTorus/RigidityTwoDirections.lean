import MinMax.FlatTorus.RigidityParityLengths

/-!
# Cost of two directions with the same parity

In the reduced lattice, two independent integer vectors in the same
class modulo two have total length at least the diagonal sum. The
vertical coordinates reduce the only short cases to two height-one
vectors, or one horizontal vector and a height-two vector.
-/

namespace MinMax.FlatTorus

open Set

private theorem one_le_horizontalLength {A x : ℝ} {m : ℤ} (hm : m ≠ 0) :
    1 ≤ reducedLatticeVectorLength A x m 0 := by
  have h : (1 : ℤ) ≤ |m| := by
    rcases le_total 0 m with h | h
    · rw [abs_of_nonneg h]; omega
    · rw [abs_of_nonpos h]; omega
  have h' : (1 : ℝ) ≤ |(m : ℝ)| := by exact_mod_cast h
  have he : reducedLatticeVectorLength A x m 0 = |(m : ℝ)| := by
    simp [reducedLatticeVectorLength, shearLength, Real.sqrt_sq_eq_abs]
  rw [he]
  exact h'

private theorem diagonal_le_two_height_one_lengths {A x : ℝ} (hA : 0 < A) (hx : x ∈ Icc 0 (1 / 2))
    {k l : ℤ} (hne : k ≠ l) (hMod : k % 2 = l % 2) :
    shearDiagonalSum A x ≤ shearLength A (x + k) + shearLength A (x + l) := by
  have hOrdered (a b : ℤ) (hab : b < a) (hPar : a % 2 = b % 2) :
      shearDiagonalSum A x ≤ shearLength A (x + a) + shearLength A (x + b) := by
    let m := (a - b) / 2
    have hSep : a - b = 2 * m := by dsimp [m]; omega
    have hM : 1 ≤ m := by omega
    have hCast : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hM
    have hm := monotoneOn_evenBalanced_shearPair hA x (show (1 : ℝ) ∈ Ici 0 by norm_num)
      (show (m : ℝ) ∈ Ici 0 from zero_le_one.trans hCast) hCast
    exact hm.trans (shearPair_balanced_even hA hx hSep)
  rcases lt_or_gt_of_ne hne with hk | hk
  · rw [add_comm]
    exact hOrdered l k hk hMod.symm
  · exact hOrdered k l hk hMod

private theorem length_of_abs_height_one (A x : ℝ) {m n : ℤ} (hn : n = 1 ∨ n = -1) :
    reducedLatticeVectorLength A x m n = shearLength A (x + (↑(n * m) : ℝ)) := by
  rcases hn with rfl | rfl
  · simp [reducedLatticeVectorLength, add_comm]
  · have h := reducedLatticeVectorLength_neg_neg A x (-m) 1
    rw [neg_neg] at h
    simpa [reducedLatticeVectorLength, add_comm] using h

private theorem even_abs_lt_four {n : ℤ} (hn : n % 2 = 0) (h : |n| < 4) : n = 0 ∨ |n| = 2 := by
  have h' := abs_lt.mp h
  rcases le_total 0 n with hn' | hn'
  · rw [abs_of_nonneg hn']; omega
  · rw [abs_of_nonpos hn']; omega

private theorem odd_abs_eq_one_or_neg_one {n : ℤ} (hn : n % 2 = 1) (h : |n| < 3) : n = 1 ∨ n = -1 := by
  obtain ⟨h₁, h₂⟩ := abs_lt.mp h
  omega

private theorem diagonal_le_of_horizontal_and_height_two {A x : ℝ} (hA : 0 < A) (hx : x ∈ Icc 0 (1 / 2))
    (hShortest : 1 ≤ x ^ 2 + A ^ 2) {m k n : ℤ} (hm : m ≠ 0) (hn : |n| = 2) :
    shearDiagonalSum A x ≤ reducedLatticeVectorLength A x m 0 + reducedLatticeVectorLength A x k n := by
  have hn' : |(n : ℝ)| = 2 := by exact_mod_cast hn
  have hV := abs_vertical_le_reducedLatticeVectorLength hA.le x k n
  rw [hn'] at hV
  exact (shearDiagonalSum_le_one_add_two_mul hA hx hShortest).trans (add_le_add (one_le_horizontalLength hm) hV)

/-- Two independent directions of the same parity have cost at least the diagonal sum. -/
theorem shearDiagonalSum_le_two_reducedLengths_of_same_parity {A x : ℝ} (hA : 0 < A)
    (hx : x ∈ Icc 0 (1 / 2)) (hShortest : 1 ≤ x ^ 2 + A ^ 2) {m₁ n₁ m₂ n₂ : ℤ}
    (hM : m₁ % 2 = m₂ % 2) (hN : n₁ % 2 = n₂ % 2) (hDet : m₁ * n₂ - m₂ * n₁ ≠ 0) :
    shearDiagonalSum A x ≤ reducedLatticeVectorLength A x m₁ n₁ + reducedLatticeVectorLength A x m₂ n₂ := by
  by_cases hLarge : 4 ≤ |n₁| + |n₂|
  · have he : (4 : ℝ) ≤ |(n₁ : ℝ)| + |(n₂ : ℝ)| := by exact_mod_cast hLarge
    calc
      _ ≤ 4 * A := shearDiagonalSum_le_four_mul hA hx hShortest
      _ ≤ |(n₁ : ℝ)| * A + |(n₂ : ℝ)| * A := by
        rw [← add_mul]
        exact mul_le_mul_of_nonneg_right he hA.le
      _ ≤ _ := add_le_add (abs_vertical_le_reducedLatticeVectorLength hA.le x m₁ n₁)
        (abs_vertical_le_reducedLatticeVectorLength hA.le x m₂ n₂)
  have hSmall : |n₁| + |n₂| < 4 := lt_of_not_ge hLarge
  rcases Int.emod_two_eq_zero_or_one n₁ with hN₁ | hN₁
  · have hN₂ : n₂ % 2 = 0 := hN.symm.trans hN₁
    have h₁ := even_abs_lt_four hN₁ (by linarith [abs_nonneg n₂] : |n₁| < 4)
    have h₂ := even_abs_lt_four hN₂ (by linarith [abs_nonneg n₁] : |n₂| < 4)
    rcases h₁ with hZero | hTwo
    · have hm : m₁ ≠ 0 := by
        intro he
        apply hDet
        simp [hZero, he]
      have hn₂ : |n₂| = 2 := h₂.resolve_left fun hn' => hDet (by simp [hZero, hn'])
      rw [hZero]
      exact diagonal_le_of_horizontal_and_height_two hA hx hShortest hm hn₂
    · have hZero : n₂ = 0 := h₂.resolve_right (fun h => (by linarith : False))
      have hm : m₂ ≠ 0 := by
        intro he
        apply hDet
        simp [hZero, he]
      rw [hZero, add_comm]
      exact diagonal_le_of_horizontal_and_height_two hA hx hShortest hm hTwo
  · have hN₂ : n₂ % 2 = 1 := hN.symm.trans hN₁
    have hAbs₁ : 1 ≤ |n₁| := by
      rcases le_total 0 n₁ with h | h
      · rw [abs_of_nonneg h]; omega
      · rw [abs_of_nonpos h]; omega
    have hAbs₂ : 1 ≤ |n₂| := by
      rcases le_total 0 n₂ with h | h
      · rw [abs_of_nonneg h]; omega
      · rw [abs_of_nonpos h]; omega
    have h₁ := odd_abs_eq_one_or_neg_one hN₁ (by linarith : |n₁| < 3)
    have h₂ := odd_abs_eq_one_or_neg_one hN₂ (by linarith : |n₂| < 3)
    have hMod (m n : ℤ) (h : n = 1 ∨ n = -1) : (n * m) % 2 = m % 2 := by
      rcases h with rfl | rfl <;> simp
    have hne : n₁ * m₁ ≠ n₂ * m₂ := by
      rcases h₁ with rfl | rfl <;> rcases h₂ with rfl | rfl <;>
        simp only [one_mul, neg_mul, mul_one, mul_neg] at hDet ⊢ <;> omega
    rw [length_of_abs_height_one A x h₁, length_of_abs_height_one A x h₂]
    exact diagonal_le_two_height_one_lengths hA hx hne ((hMod m₁ n₁ h₁).trans (hM.trans (hMod m₂ n₂ h₂).symm))

end MinMax.FlatTorus
