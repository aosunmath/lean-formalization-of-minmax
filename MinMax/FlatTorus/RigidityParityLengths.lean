import MinMax.FlatTorus.RigidityShear

/-!
# Shortest vectors in the three nonzero parity classes

In a reduced lattice with basis `(1,0)` and `(x,A)`, the shortest
vectors in the three nonzero classes modulo two are represented by
`u`, `v`, and `v - u`. These estimates enter the five-point calculation.
-/

namespace MinMax.FlatTorus

open Set

/-- The length of the integer-coordinate vector `m u + n v` in a reduced basis. -/
noncomputable def reducedLatticeVectorLength (A x : ℝ) (m n : ℤ) : ℝ :=
  shearLength ((n : ℝ) * A) ((m : ℝ) + (n : ℝ) * x)

@[simp] theorem reducedLatticeVectorLength_neg_neg (A x : ℝ) (m n : ℤ) :
    reducedLatticeVectorLength A x (-m) (-n) = reducedLatticeVectorLength A x m n := by
  unfold reducedLatticeVectorLength
  push_cast
  rw [show -(m : ℝ) + -(n : ℝ) * x = -((m : ℝ) + (n : ℝ) * x) by ring, shearLength_neg]
  simp [shearLength, neg_mul]

theorem abs_vertical_le_reducedLatticeVectorLength {A : ℝ} (hA : 0 ≤ A) (x : ℝ) (m n : ℤ) :
    |(n : ℝ)| * A ≤ reducedLatticeVectorLength A x m n := by
  apply (sq_le_sq₀ (mul_nonneg (abs_nonneg _) hA) (shearLength_nonneg _ _)).mp
  change (|(n : ℝ)| * A) ^ 2 ≤ (shearLength ((n : ℝ) * A) ((m : ℝ) + (n : ℝ) * x)) ^ 2
  unfold shearLength
  rw [Real.sq_sqrt (by positivity), mul_pow, sq_abs, mul_pow]
  exact le_add_of_nonneg_left (sq_nonneg _)

private theorem abs_horizontal_le_reducedLatticeVectorLength (A x : ℝ) (m n : ℤ) :
    |(m : ℝ) + (n : ℝ) * x| ≤ reducedLatticeVectorLength A x m n := by
  apply (sq_le_sq₀ (abs_nonneg _) (shearLength_nonneg _ _)).mp
  unfold shearLength
  rw [sq_abs, Real.sq_sqrt (by positivity)]
  exact le_add_of_nonneg_right (sq_nonneg _)

private theorem three_quarters_le_height_sq {A x : ℝ} (hx : x ∈ Icc 0 (1 / 2))
    (h : 1 ≤ x ^ 2 + A ^ 2) : 3 / 4 ≤ A ^ 2 := by
  have hxSq := (sq_le_sq₀ hx.1 (by norm_num : (0 : ℝ) ≤ 1 / 2)).mpr hx.2
  linarith

private theorem int_abs_cast (n : ℤ) : ((|n| : ℤ) : ℝ) = |(n : ℝ)| := by exact_mod_cast (rfl : |n| = |n|)

/-- The horizontal basis vector is shortest in its nonzero parity class. -/
theorem one_le_reducedLatticeVectorLength_of_horizontal_parity {A x : ℝ} (hA : 0 < A)
    (hx : x ∈ Icc 0 (1 / 2)) (hShortest : 1 ≤ x ^ 2 + A ^ 2)
    {m n : ℤ} (hm : m % 2 = 1) (hn : n % 2 = 0) : 1 ≤ reducedLatticeVectorLength A x m n := by
  by_cases hZero : n = 0
  · subst n
    have hmAbs : 1 ≤ |m| := by
      rcases le_total 0 m with h | h
      · rw [abs_of_nonneg h]; omega
      · rw [abs_of_nonpos h]; omega
    have hmReal : (1 : ℝ) ≤ |(m : ℝ)| := by rw [← int_abs_cast]; exact_mod_cast hmAbs
    exact hmReal.trans (by simpa using abs_horizontal_le_reducedLatticeVectorLength A x m 0)
  · have hnAbs : 2 ≤ |n| := by
      rcases le_total 0 n with h | h
      · rw [abs_of_nonneg h]; omega
      · rw [abs_of_nonpos h]; omega
    have hNReal : (2 : ℝ) ≤ |(n : ℝ)| := by rw [← int_abs_cast]; exact_mod_cast hnAbs
    have hHalf : (1 / 2 : ℝ) ≤ A := (sq_le_sq₀ (by norm_num) hA.le).mp (by
      linarith [three_quarters_le_height_sq hx hShortest])
    calc
      1 ≤ 2 * A := by linarith
      _ ≤ |(n : ℝ)| * A := mul_le_mul_of_nonneg_right hNReal hA.le
      _ ≤ _ := abs_vertical_le_reducedLatticeVectorLength hA.le x m n

private theorem shearLength_le_of_abs_le (A : ℝ) {a b : ℝ} (h : |a| ≤ |b|) :
    shearLength A a ≤ shearLength A b := by
  apply Real.sqrt_le_sqrt
  have hsq := (sq_le_sq₀ (abs_nonneg a) (abs_nonneg b)).mpr h
  rw [sq_abs, sq_abs] at hsq
  exact add_le_add_left hsq _

private theorem reducedLatticeVectorLength_one_snd (A x : ℝ) (m : ℤ) :
    reducedLatticeVectorLength A x m 1 = shearLength A (x + m) := by
  simp [reducedLatticeVectorLength, add_comm]

private theorem abs_self_le_abs_add_integer {x : ℝ} (hx : x ∈ Icc 0 (1 / 2)) (m : ℤ) :
    |x| ≤ |x + m| := by
  rw [abs_of_nonneg hx.1]
  rcases lt_trichotomy m 0 with hm | rfl | hm
  · have hm' : (m : ℝ) ≤ -1 := by exact_mod_cast (show m ≤ -1 by omega)
    exact (show x ≤ -(x + (m : ℝ)) by linarith [hx.2]).trans (neg_le_abs _)
  · simpa using le_abs_self x
  · have hm' : (1 : ℝ) ≤ m := by exact_mod_cast (show 1 ≤ m by omega)
    exact (show x ≤ x + (m : ℝ) by linarith).trans (le_abs_self _)

private theorem abs_sub_one_le_abs_add_odd {x : ℝ} (hx : x ∈ Icc 0 (1 / 2)) {m : ℤ}
    (hm : m % 2 = 1) : |x - 1| ≤ |x + m| := by
  rw [abs_of_nonpos (by linarith [hx.2] : x - 1 ≤ 0)]
  rcases le_total m 0 with h | h
  · have hm' : (m : ℝ) ≤ -1 := by exact_mod_cast (show m ≤ -1 by omega)
    exact (show -(x - 1) ≤ -(x + (m : ℝ)) by linarith).trans (neg_le_abs _)
  · have hm' : (1 : ℝ) ≤ m := by exact_mod_cast (show 1 ≤ m by omega)
    exact (show -(x - 1) ≤ x + (m : ℝ) by linarith [hx.1]).trans (le_abs_self _)

private theorem shearLength_x_le_three_mul_height {A x : ℝ} (hA : 0 < A) (hx : x ∈ Icc 0 (1 / 2))
    (hShortest : 1 ≤ x ^ 2 + A ^ 2) : shearLength A x ≤ 3 * A := by
  apply (sq_le_sq₀ (shearLength_nonneg A x) (by positivity)).mp
  unfold shearLength
  rw [Real.sq_sqrt (by positivity)]
  have hxSq := (sq_le_sq₀ hx.1 (by norm_num : (0 : ℝ) ≤ 1 / 2)).mpr hx.2
  nlinarith only [hxSq, three_quarters_le_height_sq hx hShortest]

private theorem shearLength_x_sub_one_le_three_mul_height {A x : ℝ} (hA : 0 < A) (hx : x ∈ Icc 0 (1 / 2))
    (hShortest : 1 ≤ x ^ 2 + A ^ 2) : shearLength A (x - 1) ≤ 3 * A := by
  apply (sq_le_sq₀ (shearLength_nonneg A (x - 1)) (by positivity)).mp
  unfold shearLength
  rw [Real.sq_sqrt (by positivity)]
  have hxSq := (sq_le_sq₀ (by linarith [hx.2] : 0 ≤ 1 - x) zero_le_one).mpr (by linarith [hx.1])
  nlinarith only [hxSq, three_quarters_le_height_sq hx hShortest]

private theorem int_eq_one_or_neg_one_of_odd_of_abs_lt_three {n : ℤ} (hn : n % 2 = 1) (hAbs : |n| < 3) :
    n = 1 ∨ n = -1 := by
  obtain ⟨h₁, h₂⟩ := abs_lt.mp hAbs
  omega

/-- The second basis vector gives the lower bound in the parity class with odd vertical coordinate
and even horizontal coordinate. The same inequality holds for any horizontal parity. -/
theorem shearLength_le_reducedLatticeVectorLength_of_odd_vertical {A x : ℝ} (hA : 0 < A)
    (hx : x ∈ Icc 0 (1 / 2)) (hShortest : 1 ≤ x ^ 2 + A ^ 2)
    {m n : ℤ} (hn : n % 2 = 1) : shearLength A x ≤ reducedLatticeVectorLength A x m n := by
  by_cases hAbs : (3 : ℤ) ≤ |n|
  · have hNReal : (3 : ℝ) ≤ |(n : ℝ)| := by rw [← int_abs_cast]; exact_mod_cast hAbs
    exact (shearLength_x_le_three_mul_height hA hx hShortest).trans
      ((mul_le_mul_of_nonneg_right hNReal hA.le).trans (abs_vertical_le_reducedLatticeVectorLength hA.le x m n))
  rcases int_eq_one_or_neg_one_of_odd_of_abs_lt_three hn (lt_of_not_ge hAbs) with hn' | hn'
  · rw [hn', reducedLatticeVectorLength_one_snd]
    exact shearLength_le_of_abs_le A (abs_self_le_abs_add_integer hx m)
  · rw [← reducedLatticeVectorLength_neg_neg, hn', neg_neg, reducedLatticeVectorLength_one_snd]
    exact shearLength_le_of_abs_le A (abs_self_le_abs_add_integer hx (-m))

/-- The vector `v-u` is shortest in the class with both coordinates odd. -/
theorem shearLength_sub_one_le_reducedLatticeVectorLength_of_odd_coordinates {A x : ℝ} (hA : 0 < A)
    (hx : x ∈ Icc 0 (1 / 2)) (hShortest : 1 ≤ x ^ 2 + A ^ 2)
    {m n : ℤ} (hm : m % 2 = 1) (hn : n % 2 = 1) :
    shearLength A (x - 1) ≤ reducedLatticeVectorLength A x m n := by
  by_cases hAbs : (3 : ℤ) ≤ |n|
  · have hNReal : (3 : ℝ) ≤ |(n : ℝ)| := by rw [← int_abs_cast]; exact_mod_cast hAbs
    exact (shearLength_x_sub_one_le_three_mul_height hA hx hShortest).trans
      ((mul_le_mul_of_nonneg_right hNReal hA.le).trans (abs_vertical_le_reducedLatticeVectorLength hA.le x m n))
  rcases int_eq_one_or_neg_one_of_odd_of_abs_lt_three hn (lt_of_not_ge hAbs) with hn' | hn'
  · rw [hn', reducedLatticeVectorLength_one_snd]
    exact shearLength_le_of_abs_le A (abs_sub_one_le_abs_add_odd hx hm)
  · rw [← reducedLatticeVectorLength_neg_neg, hn', neg_neg, reducedLatticeVectorLength_one_snd]
    exact shearLength_le_of_abs_le A (abs_sub_one_le_abs_add_odd hx (by omega : (-m) % 2 = 1))

/-- The three nonzero parity classes together cost strictly more than the two diagonals. -/
theorem shearDiagonalSum_lt_threeParityLengths {A x : ℝ} (hA : 0 < A)
    (hx : x ∈ Icc 0 (1 / 2)) (hShortest : 1 ≤ x ^ 2 + A ^ 2)
    {m₀ n₀ m₁ n₁ m₂ n₂ : ℤ} (hm₀ : m₀ % 2 = 1) (hn₀ : n₀ % 2 = 0)
    (hn₁ : n₁ % 2 = 1) (hm₂ : m₂ % 2 = 1) (hn₂ : n₂ % 2 = 1) :
    shearDiagonalSum A x < reducedLatticeVectorLength A x m₀ n₀ + reducedLatticeVectorLength A x m₁ n₁ +
      reducedLatticeVectorLength A x m₂ n₂ := by
  have hDominates : x < shearLength A x := by
    apply (sq_lt_sq₀ hx.1 (shearLength_nonneg A x)).mp
    unfold shearLength
    rw [Real.sq_sqrt (by positivity)]
    exact lt_add_of_pos_right _ (sq_pos_of_pos hA)
  have hStrict : shearLength A (x + 1) < 1 + shearLength A x := by
    apply (sq_lt_sq₀ (shearLength_nonneg A (x + 1)) (add_nonneg zero_le_one (shearLength_nonneg A x))).mp
    unfold shearLength at *
    have hX := Real.sq_sqrt (by positivity : 0 ≤ x ^ 2 + A ^ 2)
    rw [Real.sq_sqrt (by positivity)]
    nlinarith only [hX, hDominates]
  have h₀ := one_le_reducedLatticeVectorLength_of_horizontal_parity hA hx hShortest hm₀ hn₀
  have h₁ := shearLength_le_reducedLatticeVectorLength_of_odd_vertical (m := m₁) hA hx hShortest hn₁
  have h₂ := shearLength_sub_one_le_reducedLatticeVectorLength_of_odd_coordinates hA hx hShortest hm₂ hn₂
  unfold shearDiagonalSum
  linarith only [hStrict, h₀, h₁, h₂]

end MinMax.FlatTorus
