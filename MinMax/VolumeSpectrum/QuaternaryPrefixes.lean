import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Algebra.Order.Floor.Semifield
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Order.Interval.Set.Basic
import Mathlib.Topology.UnitInterval
import Mathlib.Tactic.Ring

/-!
# Prefixes in a sequence of spatial subdivisions

Four children of a square at each spatial subdivision give a quaternary
ordering. An initial segment of the finest cells consists of at most three
full subtrees at each depth.
-/

namespace MinMax

open Set
open scoped unitInterval

/-- Round the endpoint of a prefix down to a block boundary. -/
def quaternaryPrefixFloor (k j : ℕ) : ℕ := k / 4 ^ j * 4 ^ j

/-- The number of blocks of length `4^j` at this depth in the prefix. -/
def quaternaryPrefixDigit (k j : ℕ) : ℕ := (k / 4 ^ j) % 4

theorem quaternaryPrefixDigit_le_three (k j : ℕ) :
    quaternaryPrefixDigit k j ≤ 3 := Nat.le_of_lt_succ (Nat.mod_lt _ (by decide))

theorem quaternaryPrefixFloor_succ_add_digit (k j : ℕ) :
    quaternaryPrefixFloor k (j + 1) + quaternaryPrefixDigit k j * 4 ^ j =
      quaternaryPrefixFloor k j := by
  unfold quaternaryPrefixFloor quaternaryPrefixDigit
  rw [show k / 4 ^ (j + 1) = (k / 4 ^ j) / 4 by rw [Nat.div_div_eq_div_mul, pow_succ]]
  rw [pow_succ]
  calc
    _ = ((k / 4 ^ j) % 4 + 4 * ((k / 4 ^ j) / 4)) * 4 ^ j := by ring
    _ = _ := by rw [Nat.mod_add_div]

private theorem quaternaryPrefixFloor_le (k j : ℕ) : quaternaryPrefixFloor k j ≤ k :=
  Nat.div_mul_le_self _ _

private theorem quaternaryPrefixFloor_succ_le (k j : ℕ) :
    quaternaryPrefixFloor k (j + 1) ≤ quaternaryPrefixFloor k j := by
  rw [← quaternaryPrefixFloor_succ_add_digit k j]
  exact Nat.le_add_right _ _

private theorem mem_Ico_quaternaryPrefixFloor_iff (k n i : ℕ) :
    i ∈ Ico (quaternaryPrefixFloor k n) k ↔
      ∃ j < n, i ∈ Ico (quaternaryPrefixFloor k (j + 1)) (quaternaryPrefixFloor k j) := by
  induction n with
  | zero => simp [quaternaryPrefixFloor]
  | succ n ih =>
      constructor
      · intro hi
        by_cases hn : quaternaryPrefixFloor k n ≤ i
        · obtain ⟨j, hj, hji⟩ := ih.mp ⟨hn, hi.2⟩
          exact ⟨j, Nat.lt_succ_of_lt hj, hji⟩
        · exact ⟨n, Nat.lt_succ_self n, hi.1, lt_of_not_ge hn⟩
      · rintro ⟨j, hj, hi⟩
        rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hj) with hj | he
        · have hi' := ih.mpr ⟨j, hj, hi⟩
          exact ⟨(quaternaryPrefixFloor_succ_le k n).trans hi'.1, hi'.2⟩
        · subst j
          exact ⟨hi.1, hi.2.trans_le (quaternaryPrefixFloor_le k n)⟩

/-- An initial segment is covered exactly by the aligned blocks determined
by its quaternary digits. At each size there are at most three blocks. -/
theorem lt_quaternaryPrefix_iff (k n i : ℕ) (hk : k < 4 ^ n) :
    i < k ↔ ∃ j < n, ∃ d < quaternaryPrefixDigit k j,
      i ∈ Ico (quaternaryPrefixFloor k (j + 1) + d * 4 ^ j)
        (quaternaryPrefixFloor k (j + 1) + (d + 1) * 4 ^ j) := by
  have hZero : quaternaryPrefixFloor k n = 0 := by
    rw [quaternaryPrefixFloor, Nat.div_eq_of_lt hk, zero_mul]
  have hBand := mem_Ico_quaternaryPrefixFloor_iff k n i
  rw [hZero] at hBand
  simp only [mem_Ico, zero_le, true_and] at hBand
  rw [hBand]
  constructor
  · rintro ⟨j, hj, hLo, hHi⟩
    let a := quaternaryPrefixFloor k (j + 1)
    let q := 4 ^ j
    let d := (i - a) / q
    have hq : 0 < q := by dsimp [q]; positivity
    change a ≤ i at hLo
    have hHi' : i < a + quaternaryPrefixDigit k j * q := by
      rw [quaternaryPrefixFloor_succ_add_digit]
      exact hHi
    have hSub : i - a + a = i := Nat.sub_add_cancel hLo
    have hD : d < quaternaryPrefixDigit k j := by
      apply (Nat.div_lt_iff_lt_mul hq).mpr
      omega
    refine ⟨j, hj, d, hD, ?_, ?_⟩
    · have h := Nat.div_mul_le_self (i - a) q
      change d * q ≤ i - a at h
      change a + d * q ≤ i
      omega
    · have hRem := Nat.mod_add_div (i - a) q
      have hLt := Nat.mod_lt (i - a) hq
      change (i - a) % q + q * d = i - a at hRem
      change i < a + (d + 1) * q
      rw [Nat.add_mul, one_mul, Nat.mul_comm d q]
      omega
  · rintro ⟨j, hj, d, hd, hLo, hHi⟩
    refine ⟨j, hj, le_trans (Nat.le_add_right _ _) hLo, hHi.trans_le ?_⟩
    rw [← quaternaryPrefixFloor_succ_add_digit k j]
    exact Nat.add_le_add_left (Nat.mul_le_mul_right _ (Nat.succ_le_of_lt hd)) _

/-- An index in a proper prefix belongs to at most one of its digit blocks. -/
theorem quaternaryPrefix_digitBlock_unique (k i j l d e : ℕ)
    (hd : d < quaternaryPrefixDigit k j) (he : e < quaternaryPrefixDigit k l)
    (hj : i ∈ Ico (quaternaryPrefixFloor k (j + 1) + d * 4 ^ j)
      (quaternaryPrefixFloor k (j + 1) + (d + 1) * 4 ^ j))
    (hl : i ∈ Ico (quaternaryPrefixFloor k (l + 1) + e * 4 ^ l)
      (quaternaryPrefixFloor k (l + 1) + (e + 1) * 4 ^ l)) :
    j = l ∧ d = e := by
  have hBand (a b : ℕ) (hb : b < quaternaryPrefixDigit k a)
      (ha : i ∈ Ico (quaternaryPrefixFloor k (a + 1) + b * 4 ^ a)
        (quaternaryPrefixFloor k (a + 1) + (b + 1) * 4 ^ a)) :
      i ∈ Ico (quaternaryPrefixFloor k (a + 1)) (quaternaryPrefixFloor k a) := by
    refine ⟨(Nat.le_add_right _ _).trans ha.1, ha.2.trans_le ?_⟩
    rw [← quaternaryPrefixFloor_succ_add_digit k a]
    exact Nat.add_le_add_left (Nat.mul_le_mul_right _ (Nat.succ_le_of_lt hb)) _
  have hAnti : Antitone (quaternaryPrefixFloor k) :=
    antitone_nat_of_succ_le (quaternaryPrefixFloor_succ_le k)
  have hJ := hBand j d hd hj
  have hL := hBand l e he hl
  have hEq : j = l := by
    rcases lt_trichotomy j l with h | h | h
    · exact (Nat.lt_irrefl i (hL.2.trans_le ((hAnti (Nat.succ_le_of_lt h)).trans hJ.1))).elim
    · exact h
    · exact (Nat.lt_irrefl i (hJ.2.trans_le ((hAnti (Nat.succ_le_of_lt h)).trans hL.1))).elim
  subst l
  refine ⟨rfl, ?_⟩
  rcases lt_trichotomy d e with h | h | h
  · have hLe := Nat.add_le_add_left (Nat.mul_le_mul_right (4 ^ j) (Nat.succ_le_of_lt h))
      (quaternaryPrefixFloor k (j + 1))
    exact (Nat.lt_irrefl i (hj.2.trans_le (hLe.trans hl.1))).elim
  · exact h
  · have hLe := Nat.add_le_add_left (Nat.mul_le_mul_right (4 ^ j) (Nat.succ_le_of_lt h))
      (quaternaryPrefixFloor k (j + 1))
    exact (Nat.lt_irrefl i (hl.2.trans_le (hLe.trans hj.1))).elim

/-- At most three blocks at every depth of a dyadic square subdivision
have a total side-length budget of three times the starting scale. -/
theorem quaternaryPrefix_sideLengthBudget (n : ℕ) {r : ℝ} (hr : 0 ≤ r) :
    (∑ j ∈ Finset.range n, (3 * r) / (2 : ℝ) / 2 ^ j) ≤ 3 * r := by
  calc
    _ ≤ ∑' j : ℕ, (3 * r) / (2 : ℝ) / 2 ^ j :=
      (summable_geometric_two' (3 * r)).sum_le_tsum _ (fun _ _ => by positivity)
    _ = _ := tsum_geometric_two' (3 * r)

/-- The actual digit-selected square side lengths have total at most three
times the starting side length. -/
theorem sum_quaternaryPrefix_digitSideLengths_le (n k : ℕ) {r : ℝ} (hr : 0 ≤ r) :
    (∑ i : Σ j : Fin n, Fin (quaternaryPrefixDigit k j.val),
      r / (2 : ℝ) ^ (n - i.1.val)) ≤ 3 * r := by
  calc
    _ = ∑ j : Fin n, (quaternaryPrefixDigit k j.val : ℝ) * (r / (2 : ℝ) ^ (n - j.val)) := by
      rw [Fintype.sum_sigma]
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    _ ≤ ∑ j : Fin n, (3 : ℝ) * (r / (2 : ℝ) ^ (n - j.val)) :=
      Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_right
        (by exact_mod_cast quaternaryPrefixDigit_le_three k j.val)
        (div_nonneg hr (by positivity))
    _ = ∑ j ∈ Finset.range n, (3 : ℝ) * (r / (2 : ℝ) ^ (n - (n - 1 - j))) := by
      exact (Fin.sum_univ_eq_sum_range (fun j : ℕ => (3 : ℝ) * (r / (2 : ℝ) ^ (n - j))) n).trans
        (Finset.sum_range_reflect (fun j => (3 : ℝ) * (r / (2 : ℝ) ^ (n - j))) n).symm
    _ = ∑ j ∈ Finset.range n, (3 * r) / (2 : ℝ) / 2 ^ j := by
      apply Finset.sum_congr rfl
      intro j hj
      have hEq : n - (n - 1 - j) = j + 1 := by have hj' := Finset.mem_range.mp hj; omega
      rw [hEq, pow_succ, div_div]
      ring
    _ ≤ _ := quaternaryPrefix_sideLengthBudget n hr

/-- At depth `n`, the prefix at a parameter contains every complete
parameter interval of length `4⁻ⁿ` before that parameter. -/
noncomputable def quaternaryParameterIndex (n : ℕ) (t : I) : ℕ :=
  Nat.floor ((4 : ℝ) ^ n * (t : ℝ))

theorem quaternaryParameterIndex_le (n : ℕ) (t : I) :
    quaternaryParameterIndex n t ≤ 4 ^ n := by
  apply Nat.floor_le_of_le
  rw [Nat.cast_pow, Nat.cast_ofNat]
  exact mul_le_of_le_one_right (by positivity) t.property.2

@[simp] theorem quaternaryParameterIndex_zero (n : ℕ) :
    quaternaryParameterIndex n 0 = 0 := by
  simp [quaternaryParameterIndex]

@[simp] theorem quaternaryParameterIndex_one (n : ℕ) :
    quaternaryParameterIndex n 1 = 4 ^ n := by
  change Nat.floor ((4 : ℝ) ^ n * 1) = 4 ^ n
  have hCast : ((4 ^ n : ℕ) : ℝ) = (4 : ℝ) ^ n := by norm_cast
  rw [mul_one, ← hCast, Nat.floor_natCast]

/-- Dividing the refined prefix index by four recovers its parent index. -/
theorem quaternaryParameterIndex_succ_div_four (n : ℕ) (t : I) :
    quaternaryParameterIndex (n + 1) t / 4 = quaternaryParameterIndex n t := by
  unfold quaternaryParameterIndex
  rw [← Nat.floor_div_ofNat, pow_succ]
  congr 1
  ring

/-- Two parameters separated by less than a mesh interval differ by at most
one prefix index in the indicated direction. -/
theorem quaternaryParameterIndex_le_succ_of_dist_lt (n : ℕ) (s t : I)
    (h : dist s t < 1 / (4 : ℝ) ^ n) :
    quaternaryParameterIndex n s ≤ quaternaryParameterIndex n t + 1 := by
  let q := (4 : ℝ) ^ n
  have hq : 0 < q := by dsimp [q]; positivity
  have hDiff : |(s : ℝ) - (t : ℝ)| < 1 / q := by
    simpa only [Subtype.dist_eq, Real.dist_eq, q] using h
  have hScaled : q * (s : ℝ) - q * (t : ℝ) < 1 := by
    rw [← mul_sub, mul_comm q]
    exact (lt_div_iff₀ hq).mp ((le_abs_self _).trans_lt hDiff)
  have hS : (quaternaryParameterIndex n s : ℝ) ≤ q * (s : ℝ) :=
    Nat.floor_le (mul_nonneg hq.le s.property.1)
  have hT : q * (t : ℝ) < (quaternaryParameterIndex n t : ℝ) + 1 :=
    Nat.lt_floor_add_one _
  have hIndex : quaternaryParameterIndex n s < quaternaryParameterIndex n t + 2 := by
    exact_mod_cast (show (quaternaryParameterIndex n s : ℝ) <
      (quaternaryParameterIndex n t : ℝ) + 2 by linarith only [hS, hT, hScaled])
  omega

end MinMax
