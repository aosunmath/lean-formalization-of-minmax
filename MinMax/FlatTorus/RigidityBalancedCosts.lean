import MinMax.FlatTorus.RigidityShear
import Mathlib.Data.Finset.Max
import Mathlib.Order.Interval.Finset.Nat

/-!
# Three residue-class minima in the shear argument

For a fixed horizontal separation, the balanced pair minimizes the
sum of its two lengths. The costs of these pairs attain their minima
in each class modulo three. At the endpoint shear, the consecutive
increments prevent all three minima from occurring at odd separations.
-/

namespace MinMax.FlatTorus

open Set

/-- The cost of the balanced pair at separation `n` in the rigidity appendix. -/
noncomputable def balancedShearCost (A x : ℝ) (n : ℕ) : ℝ :=
  let m : ℝ := (n / 2 : ℕ)
  let k := if n % 2 = 0 then m else m + 1
  shearLength A (x + m) + shearLength A (x - k) - ((n : ℝ) + 2) / 3

private theorem balancedShearCost_even (A x : ℝ) (m : ℕ) :
    balancedShearCost A x (2 * m) =
      shearLength A (x + m) + shearLength A (x - m) - ((2 : ℝ) * m + 2) / 3 := by
  have h₁ : (2 * m) / 2 = m := by omega
  have h₂ : (2 * m) % 2 = 0 := by omega
  simp [balancedShearCost, h₁, h₂]

private theorem balancedShearCost_odd (A x : ℝ) (m : ℕ) :
    balancedShearCost A x (2 * m + 1) =
      shearLength A (x + m) + shearLength A (x - m - 1) - ((2 : ℝ) * m + 3) / 3 := by
  have h₁ : (2 * m + 1) / 2 = m := by omega
  have h₂ : (2 * m + 1) % 2 = 1 := by omega
  simp only [balancedShearCost, h₁, h₂, one_ne_zero, ite_false, Nat.cast_add, Nat.cast_mul,
    Nat.cast_ofNat, Nat.cast_one, sub_sub]
  rw [show (2 : ℝ) * m + 1 + 2 = 2 * m + 3 by ring]

private theorem abs_le_shearLength (A s : ℝ) : |s| ≤ shearLength A s := by
  apply (sq_le_sq₀ (abs_nonneg s) (shearLength_nonneg A s)).mp
  unfold shearLength
  rw [sq_abs, Real.sq_sqrt (by positivity)]
  exact le_add_of_nonneg_right (sq_nonneg _)

private theorem linear_le_balancedShearCost (A x : ℝ) (n : ℕ) :
    (2 * (n : ℝ) - 2) / 3 ≤ balancedShearCost A x n := by
  let m := n / 2
  by_cases hn : n % 2 = 0
  · have he : n = 2 * m := by dsimp [m]; omega
    rw [he, balancedShearCost_even]
    push_cast
    have h₁ := (le_abs_self (x + (m : ℝ))).trans (abs_le_shearLength A _)
    have h₂ := (neg_le_abs (x - (m : ℝ))).trans (abs_le_shearLength A _)
    linarith only [h₁, h₂]
  · have he : n = 2 * m + 1 := by dsimp [m]; omega
    rw [he, balancedShearCost_odd]
    push_cast
    have h₁ := (le_abs_self (x + (m : ℝ))).trans (abs_le_shearLength A _)
    have h₂ := (neg_le_abs (x - (m : ℝ) - 1)).trans (abs_le_shearLength A _)
    linarith only [h₁, h₂]

/-- Each of the three residue-class costs is attained by a finite separation. -/
theorem exists_min_balancedShearCost (A x : ℝ) (j : Fin 3) :
    ∃ n : ℕ, n % 3 = j.val ∧ ∀ k : ℕ, k % 3 = j.val → balancedShearCost A x n ≤ balancedShearCost A x k := by
  obtain ⟨N, hN⟩ := exists_nat_gt (max (j.val : ℝ) ((3 * balancedShearCost A x j.val + 2) / 2))
  have hjN : j.val < N := by exact_mod_cast (lt_of_le_of_lt (le_max_left _ _) hN)
  have hj : j.val % 3 = j.val := Nat.mod_eq_of_lt j.isLt
  let F := (Finset.range N).filter fun n => n % 3 = j.val
  have hF (k : ℕ) : k ∈ F ↔ k < N ∧ k % 3 = j.val := by simp [F]
  have hjF := (hF j.val).mpr ⟨hjN, hj⟩
  obtain ⟨n, hn, hmin⟩ := Finset.exists_min_image F (balancedShearCost A x) ⟨j.val, hjF⟩
  refine ⟨n, ((hF n).mp hn).2, fun k hk => ?_⟩
  by_cases hkN : k < N
  · exact hmin k ((hF k).mpr ⟨hkN, hk⟩)
  · refine (hmin j.val hjF).trans ((le_of_lt ?_).trans (linear_le_balancedShearCost A x k))
    have hKN : (N : ℝ) ≤ (k : ℝ) := by exact_mod_cast (le_of_not_gt hkN)
    linarith only [hKN, (le_max_right (j.val : ℝ) ((3 * balancedShearCost A x j.val + 2) / 2)).trans_lt hN]

/-- The minimum balanced cost in one residue class modulo three. -/
noncomputable def shearResidueCost (A x : ℝ) (j : Fin 3) : ℝ :=
  sInf (balancedShearCost A x '' {n : ℕ | n % 3 = j.val})

private theorem shearResidueCost_eq_of_min {A x : ℝ} {j : Fin 3} {n : ℕ} (hn : n % 3 = j.val)
    (hmin : ∀ k : ℕ, k % 3 = j.val → balancedShearCost A x n ≤ balancedShearCost A x k) :
    shearResidueCost A x j = balancedShearCost A x n := by
  apply IsLeast.csInf_eq
  refine ⟨⟨n, hn, rfl⟩, ?_⟩
  intro a ha
  obtain ⟨k, hk, rfl⟩ := ha
  exact hmin k hk

/-- At an eligible separation the balanced cost is at least the residue-class minimum. -/
theorem shearResidueCost_le_balancedShearCost {A x : ℝ} {j : Fin 3} {n : ℕ} (hn : n % 3 = j.val) :
    shearResidueCost A x j ≤ balancedShearCost A x n := by
  obtain ⟨k, hk, hmin⟩ := exists_min_balancedShearCost A x j
  rw [shearResidueCost_eq_of_min hk hmin]
  exact hmin n hn

private theorem strictMonoOn_balancedShearCost_even {A : ℝ} (hA : 0 < A) (m : ℕ) :
    StrictMonoOn (fun x => balancedShearCost A x (2 * m)) (Icc 0 (1 / 2)) := by
  intro x hx y hy hxy
  simp only [balancedShearCost_even]
  apply sub_lt_sub_right
  have hf := strictMonoOn_shearPair_of_nonneg_sum (k := (m : ℝ)) (l := -(m : ℝ)) hA (by simp)
  simpa only [sub_eq_add_neg] using hf hx hy hxy

private theorem antitoneOn_balancedShearCost_odd {A : ℝ} (hA : 0 < A) (m : ℕ) :
    AntitoneOn (fun x => balancedShearCost A x (2 * m + 1)) (Icc 0 (1 / 2)) := by
  intro x hx y hy hxy
  simp only [balancedShearCost_odd]
  apply sub_le_sub_right
  have hkl : (m : ℝ) + (-(m : ℝ) - 1) ≤ -1 := by linarith
  have hf := antitoneOn_shearPair_of_sum_le_neg_one hA hkl
  have he (t : ℝ) : t + (-(m : ℝ) - 1) = t - m - 1 := by ring
  simpa only [he] using hf hx hy hxy

private noncomputable def endpointStep (A m : ℝ) : ℝ :=
  shearLength A (m + 1 / 2) - shearLength A (m - 1 / 2) - 1 / 3

private theorem strictMono_endpointStep {A : ℝ} (hA : 0 < A) : StrictMono (endpointStep A) := by
  apply strictMono_of_hasDerivAt_pos (f' := fun m => shearSlope A (m + 1 / 2) - shearSlope A (m - 1 / 2))
  · intro m
    have h₁ := (hasDerivAt_shearLength hA (m + 1 / 2)).comp_add_const m (1 / 2)
    have h₂ := (hasDerivAt_shearLength hA (m + -(1 / 2))).comp_add_const m (-(1 / 2))
    have h := (h₁.sub h₂).sub_const (1 / 3)
    change HasDerivAt (fun t => shearLength A (t + 1 / 2) - shearLength A (t + -(1 / 2)) - 1 / 3)
      (shearSlope A (m + 1 / 2) - shearSlope A (m + -(1 / 2))) m at h
    exact h
  · intro m
    exact sub_pos.mpr (strictMono_shearSlope hA (by linarith : m - 1 / 2 < m + 1 / 2))

private theorem endpoint_even_to_odd (A : ℝ) (m : ℕ) :
    balancedShearCost A (1 / 2) (2 * m + 1) - balancedShearCost A (1 / 2) (2 * m) = endpointStep A m := by
  rw [balancedShearCost_odd, balancedShearCost_even, endpointStep]
  rw [show (1 / 2 : ℝ) - m - 1 = -((m : ℝ) + 1 / 2) by ring, shearLength_neg,
    show (1 / 2 : ℝ) - m = -((m : ℝ) - 1 / 2) by ring, shearLength_neg, add_comm (1 / 2 : ℝ) (m : ℝ)]
  ring

private theorem endpoint_odd_to_even (A : ℝ) (m : ℕ) :
    balancedShearCost A (1 / 2) (2 * m + 2) - balancedShearCost A (1 / 2) (2 * m + 1) =
      endpointStep A (m + 1 : ℕ) := by
  rw [show 2 * m + 2 = 2 * (m + 1) by omega, balancedShearCost_even, balancedShearCost_odd, endpointStep]
  push_cast
  rw [show (1 / 2 : ℝ) - ((m : ℝ) + 1) = -((m : ℝ) + 1 / 2) by ring, shearLength_neg,
    show (1 / 2 : ℝ) - m - 1 = -((m : ℝ) + 1 / 2) by ring, shearLength_neg,
    show (1 / 2 : ℝ) + ((m : ℝ) + 1) = (m : ℝ) + 1 + 1 / 2 by ring,
    show (m : ℝ) + 1 - 1 / 2 = 1 / 2 + (m : ℝ) by ring, add_comm (1 / 2 : ℝ) (m : ℝ)]
  ring

private theorem endpoint_three_step (A : ℝ) (m : ℕ) :
    balancedShearCost A (1 / 2) (2 * m + 4) - balancedShearCost A (1 / 2) (2 * m + 1) =
      2 * endpointStep A (m + 1 : ℕ) + endpointStep A (m + 2 : ℕ) := by
  have h₁ := endpoint_odd_to_even A m
  have h₂ := endpoint_even_to_odd A (m + 1)
  have h₃ := endpoint_odd_to_even A (m + 1)
  rw [show 2 * (m + 1) + 1 = 2 * m + 3 by omega, show 2 * (m + 1) = 2 * m + 2 by omega] at h₂
  rw [show 2 * (m + 1) + 2 = 2 * m + 4 by omega, show 2 * (m + 1) + 1 = 2 * m + 3 by omega] at h₃
  linarith only [h₁, h₂, h₃]

private theorem endpoint_three_step_from_even (A : ℝ) (m : ℕ) :
    balancedShearCost A (1 / 2) (2 * m + 3) - balancedShearCost A (1 / 2) (2 * m) =
      endpointStep A m + 2 * endpointStep A (m + 1 : ℕ) := by
  have h₁ := endpoint_even_to_odd A m
  have h₂ := endpoint_odd_to_even A m
  have h₃ := endpoint_even_to_odd A (m + 1)
  rw [show 2 * (m + 1) + 1 = 2 * m + 3 by omega, show 2 * (m + 1) = 2 * m + 2 by omega] at h₃
  linarith only [h₁, h₂, h₃]

set_option maxHeartbeats 600000 in
/-- At endpoint shear, at least one residue-class minimum has an even optimizer. -/
theorem exists_even_optimizer_shearResidueCost_endpoint {A : ℝ} (hA : 0 < A) :
    ∃ (j : Fin 3) (m : ℕ), (2 * m) % 3 = j.val ∧
      shearResidueCost A (1 / 2) j = balancedShearCost A (1 / 2) (2 * m) := by
  classical
  by_contra! hNo
  choose n hn hMin using fun j => exists_min_balancedShearCost A (1 / 2) j
  let m (j : Fin 3) := n j / 2
  have hOdd (j : Fin 3) : n j = 2 * m j + 1 := by
    by_contra! hne
    have he : n j = 2 * m j := by dsimp [m] at *; omega
    apply hNo j (m j) (he ▸ hn j)
    rw [← he]
    exact shearResidueCost_eq_of_min (hn j) (hMin j)
  have hm : Function.Injective m := by
    intro i j he
    apply Fin.ext
    rw [← hn i, ← hn j, hOdd i, hOdd j, he]
  obtain ⟨lo, _, hLo⟩ := Finset.exists_min_image Finset.univ m Finset.univ_nonempty
  obtain ⟨hi, _, hHi⟩ := Finset.exists_max_image Finset.univ m Finset.univ_nonempty
  have hSub : Finset.univ.image m ⊆ Finset.Icc (m lo) (m hi) := by
    intro y hy
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hy
    exact Finset.mem_Icc.mpr ⟨hLo i hi, hHi i hi⟩
  have hCard := Finset.card_le_card hSub
  rw [Finset.card_image_of_injective _ hm, Finset.card_univ, Fintype.card_fin, Nat.card_Icc] at hCard
  have hGap : m lo + 2 ≤ m hi := by omega
  have h₁ := hMin lo (2 * m lo + 4) (by rw [← hn lo, hOdd lo]; omega)
  rw [hOdd lo] at h₁
  have hFirst := endpoint_three_step A (m lo)
  have hLow : 0 ≤ 2 * endpointStep A (m lo + 1 : ℕ) + endpointStep A (m lo + 2 : ℕ) := by
    linarith only [h₁, hFirst]
  let d := m hi - 1
  have hmhi : m hi = d + 1 := by dsimp [d]; omega
  have h₂ := hMin hi (2 * d) (by rw [← hn hi, hOdd hi, hmhi]; omega)
  rw [hOdd hi, hmhi, show 2 * (d + 1) + 1 = 2 * d + 3 by omega] at h₂
  have hSecond := endpoint_three_step_from_even A d
  have hUpper : endpointStep A d + 2 * endpointStep A (d + 1 : ℕ) ≤ 0 := by
    linarith only [h₂, hSecond]
  have hMono := (strictMono_endpointStep hA).monotone
  have hNat₁ : m lo + 1 ≤ d := by dsimp [d]; omega
  have hNat₂ : m lo + 2 ≤ d + 1 := by dsimp [d]; omega
  have hCompare₁ := hMono (show ((m lo + 1 : ℕ) : ℝ) ≤ (d : ℝ) by exact_mod_cast hNat₁)
  have hCompare₂ := hMono (show ((m lo + 2 : ℕ) : ℝ) ≤ ((d + 1 : ℕ) : ℝ) by exact_mod_cast hNat₂)
  have hStrict := strictMono_endpointStep hA
    (show ((m lo + 1 : ℕ) : ℝ) < ((m lo + 2 : ℕ) : ℝ) by exact_mod_cast (by omega : m lo + 1 < m lo + 2))
  linarith only [hLow, hUpper, hCompare₁, hCompare₂, hStrict]

/-- One fixed residue-class cost is strictly increasing throughout the shear interval. -/
theorem exists_strictMonoOn_shearResidueCost {A : ℝ} (hA : 0 < A) :
    ∃ j : Fin 3, StrictMonoOn (fun x => shearResidueCost A x j) (Icc 0 (1 / 2)) := by
  obtain ⟨j, m₀, hm₀, hEndpoint⟩ := exists_even_optimizer_shearResidueCost_endpoint hA
  have hHalf : (1 / 2 : ℝ) ∈ Icc 0 (1 / 2) := right_mem_Icc.mpr (by norm_num)
  have hEven (x : ℝ) (hx : x ∈ Icc 0 (1 / 2)) :
      ∃ m : ℕ, (2 * m) % 3 = j.val ∧ shearResidueCost A x j = balancedShearCost A x (2 * m) := by
    obtain ⟨n, hn, hMin⟩ := exists_min_balancedShearCost A x j
    have hEqual := shearResidueCost_eq_of_min hn hMin
    let m := n / 2
    by_cases hParity : n % 2 = 0
    · have hIndex : 2 * m = n := by dsimp [m]; omega
      exact ⟨m, hIndex ▸ hn, hIndex ▸ hEqual⟩
    · have hIndex : n = 2 * m + 1 := by dsimp [m]; omega
      have hResidue : (2 * m + 1) % 3 = j.val := hIndex ▸ hn
      have hLe : balancedShearCost A x (2 * m₀) ≤ shearResidueCost A x j := calc
        _ ≤ balancedShearCost A (1 / 2) (2 * m₀) :=
          (strictMonoOn_balancedShearCost_even hA m₀).monotoneOn hx hHalf hx.2
        _ = shearResidueCost A (1 / 2) j := hEndpoint.symm
        _ ≤ balancedShearCost A (1 / 2) (2 * m + 1) := shearResidueCost_le_balancedShearCost hResidue
        _ ≤ balancedShearCost A x (2 * m + 1) := antitoneOn_balancedShearCost_odd hA m hx hHalf hx.2
        _ = _ := by rw [← hIndex, hEqual]
      exact ⟨m₀, hm₀, (shearResidueCost_le_balancedShearCost hm₀).antisymm hLe⟩
  refine ⟨j, fun x hx y hy hxy => ?_⟩
  obtain ⟨m, hm, hCost⟩ := hEven y hy
  change shearResidueCost A x j < shearResidueCost A y j
  rw [hCost]
  exact (shearResidueCost_le_balancedShearCost hm).trans_lt
    (strictMonoOn_balancedShearCost_even hA m hx hy hxy)

/-- The triple of balanced residue minima determines the shear at fixed positive height. -/
theorem eq_shear_of_shearResidueCost_eq {A x y : ℝ} (hA : 0 < A) (hx : x ∈ Icc 0 (1 / 2))
    (hy : y ∈ Icc 0 (1 / 2)) (h : ∀ j : Fin 3, shearResidueCost A x j = shearResidueCost A y j) : x = y := by
  obtain ⟨j, hj⟩ := exists_strictMonoOn_shearResidueCost hA
  exact hj.injOn hx hy (h j)

/-- The cost `β(k,l)` of an ordered pair of horizontal indices in the rigidity appendix. -/
noncomputable def shearPairCost (A x : ℝ) (k l : ℤ) : ℝ :=
  shearLength A (x + k) + shearLength A (x + l) - (((k - l : ℤ) : ℝ) + 2) / 3

private theorem balancedShearCost_le_pairCost {A x : ℝ} (hA : 0 < A) (hx : x ∈ Icc 0 (1 / 2))
    {k l : ℤ} (hkl : l ≤ k) : balancedShearCost A x (k - l).toNat ≤ shearPairCost A x k l := by
  let n := (k - l).toNat
  let m := n / 2
  have hn : (n : ℤ) = k - l := Int.toNat_of_nonneg (sub_nonneg.mpr hkl)
  have hCast : (n : ℝ) = ((k - l : ℤ) : ℝ) := by exact_mod_cast hn
  change balancedShearCost A x n ≤ shearPairCost A x k l
  by_cases hParity : n % 2 = 0
  · have he : n = 2 * m := by dsimp [m]; omega
    have hm : k - l = 2 * (m : ℤ) := by
      rw [← hn]
      exact_mod_cast he
    have hPair := shearPair_balanced_even hA hx hm
    rw [he, balancedShearCost_even]
    unfold shearPairCost
    rw [← hCast, he]
    push_cast
    exact sub_le_sub_right hPair _
  · have he : n = 2 * m + 1 := by dsimp [m]; omega
    have hm : k - l = 2 * (m : ℤ) + 1 := by
      rw [← hn]
      exact_mod_cast he
    have hPair := shearPair_balanced_odd hA hx hm
    rw [he, balancedShearCost_odd]
    unfold shearPairCost
    rw [← hCast, he]
    push_cast
    rw [show (2 : ℝ) * m + 1 + 2 = 2 * m + 3 by ring]
    exact sub_le_sub_right hPair _

private theorem exists_pairCost_eq_balancedShearCost (A x : ℝ) (n : ℕ) :
    ∃ k l : ℤ, l ≤ k ∧ (k - l).toNat = n ∧ shearPairCost A x k l = balancedShearCost A x n := by
  let m := n / 2
  by_cases hParity : n % 2 = 0
  · have he : n = 2 * m := by dsimp [m]; omega
    refine ⟨m, -(m : ℤ), by omega, by omega, ?_⟩
    rw [he, balancedShearCost_even]
    unfold shearPairCost
    push_cast
    rw [show x + -(m : ℝ) = x - (m : ℝ) by ring,
      show (m : ℝ) - -(m : ℝ) = 2 * (m : ℝ) by ring]
  · have he : n = 2 * m + 1 := by dsimp [m]; omega
    refine ⟨m, -(m : ℤ) - 1, by omega, by omega, ?_⟩
    rw [he, balancedShearCost_odd]
    unfold shearPairCost
    push_cast
    rw [show x + (-(m : ℝ) - 1) = x - (m : ℝ) - 1 by ring]
    ring

/-- The balanced residue minimum equals the infimum over the manuscript's ordered pairs. -/
theorem shearResidueCost_eq_sInf_pairCosts {A x : ℝ} (hA : 0 < A) (hx : x ∈ Icc 0 (1 / 2)) (j : Fin 3) :
    shearResidueCost A x j =
      sInf {c : ℝ | ∃ k l : ℤ, l ≤ k ∧ (k - l).toNat % 3 = j.val ∧ shearPairCost A x k l = c} := by
  obtain ⟨n, hn, hMin⟩ := exists_min_balancedShearCost A x j
  symm
  apply IsLeast.csInf_eq
  obtain ⟨k, l, hkl, hSep, hCost⟩ := exists_pairCost_eq_balancedShearCost A x n
  refine ⟨⟨k, l, hkl, hSep.symm ▸ hn, hCost.trans (shearResidueCost_eq_of_min hn hMin).symm⟩, ?_⟩
  intro c hc
  obtain ⟨k', l', hkl', hIndex, rfl⟩ := hc
  exact (shearResidueCost_le_balancedShearCost hIndex).trans (balancedShearCost_le_pairCost hA hx hkl')

/-- The projection onto the horizontal line bounds the cost from below. -/
theorem linear_le_shearPairCost (A x : ℝ) (k l : ℤ) :
    (2 * ((k - l : ℤ) : ℝ) - 2) / 3 ≤ shearPairCost A x k l := by
  have hk := (le_abs_self (x + (k : ℝ))).trans (abs_le_shearLength A _)
  have hl := (neg_le_abs (x + (l : ℝ))).trans (abs_le_shearLength A _)
  unfold shearPairCost
  push_cast
  linarith only [hk, hl]

/-- Each residue-class cost is attained by an ordered pair of integer indices. -/
theorem exists_shearPairCost_eq_shearResidueCost (A x : ℝ) (j : Fin 3) :
    ∃ k l : ℤ, l ≤ k ∧ (k - l).toNat % 3 = j.val ∧ shearPairCost A x k l = shearResidueCost A x j := by
  obtain ⟨n, hn, hMin⟩ := exists_min_balancedShearCost A x j
  obtain ⟨k, l, hkl, hSep, hCost⟩ := exists_pairCost_eq_balancedShearCost A x n
  exact ⟨k, l, hkl, hSep.symm ▸ hn, hCost.trans (shearResidueCost_eq_of_min hn hMin).symm⟩

theorem shearResidueCost_le_pairCost {A x : ℝ} (hA : 0 < A) (hx : x ∈ Icc 0 (1 / 2))
    {j : Fin 3} {k l : ℤ} (hkl : l ≤ k) (hMod : (k - l).toNat % 3 = j.val) :
    shearResidueCost A x j ≤ shearPairCost A x k l :=
  (shearResidueCost_le_balancedShearCost hMod).trans (balancedShearCost_le_pairCost hA hx hkl)

private theorem shearLength_add_one_le (A s : ℝ) : shearLength A (s + 1) ≤ shearLength A s + 1 := by
  apply (sq_le_sq₀ (shearLength_nonneg _ _) (add_nonneg (shearLength_nonneg _ _) zero_le_one)).mp
  have hs := (le_abs_self s).trans (abs_le_shearLength A s)
  have hSq : shearLength A s ^ 2 = s ^ 2 + A ^ 2 := Real.sq_sqrt (by positivity)
  rw [show shearLength A (s + 1) ^ 2 = (s + 1) ^ 2 + A ^ 2 from Real.sq_sqrt (by positivity)]
  nlinarith only [hs, hSq]

/-- Increasing the allowed separation by one costs at most two thirds. -/
theorem shearResidueCost_add_one_le {A x : ℝ} (hA : 0 < A) (hx : x ∈ Icc 0 (1 / 2)) (j : Fin 3) :
    shearResidueCost A x (j + 1) ≤ shearResidueCost A x j + 2 / 3 := by
  obtain ⟨k, l, hkl, hMod, hCost⟩ := exists_shearPairCost_eq_shearResidueCost A x j
  have hSep : (k + 1 - l).toNat = (k - l).toNat + 1 := by omega
  have hMod' : (k + 1 - l).toNat % 3 = (j + 1).val := by
    rw [hSep, Nat.add_mod, hMod]
    rfl
  refine (shearResidueCost_le_pairCost hA hx (by omega) hMod').trans ?_
  rw [← hCost]
  have hStep := shearLength_add_one_le A (x + k)
  simp only [shearPairCost, Int.cast_sub, Int.cast_add, Int.cast_one]
  rw [← add_assoc x (k : ℝ) 1]
  linarith only [hStep]

theorem shearResidueCost_add_nat_le {A x : ℝ} (hA : 0 < A) (hx : x ∈ Icc 0 (1 / 2))
    (j : Fin 3) (k : ℕ) : shearResidueCost A x (j + Fin.ofNat 3 k) ≤ shearResidueCost A x j + 2 * k / 3 := by
  induction k with
  | zero => simp
  | succ k ih =>
    have h := shearResidueCost_add_one_le hA hx (j + Fin.ofNat 3 k)
    have he : j + Fin.ofNat 3 (k + 1) = (j + Fin.ofNat 3 k) + 1 := by
      apply Fin.ext
      simp only [Fin.val_add, Fin.val_ofNat]
      change (j.val + (k + 1) % 3) % 3 = ((j.val + k % 3) % 3 + 1) % 3
      omega
    rw [he, Nat.cast_succ]
    linarith only [h, ih]

private theorem shearLength_le_height_add_square_div {A : ℝ} (hA : 0 < A) (s : ℝ) :
    shearLength A s ≤ A + s ^ 2 / (2 * A) := by
  apply (sq_le_sq₀ (shearLength_nonneg _ _) (by positivity)).mp
  rw [show shearLength A s ^ 2 = s ^ 2 + A ^ 2 from Real.sq_sqrt (by positivity),
    show (A + s ^ 2 / (2 * A)) ^ 2 = s ^ 2 + A ^ 2 + (s ^ 2 / (2 * A)) ^ 2 by
      field_simp
      ring]
  exact le_add_of_nonneg_right (sq_nonneg _)

/-- On an elongated torus, all three residue lines start below `2 A - 1/2`. -/
theorem shearResidueCost_lt_two_height_sub_half {A x : ℝ} (hA : 5 / 3 < A) (hx : x ∈ Icc 0 (1 / 2))
    (j : Fin 3) : shearResidueCost A x j < 2 * A - 1 / 2 := by
  have hApos : 0 < A := by linarith
  have hDen : 0 < 2 * A := by positivity
  have hxSq := (sq_le_sq₀ hx.1 (by norm_num : (0 : ℝ) ≤ 1 / 2)).mpr hx.2
  have hmid : x ^ 2 + (x - 1) ^ 2 ≤ 1 := by
    nlinarith only [mul_nonneg hx.1 (show 0 ≤ 1 - x by linarith [hx.2])]
  have hOuter : (x + 1) ^ 2 + (x - 1) ^ 2 ≤ 5 / 2 := by nlinarith only [hxSq]
  have hPair (k l : ℤ) : shearPairCost A x k l ≤
      2 * A + ((x + k) ^ 2 + (x + l) ^ 2) / (2 * A) - (((k - l : ℤ) : ℝ) + 2) / 3 := by
    have hk := shearLength_le_height_add_square_div hApos (x + k)
    have hl := shearLength_le_height_add_square_div hApos (x + l)
    unfold shearPairCost
    rw [add_div ((x + (k : ℝ)) ^ 2) ((x + (l : ℝ)) ^ 2) (2 * A)]
    linarith only [hk, hl]
  fin_cases j
  · refine (shearResidueCost_le_pairCost hApos hx (k := 0) (l := 0) (by norm_num) (by decide)).trans_lt ?_
    refine (hPair 0 0).trans_lt ?_
    norm_num
    have hFrac : (x ^ 2 + x ^ 2) / (2 * A) < 1 / 6 := (div_lt_iff₀ hDen).mpr (by linarith)
    linarith only [hFrac]
  · refine (shearResidueCost_le_pairCost hApos hx (k := 0) (l := -1) (by norm_num) (by decide)).trans_lt ?_
    refine (hPair 0 (-1)).trans_lt ?_
    norm_num [← sub_eq_add_neg]
    have hFrac : (x ^ 2 + (x - 1) ^ 2) / (2 * A) < 1 / 2 := (div_lt_iff₀ hDen).mpr (by linarith)
    linarith only [hFrac]
  · refine (shearResidueCost_le_pairCost hApos hx (k := 1) (l := -1) (by norm_num) (by decide)).trans_lt ?_
    refine (hPair 1 (-1)).trans_lt ?_
    norm_num [← sub_eq_add_neg]
    have hFrac : ((x + 1) ^ 2 + (x - 1) ^ 2) / (2 * A) < 5 / 6 := (div_lt_iff₀ hDen).mpr (by linarith)
    linarith only [hFrac]

end MinMax.FlatTorus
