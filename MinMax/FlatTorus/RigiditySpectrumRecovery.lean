import MinMax.FlatTorus.RigidityHeightTwo
import Mathlib.Algebra.Order.Floor.Semiring

/-!
# Recovering the residue costs from direction-family widths

The lower envelope of the admissible direction-family costs recovers
each residue line at an index in the elongated height window.
-/

namespace MinMax.FlatTorus.DirectionFamily

open Set PrimitiveDirection

/-- The variational cost `C_p` of the admissible direction-family problem. -/
noncomputable def width (A x : ℝ) (p : ℕ) : ℝ :=
  sInf {c : ℝ | ∃ r : List PrimitiveDirection, Admissible r ∧ p ≤ pointIndex r ∧ cost A x r = c}

private theorem cost_nonneg (A x : ℝ) (r : List PrimitiveDirection) : 0 ≤ cost A x r := by
  induction r with
  | nil => rfl
  | cons e r ih =>
    change 0 ≤ reducedLatticeVectorLength A x e.horizontal e.vertical + cost A x r
    exact add_nonneg (shearLength_nonneg _ _) ih

private theorem admissible_replicate_horizontal (p : ℕ) (hp : p % 2 = 0) :
    Admissible (List.replicate p unitHorizontal) := by
  have h := horizontalSum_replicate_append p []
  simp only [List.append_nil, horizontalSum, List.map_nil, List.sum_nil, add_zero] at h
  change horizontalSum (List.replicate p unitHorizontal) = (p : ℤ) at h
  rw [Admissible, h, height_replicate_horizontal]
  exact ⟨⟨(p : ℤ) / 2, by omega⟩, ⟨0, by decide⟩⟩

private theorem pointIndex_replicate_horizontal (p : ℕ) :
    pointIndex (List.replicate p unitHorizontal) = p := by
  simpa [pointIndex, determinantSum] using pointIndex_replicate_append p []

private theorem cost_replicate_horizontal (A x : ℝ) (p : ℕ) :
    cost A x (List.replicate p unitHorizontal) = p := by
  simpa [cost] using cost_replicate_append A x p []

theorem width_le_cost {A x : ℝ} {p : ℕ} {r : List PrimitiveDirection}
    (hr : Admissible r) (hp : p ≤ pointIndex r) : width A x p ≤ cost A x r := by
  apply csInf_le
  · exact ⟨0, fun c ⟨s, _, _, hc⟩ => hc ▸ cost_nonneg A x s⟩
  · exact ⟨r, hr, hp, rfl⟩

theorem le_width {A x b : ℝ} {p : ℕ}
    (h : ∀ r : List PrimitiveDirection, Admissible r → p ≤ pointIndex r → b ≤ cost A x r) : b ≤ width A x p := by
  apply le_csInf
  · refine ⟨((2 * p : ℕ) : ℝ), List.replicate (2 * p) unitHorizontal,
      admissible_replicate_horizontal _ (by omega), ?_, cost_replicate_horizontal A x _⟩
    rw [pointIndex_replicate_horizontal]
    omega
  · rintro c ⟨r, hr, hp, rfl⟩
    exact h r hr hp

theorem width_le_index_of_even {A x : ℝ} {p : ℕ} (hp : p % 2 = 0) : width A x p ≤ p := by
  have h := width_le_cost (A := A) (x := x) (admissible_replicate_horizontal p hp)
    (le_of_eq (pointIndex_replicate_horizontal p).symm)
  rw [cost_replicate_horizontal A x] at h
  exact h

private theorem exists_index_in_height_window {A β : ℝ} (hA : 5 / 3 < A) (hβ : β < 2 * A - 1 / 2)
    {d : ℕ} (hd : (d : ℝ) ≤ (3 / 2) * β + 6) :
    ∃ t : ℕ, (3 / 2) * β ≤ ((d + 6 * t : ℕ) : ℝ) ∧ ((d + 6 * t : ℕ) : ℝ) < 12 * A - 3 * β := by
  have hWindow : (3 / 2) * β + 6 < 12 * A - 3 * β := by linarith
  by_cases h : (3 / 2) * β ≤ (d : ℝ)
  · exact ⟨0, by simpa using h, by simpa using hd.trans_lt hWindow⟩
  let q := ((3 / 2) * β - (d : ℝ)) / 6
  have hq : 0 ≤ q := div_nonneg (sub_nonneg.mpr (le_of_not_ge h)) (by norm_num)
  refine ⟨Nat.ceil q, ?_, ?_⟩ <;> push_cast
  · have hp := Nat.le_ceil q
    dsimp [q] at hp
    linarith only [hp]
  · have hp := Nat.ceil_lt_add_one hq
    dsimp [q] at hp
    linarith only [hp, hWindow]

private theorem residue_line_le_of_indices {A x : ℝ} (hA : 0 < A) (hx : x ∈ Icc 0 (1 / 2))
    {i j : Fin 3} {p D : ℕ} (hp : p ≤ D) (hP : p % 6 = (4 * j.val + 2) % 6)
    (hD : D % 6 = (4 * i.val + 2) % 6) :
    (p : ℝ) / 3 + shearResidueCost A x j ≤ (D : ℝ) / 3 + shearResidueCost A x i := by
  let c := ((D - p) / 2) % 3
  have hParity : D % 2 = p % 2 := by omega
  have hC : 2 * c ≤ D - p := by dsimp [c]; omega
  have hEq : j = i + Fin.ofNat 3 c := by
    apply Fin.ext
    rw [Fin.val_add, Fin.val_ofNat]
    dsimp [c]
    have hi := i.isLt
    have hj := j.isLt
    omega
  have hCost := shearResidueCost_add_nat_le hA hx i c
  rw [← hEq] at hCost
  have hCast : (2 : ℝ) * (c : ℝ) + p ≤ (D : ℝ) := by exact_mod_cast (show 2 * c + p ≤ D by omega)
  linarith only [hCost, hCast]

/-- The manuscript's recovery formula for each residue cost in the
admissible-family variational problem. -/
theorem isGreatest_shearResidueCost {A x : ℝ} (hA : 5 / 3 < A) (hx : x ∈ Icc 0 (1 / 2))
    (hShortest : 1 ≤ x ^ 2 + A ^ 2) (j : Fin 3) :
    IsGreatest {c : ℝ | ∃ p : ℕ, 0 < p ∧ p % 6 = (4 * j.val + 2) % 6 ∧ width A x p < 4 * A ∧
      c = width A x p - (p : ℝ) / 3} (shearResidueCost A x j) := by
  have hApos : 0 < A := by linarith
  let β := shearResidueCost A x j
  obtain ⟨d, n, _, hd, hdn, hn, hProgress⟩ := exists_heightTwo_progression A x j
  have hβ := shearResidueCost_lt_two_height_sub_half hA hx j
  have hd' : (d : ℝ) ≤ (3 / 2) * β + 6 := by
    have hCast : (d : ℝ) ≤ (n : ℝ) + 5 := by exact_mod_cast hdn
    change (2 * (n : ℝ) - 2) / 3 ≤ β at hn
    linarith only [hCast, hn]
  constructor
  · obtain ⟨t, hLower, hUpper⟩ := exists_index_in_height_window hA hβ hd'
    let p := d + 6 * t
    have hp : p % 6 = (4 * j.val + 2) % 6 := by dsimp [p]; omega
    have hlt : (p : ℝ) / 3 + β < 4 * A := by change (p : ℝ) < 12 * A - 3 * β at hUpper; linarith
    have hw₀ : (p : ℝ) / 3 + β ≤ width A x p := by
      apply le_width
      intro r hr hIndex
      by_cases hTall : 4 ≤ height r
      · exact hlt.le.trans (four_mul_le_cost_of_four_le_height hApos.le x hTall)
      have hClass : height r = 0 ∨ height r = 2 := by
        obtain ⟨s, hs⟩ := hr.2
        omega
      rcases hClass with hZero | hTwo
      · obtain ⟨ρ, _, hC, hD⟩ := exists_even_cost_eq_pointIndex_of_height_eq_zero A x hr hZero
        have hCast : (p : ℝ) ≤ (ρ : ℝ) := by exact_mod_cast hIndex.trans_eq hD
        change (3 / 2) * β ≤ (p : ℝ) at hLower
        linarith only [hLower, hCast, hC]
      · obtain ⟨i, ⟨hD, hC⟩, _⟩ := exists_unique_height_two_residue hApos hx hShortest hr hTwo
        exact (residue_line_le_of_indices hApos hx hIndex hp hD).trans hC
    obtain ⟨r, hr, hHeight, hD, hC⟩ := hProgress t
    have hpPositive : 0 < p := by
      change 0 < d + 6 * t
      rw [← hD]
      cases r with
      | nil => simp at hHeight
      | cons e r => simp [pointIndex]
    have hw₁ := width_le_cost (A := A) (x := x) hr (le_of_eq hD.symm)
    have hw : width A x p = (p : ℝ) / 3 + β := by
      rw [hC] at hw₁
      exact le_antisymm hw₁ hw₀
    refine ⟨p, hpPositive, hp, by rw [hw]; exact hlt, ?_⟩
    rw [hw]
    ring
  · rintro c ⟨p, _, hp, _, rfl⟩
    by_cases hp' : d ≤ p
    · have he : p = d + 6 * ((p - d) / 6) := by omega
      obtain ⟨r, hr, _, hD, hC⟩ := hProgress ((p - d) / 6)
      have hw : width A x p ≤ cost A x r := width_le_cost hr (le_of_eq (he.trans hD.symm))
      rw [hC, ← he] at hw
      linarith only [hw]
    · have hpEven : p % 2 = 0 := by omega
      have hPN : (p : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast (show p + 1 ≤ n by omega)
      have hw := width_le_index_of_even (A := A) (x := x) hpEven
      linarith only [hw, hPN, hn]

/-- The admissible-family spectrum determines the shear in the elongated
regime at fixed normalized height. -/
theorem eq_shear_of_width_eq_of_elongated {A x y : ℝ} (hA : 5 / 3 < A)
    (hx : x ∈ Icc 0 (1 / 2)) (hy : y ∈ Icc 0 (1 / 2))
    (hxShortest : 1 ≤ x ^ 2 + A ^ 2) (hyShortest : 1 ≤ y ^ 2 + A ^ 2)
    (he : ∀ p : ℕ, width A x p = width A y p) : x = y := by
  apply eq_shear_of_shearResidueCost_eq (show 0 < A by linarith) hx hy
  intro j
  have hm₁ := isGreatest_shearResidueCost hA hx hxShortest j
  have hm₂ := isGreatest_shearResidueCost hA hy hyShortest j
  simp only [he] at hm₁
  exact le_antisymm (hm₂.2 hm₁.1) (hm₁.2 hm₂.1)

end MinMax.FlatTorus.DirectionFamily
