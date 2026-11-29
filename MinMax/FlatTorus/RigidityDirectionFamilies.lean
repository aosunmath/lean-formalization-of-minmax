import MinMax.FlatTorus.RigidityParityLengths
import Mathlib.Algebra.BigOperators.Group.List.Lemmas
import Mathlib.Data.List.Perm.Basic
import Mathlib.Data.Nat.Prime.Basic

/-!
# Primitive direction families in a reduced lattice

Each direction is oriented with positive height, or along the positive
horizontal axis. A list gives the family with one entry for every unit of
multiplicity. Determinants of repeated directions vanish, so the unordered
pair sum agrees with the multiplicity-weighted determinant expression.
-/

namespace MinMax.FlatTorus

/-- Integer coordinates of a canonically oriented primitive lattice direction. -/
structure PrimitiveDirection where
  horizontal : ℤ
  vertical : ℕ
  coprime : horizontal.natAbs.Coprime vertical
  horizontal_unit : vertical = 0 → horizontal = 1

namespace PrimitiveDirection

/-- The positive horizontal unit direction. -/
def unitHorizontal : PrimitiveDirection where
  horizontal := 1
  vertical := 0
  coprime := by decide
  horizontal_unit := fun _ => rfl

theorem eq_unitHorizontal_of_vertical_eq_zero (e : PrimitiveDirection) (h : e.vertical = 0) :
    e = unitHorizontal := by
  cases e
  simp_all [unitHorizontal]

/-- The primitive height-one vector `k u + v`. -/
def heightOne (k : ℤ) : PrimitiveDirection where
  horizontal := k
  vertical := 1
  coprime := Nat.coprime_one_right _
  horizontal_unit := by norm_num

theorem eq_heightOne_of_vertical_eq_one (e : PrimitiveDirection) (h : e.vertical = 1) :
    e = heightOne e.horizontal := by
  cases e
  simp_all [heightOne]

/-- The absolute determinant in lattice coordinates. -/
def detAbs (e f : PrimitiveDirection) : ℕ :=
  (e.horizontal * (f.vertical : ℤ) - f.horizontal * (e.vertical : ℤ)).natAbs

theorem detAbs_comm (e f : PrimitiveDirection) : e.detAbs f = f.detAbs e := by
  unfold detAbs
  rw [← Int.natAbs_neg (e.horizontal * (f.vertical : ℤ) - f.horizontal * (e.vertical : ℤ)), neg_sub]

@[simp] theorem detAbs_self (e : PrimitiveDirection) : e.detAbs e = 0 := by simp [detAbs]

@[simp] theorem detAbs_unitHorizontal_left (e : PrimitiveDirection) : unitHorizontal.detAbs e = e.vertical := by
  simp [detAbs, unitHorizontal]

@[simp] theorem detAbs_unitHorizontal_right (e : PrimitiveDirection) : e.detAbs unitHorizontal = e.vertical := by
  rw [detAbs_comm, detAbs_unitHorizontal_left]

end PrimitiveDirection

namespace DirectionFamily

open PrimitiveDirection

/-- Vertical height of a finite family counted with multiplicity. -/
def height (r : List PrimitiveDirection) : ℕ := (r.map PrimitiveDirection.vertical).sum

/-- The coefficient of the horizontal unit direction in the sum of the generators. -/
def horizontalSum (r : List PrimitiveDirection) : ℤ := (r.map PrimitiveDirection.horizontal).sum

/-- The same parity condition as the requirement that the generator sum lie in `2Λ`. -/
def Admissible (r : List PrimitiveDirection) : Prop := Even (horizontalSum r) ∧ Even (height r)

/-- The length cost of the family. -/
noncomputable def cost (A x : ℝ) (r : List PrimitiveDirection) : ℝ :=
  (r.map fun e => reducedLatticeVectorLength A x e.horizontal e.vertical).sum

/-- Sum of the absolute determinants over all unordered pairs of occurrences. -/
def determinantSum : List PrimitiveDirection → ℕ
  | [] => 0
  | e :: r => (r.map (e.detAbs)).sum + determinantSum r

/-- The manuscript's `D`, the proposed count of lattice points other than the origin. -/
def pointIndex (r : List PrimitiveDirection) : ℕ := r.length + determinantSum r

theorem height_perm {r s : List PrimitiveDirection} (h : r.Perm s) : height r = height s :=
  (h.map PrimitiveDirection.vertical).sum_eq

theorem horizontalSum_perm {r s : List PrimitiveDirection} (h : r.Perm s) : horizontalSum r = horizontalSum s :=
  (h.map PrimitiveDirection.horizontal).sum_eq

theorem cost_perm (A x : ℝ) {r s : List PrimitiveDirection} (h : r.Perm s) : cost A x r = cost A x s :=
  (h.map fun e : PrimitiveDirection => reducedLatticeVectorLength A x e.horizontal (e.vertical : ℤ)).sum_eq

/-- The determinant sum is unchanged by enumeration of the occurrences. -/
theorem determinantSum_perm {r s : List PrimitiveDirection} (h : r.Perm s) : determinantSum r = determinantSum s := by
  induction h with
  | nil => rfl
  | cons a h ih =>
    simp only [determinantSum, (h.map a.detAbs).sum_eq, ih]
  | swap a b l =>
    simp only [determinantSum, List.map_cons, List.sum_cons]
    rw [detAbs_comm a b]
    omega
  | trans _ _ ihr ihs => exact ihr.trans ihs

theorem pointIndex_perm {r s : List PrimitiveDirection} (h : r.Perm s) : pointIndex r = pointIndex s := by
  rw [pointIndex, pointIndex, h.length_eq, determinantSum_perm h]

/-- Projecting each generator onto the vertical axis gives the height bound. -/
theorem height_mul_le_cost {A : ℝ} (hA : 0 ≤ A) (x : ℝ) (r : List PrimitiveDirection) :
    (height r : ℝ) * A ≤ cost A x r := by
  induction r with
  | nil => simp [height, cost]
  | cons a r ih =>
    have ha := abs_vertical_le_reducedLatticeVectorLength hA x a.horizontal (a.vertical : ℤ)
    rw [Int.cast_natCast, abs_of_nonneg (Nat.cast_nonneg _)] at ha
    change (((a.vertical + height r : ℕ) : ℝ)) * A ≤
      reducedLatticeVectorLength A x a.horizontal a.vertical + cost A x r
    rw [Nat.cast_add, add_mul]
    exact add_le_add ha ih

theorem four_mul_le_cost_of_four_le_height {A : ℝ} (hA : 0 ≤ A) (x : ℝ) {r : List PrimitiveDirection}
    (h : 4 ≤ height r) : 4 * A ≤ cost A x r := by
  have he : (4 : ℝ) ≤ (height r : ℝ) := by exact_mod_cast h
  exact (mul_le_mul_of_nonneg_right he hA).trans (height_mul_le_cost hA x r)

theorem height_eq_zero_or_two_of_cost_lt {A x : ℝ} (hA : 0 ≤ A) {r : List PrimitiveDirection}
    (hr : Admissible r) (h : cost A x r < 4 * A) : height r = 0 ∨ height r = 2 := by
  have hSmall : height r < 4 := lt_of_not_ge fun h' => h.not_ge (four_mul_le_cost_of_four_le_height hA x h')
  obtain ⟨n, hn⟩ := hr.2
  omega

@[simp] theorem height_cons (e : PrimitiveDirection) (r : List PrimitiveDirection) :
    height (e :: r) = e.vertical + height r := rfl

@[simp] theorem height_nil : height [] = 0 := rfl

theorem height_append (r s : List PrimitiveDirection) : height (r ++ s) = height r + height s := by
  simp [height, List.sum_append]

@[simp] theorem height_replicate_horizontal (ρ : ℕ) : height (List.replicate ρ unitHorizontal) = 0 := by
  simp [height, unitHorizontal]

/-- The horizontal occurrences can be collected at the beginning of the enumeration. -/
theorem exists_perm_replicate_horizontal (r : List PrimitiveDirection) :
    ∃ ρ : ℕ, ∃ s : List PrimitiveDirection, (∀ e ∈ s, 0 < e.vertical) ∧
      r.Perm (List.replicate ρ unitHorizontal ++ s) := by
  induction r with
  | nil => exact ⟨0, [], by simp, .refl _⟩
  | cons a r ih =>
    obtain ⟨ρ, s, hs, hPerm⟩ := ih
    by_cases ha : a.vertical = 0
    · have h := eq_unitHorizontal_of_vertical_eq_zero a ha
      subst a
      exact ⟨ρ + 1, s, hs, by simpa only [List.replicate_succ, List.cons_append] using hPerm.cons _⟩
    · refine ⟨ρ, a :: s, ?_, (hPerm.cons a).trans List.perm_middle.symm⟩
      intro e he
      rcases List.mem_cons.mp he with rfl | he
      · exact Nat.pos_of_ne_zero ha
      · exact hs e he

/-- A family of height zero is horizontal, with an even multiplicity when admissible. -/
theorem exists_even_horizontal_of_height_eq_zero {r : List PrimitiveDirection}
    (hr : Admissible r) (h : height r = 0) :
    ∃ ρ : ℕ, Even ρ ∧ r.Perm (List.replicate ρ unitHorizontal) := by
  obtain ⟨ρ, s, hs, hPerm⟩ := exists_perm_replicate_horizontal r
  have hS : height s = 0 := by simpa [height_perm hPerm, height_append] using h
  have hNil : s = [] := by
    cases s with
    | nil => rfl
    | cons a t => have hp := hs a (by simp); simp only [height_cons] at hS; omega
  subst s
  simp only [List.append_nil] at hPerm
  obtain ⟨n, hn⟩ := hr.1
  rw [horizontalSum_perm hPerm] at hn
  have he : horizontalSum (List.replicate ρ unitHorizontal) = (ρ : ℤ) := by
    simp [horizontalSum, unitHorizontal]
  rw [he] at hn
  exact ⟨ρ, ⟨ρ / 2, by omega⟩, hPerm⟩

/-- Every height-two family consists of horizontal occurrences and either one
height-two occurrence or two height-one occurrences. -/
theorem exists_perm_of_height_eq_two {r : List PrimitiveDirection} (h : height r = 2) :
    (∃ ρ : ℕ, ∃ e : PrimitiveDirection, e.vertical = 2 ∧ r.Perm (List.replicate ρ unitHorizontal ++ [e])) ∨
    (∃ ρ : ℕ, ∃ k l : ℤ, l ≤ k ∧
      r.Perm (List.replicate ρ unitHorizontal ++ [heightOne k, heightOne l])) := by
  obtain ⟨ρ, s, hs, hPerm⟩ := exists_perm_replicate_horizontal r
  have hS : height s = 2 := by simpa [height_perm hPerm, height_append] using h
  cases s with
  | nil => simp at hS
  | cons a s =>
    cases s with
    | nil => exact Or.inl ⟨ρ, a, by simpa using hS, hPerm⟩
    | cons b t =>
      have ha := hs a (by simp)
      have hb := hs b (by simp)
      simp only [height_cons] at hS
      have ha' : a.vertical = 1 := by omega
      have hb' : b.vertical = 1 := by omega
      have ht : t = [] := by
        cases t with
        | nil => rfl
        | cons c t =>
          have hc := hs c (by simp)
          simp only [height_cons] at hS
          omega
      subst t
      have hA := eq_heightOne_of_vertical_eq_one a ha'
      have hB := eq_heightOne_of_vertical_eq_one b hb'
      rw [hA, hB] at hPerm
      rcases le_total b.horizontal a.horizontal with hle | hle
      · exact Or.inr ⟨ρ, a.horizontal, b.horizontal, hle, hPerm⟩
      · exact Or.inr ⟨ρ, b.horizontal, a.horizontal, hle,
          hPerm.trans ((List.Perm.swap _ _ []).append_left _)⟩

theorem horizontalSum_replicate_append (ρ : ℕ) (r : List PrimitiveDirection) :
    horizontalSum (List.replicate ρ unitHorizontal ++ r) = (ρ : ℤ) + horizontalSum r := by
  simp [horizontalSum, List.sum_append, unitHorizontal]

theorem cost_replicate_append (A x : ℝ) (ρ : ℕ) (r : List PrimitiveDirection) :
    cost A x (List.replicate ρ unitHorizontal ++ r) = (ρ : ℝ) + cost A x r := by
  have h : reducedLatticeVectorLength A x unitHorizontal.horizontal (unitHorizontal.vertical : ℤ) = 1 := by
    norm_num [reducedLatticeVectorLength, unitHorizontal, shearLength]
  simp [cost, List.sum_append, h]

theorem determinantSum_replicate_append (ρ : ℕ) (r : List PrimitiveDirection) :
    determinantSum (List.replicate ρ unitHorizontal ++ r) = ρ * height r + determinantSum r := by
  have h : unitHorizontal.detAbs = PrimitiveDirection.vertical := funext detAbs_unitHorizontal_left
  induction ρ with
  | zero => simp
  | succ ρ ih =>
    simp only [List.replicate_succ, List.cons_append, determinantSum, ih, h]
    change height (List.replicate ρ unitHorizontal ++ r) + (ρ * height r + determinantSum r) = _
    rw [height_append, height_replicate_horizontal, zero_add, Nat.succ_mul]
    omega

theorem pointIndex_replicate_append (ρ : ℕ) (r : List PrimitiveDirection) :
    pointIndex (List.replicate ρ unitHorizontal ++ r) = ρ + ρ * height r + pointIndex r := by
  simp only [pointIndex, List.length_append, List.length_replicate, determinantSum_replicate_append]
  omega

/-- The height-zero cost and lattice index are the horizontal multiplicity. -/
theorem exists_even_cost_eq_pointIndex_of_height_eq_zero (A x : ℝ) {r : List PrimitiveDirection}
    (hr : Admissible r) (h : height r = 0) : ∃ ρ : ℕ, Even ρ ∧ cost A x r = ρ ∧ pointIndex r = ρ := by
  obtain ⟨ρ, hEven, hPerm⟩ := exists_even_horizontal_of_height_eq_zero hr h
  rw [cost_perm A x hPerm, pointIndex_perm hPerm]
  have hCost := cost_replicate_append A x ρ []
  have hIndex := pointIndex_replicate_append ρ []
  exact ⟨ρ, hEven, by simpa [cost] using hCost, by simpa [pointIndex, determinantSum] using hIndex⟩

theorem pointIndex_two_heightOne (ρ : ℕ) {k l : ℤ} (hkl : l ≤ k) :
    pointIndex (List.replicate ρ unitHorizontal ++ [heightOne k, heightOne l]) = 3 * ρ + (k - l).toNat + 2 := by
  rw [pointIndex_replicate_append]
  have hNatAbs : (k - l).natAbs = (k - l).toNat := by omega
  simp [pointIndex, heightOne, determinantSum, detAbs, hNatAbs]
  omega

theorem cost_two_heightOne (A x : ℝ) (ρ : ℕ) (k l : ℤ) :
    cost A x (List.replicate ρ unitHorizontal ++ [heightOne k, heightOne l]) =
      (ρ : ℝ) + shearLength A (x + k) + shearLength A (x + l) := by
  rw [cost_replicate_append]
  simp [cost, heightOne, reducedLatticeVectorLength, add_comm, add_assoc]

theorem pointIndex_one_heightTwo (ρ : ℕ) {e : PrimitiveDirection} (he : e.vertical = 2) :
    pointIndex (List.replicate ρ unitHorizontal ++ [e]) = 3 * ρ + 1 := by
  rw [pointIndex_replicate_append]
  simp [pointIndex, determinantSum, he]
  omega

theorem cost_one_heightTwo (A x : ℝ) (ρ : ℕ) {e : PrimitiveDirection} (he : e.vertical = 2) :
    cost A x (List.replicate ρ unitHorizontal ++ [e]) = (ρ : ℝ) + shearLength (2 * A) (e.horizontal + 2 * x) := by
  rw [cost_replicate_append]
  simp [cost, reducedLatticeVectorLength, he]

end DirectionFamily

end MinMax.FlatTorus
