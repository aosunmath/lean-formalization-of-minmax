import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fin.SuccPred
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FinCases

/-!
# Sign simplices of the projective cross-polytope

A top simplex of the boundary of a cross-polytope selects one sign for
each coordinate. Modulo the antipodal identification we choose the sign
of the first coordinate to be positive. Over `ZMod 2`, the top simplex
sum has zero boundary, and the product of adjacent sign changes evaluates
to one on it.
-/

namespace MinMax.ProjectiveSignSimplices

open scoped BigOperators

/-- Top-dimensional sign patterns with the first sign fixed. -/
abbrev Pattern (n : ℕ) := {s : Fin (n + 1) → ZMod 2 // s 0 = 0}

private theorem add_self_eq_zero (a : ZMod 2) : a + a = 0 := by
  rw [← two_mul]
  have ht : (2 : ZMod 2) = 0 := by decide
  rw [ht, zero_mul]

private theorem eq_zero_or_one (a : ZMod 2) : a = 0 ∨ a = 1 := by
  fin_cases a
  · exact Or.inl rfl
  · exact Or.inr rfl

/-- The sign change between adjacent vertices of the simplex. -/
def edgeChange {n : ℕ} (s : Pattern n) (j : Fin n) : ZMod 2 :=
  s.val j.castSucc + s.val j.succ

private def alternating (n : ℕ) : Pattern n :=
  ⟨fun i => i.val, by simp⟩

@[simp] private theorem edgeChange_alternating {n : ℕ} (j : Fin n) :
    edgeChange (alternating n) j = 1 := by
  change (j.val : ZMod 2) + ((j.val + 1 : ℕ) : ZMod 2) = 1
  rw [Nat.cast_add, Nat.cast_one, ← add_assoc, add_self_eq_zero, zero_add]

private theorem eq_alternating_of_edgeChange {n : ℕ} (s : Pattern n)
    (h : ∀ j, edgeChange s j = 1) : s = alternating n := by
  apply Subtype.ext
  funext i
  change s.val i = (i.val : ZMod 2)
  induction i using Fin.induction with
  | zero => exact s.property
  | succ j hj =>
    have hstep := congrArg (s.val j.castSucc + ·) (h j)
    simp only [edgeChange, ← add_assoc, add_self_eq_zero, zero_add] at hstep
    rw [hstep, hj]
    simp

/-- The product of the adjacent sign changes evaluates to one on the
sum of the top-dimensional projective sign simplices. -/
theorem sum_prod_edgeChange (n : ℕ) :
    ∑ s : Pattern n, ∏ j : Fin n, edgeChange s j = 1 := by
  classical
  rw [Fintype.sum_eq_single (alternating n)]
  · simp
  intro s hs
  have hnot : ¬∀ j, edgeChange s j = 1 :=
    fun h => hs (eq_alternating_of_edgeChange s h)
  obtain ⟨j, hj⟩ := not_forall.mp hnot
  exact Finset.prod_eq_zero (Finset.mem_univ j) ((eq_zero_or_one _).resolve_right hj)

private def translatePattern {n : ℕ} (a : Fin (n + 1) → ZMod 2) (s : Pattern n) : Pattern n :=
  ⟨fun j => s.val j + a j + a 0, by simp only [s.property, zero_add, add_self_eq_zero]⟩

private theorem translatePattern_involutive {n : ℕ} (a : Fin (n + 1) → ZMod 2) :
    Function.Involutive (translatePattern a) := by
  intro s
  apply Subtype.ext
  funext j
  change s.val j + a j + a 0 + a j + a 0 = s.val j
  rw [show ∀ x y z : ZMod 2, x + y + z + y + z = x + (y + y) + (z + z) from
    fun x y z => by abel, add_self_eq_zero, add_self_eq_zero, add_zero, add_zero]

/-- The evaluation is independent of the chosen lifts at the vertices. -/
theorem sum_prod_edgeChange_shifted {n : ℕ} (a : Fin (n + 1) → ZMod 2) :
    ∑ s : Pattern n, ∏ j : Fin n,
      ((s.val j.castSucc + a j.castSucc) + (s.val j.succ + a j.succ)) = 1 := by
  have heq (s : Pattern n) (j : Fin n) :
      (s.val j.castSucc + a j.castSucc) + (s.val j.succ + a j.succ) =
        edgeChange (translatePattern a s) j := by
    change _ = (s.val j.castSucc + a j.castSucc + a 0) + (s.val j.succ + a j.succ + a 0)
    rw [show ∀ x y z : ZMod 2, x + z + (y + z) = x + y + (z + z) from
      fun x y z => by abel, add_self_eq_zero, add_zero]
  simp_rw [heq]
  exact ((translatePattern_involutive a).bijective.sum_comp
    (fun s => ∏ j : Fin n, edgeChange s j)).trans (sum_prod_edgeChange n)

private def faceToggle {n : ℕ} (i : Fin (n + 2)) (s : Pattern (n + 1)) : Pattern (n + 1) :=
  ⟨fun j => s.val j + (if j = i then 1 else 0) + (if i = 0 then 1 else 0), by
    simp only [s.property, zero_add, eq_comm (a := (0 : Fin (n + 2))), add_self_eq_zero]⟩

private theorem faceToggle_involutive {n : ℕ} (i : Fin (n + 2)) :
    Function.Involutive (faceToggle i) := by
  intro s
  apply Subtype.ext
  funext j
  change s.val j + (if j = i then 1 else 0) + (if i = 0 then 1 else 0) +
    (if j = i then 1 else 0) + (if i = 0 then 1 else 0) = s.val j
  rw [show ∀ a b c : ZMod 2, a + b + c + b + c = a + (b + b) + (c + c) from
    fun a b c => by abel, add_self_eq_zero, add_self_eq_zero, add_zero, add_zero]

private theorem faceToggle_ne_self {n : ℕ} (i : Fin (n + 2)) (s : Pattern (n + 1)) :
    faceToggle i s ≠ s := by
  intro h
  by_cases hi : i = 0
  · subst i
    have he := congrArg (fun t : Pattern (n + 1) => t.val (1 : Fin (n + 2))) h
    have hne : (1 : Fin (n + 2)) ≠ 0 := by
      intro hz
      have := congrArg Fin.val hz
      simp at this
    simp [faceToggle, hne] at he
  · have he := congrArg (fun t : Pattern (n + 1) => t.val i) h
    simp [faceToggle, hi] at he

/-- All restrictions to a fixed codimension-one face cancel in pairs in
the top simplex sum. A test on the face may depend on the signs up to
simultaneous reversal. -/
theorem sum_face_eq_zero {n : ℕ} (i : Fin (n + 2))
    (φ : (Fin (n + 1) → ZMod 2) → ZMod 2)
    (hφ : ∀ s : Fin (n + 1) → ZMod 2, φ (fun j => s j + 1) = φ s) :
    ∑ s : Pattern (n + 1), φ (s.val ∘ i.succAbove) = 0 := by
  classical
  apply Finset.sum_ninvolution (faceToggle i)
  · intro s
    have he : (faceToggle i s).val ∘ i.succAbove =
        fun j => s.val (i.succAbove j) + (if i = 0 then 1 else 0) := by
      funext j
      simp [faceToggle, Fin.succAbove_ne]
    rw [he]
    by_cases hi : i = 0
    · simpa [hi, Function.comp_def, hφ] using add_self_eq_zero (φ (s.val ∘ i.succAbove))
    · simpa [hi, Function.comp_def] using add_self_eq_zero (φ (s.val ∘ i.succAbove))
  · exact fun s _ => faceToggle_ne_self i s
  · exact fun _ => Finset.mem_univ _
  · exact faceToggle_involutive i

end MinMax.ProjectiveSignSimplices
