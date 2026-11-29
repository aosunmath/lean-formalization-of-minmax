import MinMax.FlatTorus.RigidityDirectionFamilies
import Mathlib.Data.List.Sort
import Mathlib.Algebra.Order.Field.Rat

/-!
# Angular ordering of primitive directions

Sorting by decreasing horizontal-to-vertical ratio gives nonnegative
determinants for all ordered pairs. The horizontal direction comes first.
-/

namespace MinMax.FlatTorus.PrimitiveDirection

private noncomputable def horizontalRatio (e : PrimitiveDirection) : WithTop ℚ :=
  if e.vertical = 0 then ⊤ else ((e.horizontal : ℚ) / (e.vertical : ℚ) : ℚ)

private theorem det_nonneg_of_ratio_ge {e f : PrimitiveDirection}
    (h : f.horizontalRatio ≤ e.horizontalRatio) :
    0 ≤ e.horizontal * (f.vertical : ℤ) - f.horizontal * (e.vertical : ℤ) := by
  by_cases he : e.vertical = 0
  · simp [he, e.horizontal_unit he]
  have heQ : 0 < (e.vertical : ℚ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero he)
  by_cases hf : f.vertical = 0
  · exact False.elim ((WithTop.coe_lt_top ((e.horizontal : ℚ) / e.vertical)).not_ge
      (by simpa only [horizontalRatio, ite_eq_left hf, ite_eq_right he] using h))
  have hfQ : 0 < (f.vertical : ℚ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hf)
  have h' : (f.horizontal : ℚ) / f.vertical ≤ (e.horizontal : ℚ) / e.vertical := by
    simpa only [horizontalRatio, ite_eq_right he, ite_eq_right hf, WithTop.coe_le_coe] using h
  have hCross : (f.horizontal : ℚ) * e.vertical ≤ (e.horizontal : ℚ) * f.vertical :=
    (div_le_div_iff₀ hfQ heQ).mp h'
  exact sub_nonneg.mpr (by exact_mod_cast hCross)

/-- A family can be ordered so that every earlier direction has nonnegative
determinant with every later direction. -/
theorem exists_perm_pairwise_det_nonneg (r : List PrimitiveDirection) :
    ∃ s : List PrimitiveDirection, r.Perm s ∧ s.Pairwise (fun e f =>
      0 ≤ e.horizontal * (f.vertical : ℤ) - f.horizontal * (e.vertical : ℤ)) := by
  classical
  let leRatio (e f : PrimitiveDirection) : Bool := decide (f.horizontalRatio ≤ e.horizontalRatio)
  let s := r.mergeSort leRatio
  have hOrder : s.Pairwise (fun e f => leRatio e f) := by
    apply List.pairwise_mergeSort
    · intro a b c hab hbc
      exact decide_eq_true (le_trans (of_decide_eq_true hbc) (of_decide_eq_true hab))
    · intro a b
      simpa only [Bool.or_eq_true, leRatio, decide_eq_true_eq] using
        (le_total b.horizontalRatio a.horizontalRatio)
  exact ⟨s, (List.mergeSort_perm r leRatio).symm, hOrder.imp (fun h =>
    det_nonneg_of_ratio_ge (of_decide_eq_true h))⟩

end MinMax.FlatTorus.PrimitiveDirection
