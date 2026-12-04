import Mathlib.Data.ZMod.Basic
import Mathlib.MeasureTheory.MeasurableSpace.Basic
import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
import Mathlib.Order.SymmDiff

/-! # Odd coverage by a finite family of carriers -/

namespace MinMax.FlatTorus

open Filter MeasureTheory Set
open scoped BigOperators symmDiff

variable {ι α : Type*}

/-- The points lying in an odd number of the indexed carriers. -/
noncomputable def finiteParityCarrier (s : Finset ι) (C : ι → Set α) : Set α := by
  classical
  exact {q | (∑ i ∈ s, (C i).indicator (fun _ => (1 : ZMod 2)) q) = 1}

theorem mem_finiteParityCarrier (s : Finset ι) (C : ι → Set α) (q : α) :
    q ∈ finiteParityCarrier s C ↔ (∑ i ∈ s, (C i).indicator (fun _ => (1 : ZMod 2)) q) = 1 :=
  Iff.rfl

@[simp] theorem finiteParityCarrier_empty (C : ι → Set α) : finiteParityCarrier ∅ C = ∅ := by
  ext q
  simp [mem_finiteParityCarrier]

theorem finiteParityCarrier_insert [DecidableEq ι] (s : Finset ι) (C : ι → Set α)
    {i : ι} (hi : i ∉ s) : finiteParityCarrier (insert i s) C = C i ∆ finiteParityCarrier s C := by
  ext q
  rw [mem_finiteParityCarrier, Finset.sum_insert hi]
  simp only [mem_symmDiff, mem_finiteParityCarrier]
  let a : ZMod 2 := ∑ j ∈ s, (C j).indicator (fun _ => (1 : ZMod 2)) q
  change (C i).indicator (fun _ => (1 : ZMod 2)) q + a = 1 ↔
    q ∈ C i ∧ a ≠ 1 ∨ a = 1 ∧ q ∉ C i
  have hCases (b : ZMod 2) : b = 0 ∨ b = 1 := by
    fin_cases b
    · exact Or.inl rfl
    · exact Or.inr rfl
  rcases hCases a with ha | ha <;> by_cases hq : q ∈ C i <;> simp [hq, ha]

/-- Finite odd coverage is measurable for measurable carriers. -/
theorem measurableSet_finiteParityCarrier [MeasurableSpace α] (s : Finset ι) (C : ι → Set α)
    (hC : ∀ i ∈ s, MeasurableSet (C i)) : MeasurableSet (finiteParityCarrier s C) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
      rw [finiteParityCarrier_insert s C hi]
      exact (hC i (Finset.mem_insert_self i s)).symmDiff (ih (fun j hj => hC j (Finset.mem_insert_of_mem hj)))

/-- Restriction to a fixed set commutes with finite odd coverage. -/
theorem finiteParityCarrier_inter (s : Finset ι) (C : ι → Set α) (E : Set α) :
    finiteParityCarrier s (fun i => C i ∩ E) = finiteParityCarrier s C ∩ E := by
  ext q
  change q ∈ finiteParityCarrier s (fun i => C i ∩ E) ↔ q ∈ finiteParityCarrier s C ∧ q ∈ E
  simp only [mem_finiteParityCarrier]
  by_cases hq : q ∈ E
  · have hEval (i : ι) : (C i ∩ E).indicator (fun _ => (1 : ZMod 2)) q =
        (C i).indicator (fun _ => (1 : ZMod 2)) q := by
      by_cases hi : q ∈ C i
      · have hi' : q ∈ C i ∩ E := ⟨hi, hq⟩
        rw [indicator_of_mem hi', indicator_of_mem hi]
      · have hi' : q ∉ C i ∩ E := fun h => hi h.1
        rw [indicator_of_notMem hi', indicator_of_notMem hi]
    simp only [hEval, hq, and_true]
  · have hEval (i : ι) : (C i ∩ E).indicator (fun _ => (1 : ZMod 2)) q = 0 :=
      indicator_of_notMem (fun h => hq h.2) _
    simp only [hEval, Finset.sum_const_zero, zero_ne_one, hq, and_false]

/-- Almost-everywhere replacement of the individual carriers preserves
finite odd coverage almost everywhere. -/
theorem finiteParityCarrier_congr_ae [MeasurableSpace α] {μ : Measure α}
    (s : Finset ι) {C D : ι → Set α} (h : ∀ i ∈ s, C i =ᵐ[μ] D i) :
    finiteParityCarrier s C =ᵐ[μ] finiteParityCarrier s D := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
      rw [finiteParityCarrier_insert s C hi, finiteParityCarrier_insert s D hi]
      exact ae_eq_set_symmDiff (h i (Finset.mem_insert_self i s))
        (ih (fun j hj => h j (Finset.mem_insert_of_mem hj)))

end MinMax.FlatTorus
