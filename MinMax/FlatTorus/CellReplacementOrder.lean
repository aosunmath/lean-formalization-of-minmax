import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Basic.Real.Basic

/-!
# Ordering replacements of finitely many regions

Replacing the regions with nonpositive mass change first keeps every
partial total below the larger endpoint total.
-/

namespace MinMax.FlatTorus

/-- An insertion of one region, with a predicate on the two stages. -/
def CellInsertion {I : Type*} [DecidableEq I] (s : Finset I) (P : Finset I → Prop)
    (A B : Finset I) : Prop :=
  ∃ i ∈ s, i ∉ A ∧ B = insert i A ∧ A ⊆ s ∧ B ⊆ s ∧ P A ∧ P B

private theorem cellInsertion_chain {I : Type*} [DecidableEq I] (s : Finset I) (P : Finset I → Prop)
    (A B : Finset I) (hAB : A ⊆ B) (hB : B ⊆ s) (hP : ∀ T, A ⊆ T → T ⊆ B → P T) :
    Relation.ReflTransGen (CellInsertion s P) A B := by
  by_cases he : A = B
  · subst B
    exact .refl
  · obtain ⟨i, hi⟩ := Finset.sdiff_nonempty.mpr (fun h => he (Finset.Subset.antisymm hAB h))
    obtain ⟨hiB, hiA⟩ := Finset.mem_sdiff.mp hi
    have hsub : insert i A ⊆ B := Finset.insert_subset hiB hAB
    have hAsub : A ⊆ insert i A := Finset.subset_insert i A
    have hStep : CellInsertion s P A (insert i A) :=
      ⟨i, hB hiB, hiA, rfl, hAB.trans hB, hsub.trans hB, hP A (Finset.Subset.refl _) hAB,
        hP (insert i A) hAsub hsub⟩
    have hLess : (B \ insert i A).card < (B \ A).card := by
      have hEq : B \ insert i A = (B \ A).erase i := by
        ext j
        simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_erase, not_or]
        tauto
      rw [hEq]
      exact Finset.card_erase_lt_of_mem hi
    exact .head hStep (cellInsertion_chain s P (insert i A) B hsub hB
      (fun T hT hTB => hP T (hAsub.trans hT) hTB))
termination_by (B \ A).card

/-- All partial sums can be kept below the larger of zero and the full
sum by inserting terms of nonpositive sign first. -/
theorem cellInsertion_partialSum_le {I : Type*} [DecidableEq I] (s : Finset I) (d : I → ℝ) :
    Relation.ReflTransGen
      (CellInsertion s (fun A => (∑ i ∈ A, d i) ≤ max 0 (∑ i ∈ s, d i))) ∅ s := by
  classical
  let negative := s.filter (fun i => d i ≤ 0)
  have hSub : negative ⊆ s := Finset.filter_subset _ _
  let P (A : Finset I) : Prop := (∑ i ∈ A, d i) ≤ max 0 (∑ i ∈ s, d i)
  have hLeft : Relation.ReflTransGen (CellInsertion s P) ∅ negative :=
    cellInsertion_chain s P ∅ negative (Finset.empty_subset _) hSub (fun A _ hA =>
      (Finset.sum_nonpos (fun i hi => (Finset.mem_filter.mp (hA hi)).2)).trans (le_max_left _ _))
  have hRight : Relation.ReflTransGen (CellInsertion s P) negative s :=
    cellInsertion_chain s P negative s hSub (Finset.Subset.refl _) (fun A hNA hAS =>
      (Finset.sum_le_sum_of_subset_of_nonneg hAS fun i hi hiA =>
        le_of_not_ge fun hn => hiA (hNA (Finset.mem_filter.mpr ⟨hi, hn⟩))).trans (le_max_right _ _))
  exact hLeft.trans hRight

end MinMax.FlatTorus
