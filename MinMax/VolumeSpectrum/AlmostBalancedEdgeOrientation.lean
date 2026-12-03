import MinMax.VolumeSpectrum.EvenEdgeDegreeOrientation
import Mathlib.Algebra.BigOperators.Ring.Nat

/-!
# Almost-balanced orientations of finite multigraphs

This module adjoins a hub vertex and one hub edge at every odd-degree vertex.  The enlarged
multigraph has even degree everywhere, so a balanced orientation restricts to an orientation of
the original graph whose imbalance is zero at even-degree vertices and one in absolute value at
odd-degree vertices.
-/

namespace MinMax

/-- The signed terminal-count imbalance of an endpoint orientation. -/
def edgeImbalance {E V : Type*} [Fintype E] [DecidableEq V]
    (a b t : E → V) (v : V) : ℤ :=
  2 * ((Finset.univ.filter fun e => t e = v).card : ℤ) - edgeDegree a b v

private abbrev OddVertex {E V : Type*} [Fintype E] [DecidableEq V]
    (a b : E → V) :=
  {v : V // Odd (edgeDegree a b v)}

private def extendedA {E V : Type*} [Fintype E] [DecidableEq V]
    (a b : E → V) : Sum E (OddVertex a b) → Option V
  | Sum.inl e => some (a e)
  | Sum.inr v => some v.1

private def extendedB {E V : Type*} [Fintype E] [DecidableEq V]
    (a b : E → V) : Sum E (OddVertex a b) → Option V
  | Sum.inl e => some (b e)
  | Sum.inr _ => none

private theorem card_filter_sum {A B : Type*} [Fintype A] [Fintype B]
    (p : Sum A B → Prop) [DecidablePred p] :
    (Finset.univ.filter p).card =
      (Finset.univ.filter fun a => p (Sum.inl a)).card +
        (Finset.univ.filter fun b => p (Sum.inr b)).card := by
  rw [← Fintype.card_subtype, ← Fintype.card_subtype, ← Fintype.card_subtype]
  simpa using Fintype.card_congr (Equiv.subtypeSum (p := p))

private theorem sum_edgeDegree_eq_twice_card {E V : Type*} [Fintype E] [Fintype V]
    [DecidableEq V] (a b : E → V) :
    ∑ v, edgeDegree a b v = 2 * Fintype.card E := by
  classical
  have ha := Finset.sum_card_fiberwise_eq_card_filter
    (Finset.univ : Finset E) (Finset.univ : Finset V) a
  have hb := Finset.sum_card_fiberwise_eq_card_filter
    (Finset.univ : Finset E) (Finset.univ : Finset V) b
  simp only [Finset.mem_univ, Finset.filter_true, Finset.card_univ] at ha hb
  simp only [edgeDegree, Finset.sum_add_distrib]
  omega

private theorem even_card_oddVertex {E V : Type*} [Fintype E] [Fintype V]
    [DecidableEq V] (a b : E → V) :
    Even (Fintype.card (OddVertex a b)) := by
  classical
  have hsum : Even (∑ v ∈ (Finset.univ : Finset V), edgeDegree a b v) := by
    rw [show ∑ v ∈ (Finset.univ : Finset V), edgeDegree a b v =
        ∑ v, edgeDegree a b v by simp]
    rw [sum_edgeDegree_eq_twice_card]
    exact ⟨Fintype.card E, by omega⟩
  have hodd :=
    (Finset.even_sum_iff_even_card_odd (s := (Finset.univ : Finset V))
      (fun v => edgeDegree a b v)).mp hsum
  rw [Fintype.card_subtype]
  exact hodd

private theorem card_oddVertex_fiber {E V : Type*} [Fintype E] [Fintype V]
    [DecidableEq V] (a b : E → V) (v : V) :
    (Finset.univ.filter fun o : OddVertex a b => o.1 = v).card =
      if Odd (edgeDegree a b v) then 1 else 0 := by
  classical
  by_cases hOdd : Odd (edgeDegree a b v)
  · have hfiber :
        (Finset.univ.filter fun o : OddVertex a b => o.1 = v) = {⟨v, hOdd⟩} := by
      ext o
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      constructor
      · intro ho
        exact Subtype.ext ho
      · intro ho
        simp [ho]
    rw [hfiber]
    simp [hOdd]
  · have hfiber :
        (Finset.univ.filter fun o : OddVertex a b => o.1 = v) = ∅ := by
      ext o
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
        iff_false]
      intro ho
      apply hOdd
      simpa [ho] using o.2
    rw [hfiber]
    simp [hOdd]

private theorem card_extendedA_some {E V : Type*} [Fintype E] [Fintype V]
    [DecidableEq V] (a b : E → V) (v : V) :
    (Finset.univ.filter fun e : Sum E (OddVertex a b) => extendedA a b e = some v).card =
      (Finset.univ.filter fun e => a e = v).card +
        (Finset.univ.filter fun o : OddVertex a b => o.1 = v).card := by
  classical
  rw [card_filter_sum]
  simp [extendedA]

private theorem card_extendedB_some {E V : Type*} [Fintype E] [Fintype V]
    [DecidableEq V] (a b : E → V) (v : V) :
    (Finset.univ.filter fun e : Sum E (OddVertex a b) => extendedB a b e = some v).card =
      (Finset.univ.filter fun e => b e = v).card := by
  classical
  rw [card_filter_sum]
  simp [extendedB]

private theorem card_extendedA_none {E V : Type*} [Fintype E] [Fintype V]
    [DecidableEq V] (a b : E → V) :
    (Finset.univ.filter fun e : Sum E (OddVertex a b) => extendedA a b e = none).card =
      0 := by
  classical
  rw [card_filter_sum]
  simp [extendedA]

private theorem card_extendedB_none {E V : Type*} [Fintype E] [Fintype V]
    [DecidableEq V] (a b : E → V) :
    (Finset.univ.filter fun e : Sum E (OddVertex a b) => extendedB a b e = none).card =
      Fintype.card (OddVertex a b) := by
  classical
  rw [card_filter_sum]
  simp [extendedB]

private theorem edgeDegree_extended_some {E V : Type*} [Fintype E] [Fintype V]
    [DecidableEq V] (a b : E → V) (v : V) :
    edgeDegree (extendedA a b) (extendedB a b) (some v) =
      edgeDegree a b v + if Odd (edgeDegree a b v) then 1 else 0 := by
  classical
  change
    (Finset.univ.filter fun e => extendedA a b e = some v).card +
        (Finset.univ.filter fun e => extendedB a b e = some v).card = _
  rw [card_extendedA_some, card_extendedB_some, card_oddVertex_fiber]
  rw [show edgeDegree a b v =
      (Finset.univ.filter fun e => a e = v).card +
        (Finset.univ.filter fun e => b e = v).card by rfl]
  omega

private theorem edgeDegree_extended_none {E V : Type*} [Fintype E] [Fintype V]
    [DecidableEq V] (a b : E → V) :
    edgeDegree (extendedA a b) (extendedB a b) none =
      Fintype.card (OddVertex a b) := by
  classical
  change
    (Finset.univ.filter fun e => extendedA a b e = none).card +
        (Finset.univ.filter fun e => extendedB a b e = none).card = _
  rw [card_extendedA_none, card_extendedB_none]
  simp

private theorem extended_even {E V : Type*} [Fintype E] [Fintype V]
    [DecidableEq V] (a b : E → V) (v : Option V) :
    Even (edgeDegree (extendedA a b) (extendedB a b) v) := by
  classical
  cases v with
  | none =>
      rw [edgeDegree_extended_none]
      exact even_card_oddVertex a b
  | some v =>
      rw [edgeDegree_extended_some]
      rcases Nat.even_or_odd (edgeDegree a b v) with hEven | hOdd
      · rcases hEven with ⟨k, hk⟩
        have hNotOdd : ¬Odd (edgeDegree a b v) := by
          intro hOdd
          rcases hOdd with ⟨l, hl⟩
          omega
        simpa [hNotOdd] using (show Even (edgeDegree a b v) from ⟨k, hk⟩)
      · simp [hOdd]

/-- Every finite labeled multigraph admits an endpoint orientation with zero signed imbalance at
each even-degree vertex and signed imbalance `1` or `-1` at each odd-degree vertex.  Self-loops
and parallel edges are allowed. -/
theorem exists_almost_balanced_orientation {E V : Type*} [Fintype E] [Fintype V]
    [DecidableEq V] (a b : E → V) :
    ∃ t : E → V, (∀ e, t e = a e ∨ t e = b e) ∧
      ∀ v,
        (Even (edgeDegree a b v) → edgeImbalance a b t v = 0) ∧
        (Odd (edgeDegree a b v) →
          edgeImbalance a b t v = 1 ∨ edgeImbalance a b t v = -1) := by
  classical
  obtain ⟨T, hT_endpoint, hT_balanced⟩ :=
    exists_balanced_orientation (extendedA a b) (extendedB a b) (extended_even a b)
  let t : E → V := fun e => (T (Sum.inl e)).getD (a e)
  have ht_endpoint (e : E) : t e = a e ∨ t e = b e := by
    rcases hT_endpoint (Sum.inl e) with h | h
    · left
      simp [t, extendedA, h]
    · right
      simp [t, extendedB, h]
  refine ⟨t, ht_endpoint, ?_⟩
  intro v
  let added :=
    (Finset.univ.filter fun o : OddVertex a b => T (Sum.inr o) = some v).card
  have hinl :
      (Finset.univ.filter fun e : E => T (Sum.inl e) = some v).card =
        (Finset.univ.filter fun e => t e = v).card := by
    congr 1
    ext e
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rcases hT_endpoint (Sum.inl e) with h | h
    · simp [t, extendedA, h]
    · simp [t, extendedB, h]
  have hsplit :
      (Finset.univ.filter fun e : Sum E (OddVertex a b) => T e = some v).card =
        (Finset.univ.filter fun e : E => T (Sum.inl e) = some v).card + added := by
    dsimp [added]
    rw [← Fintype.card_subtype, ← Fintype.card_subtype, ← Fintype.card_subtype]
    simpa using Fintype.card_congr
      (Equiv.subtypeSum (p := fun e : Sum E (OddVertex a b) => T e = some v))
  have hcount :
      (Finset.univ.filter fun e => t e = v).card + added =
        (edgeDegree a b v + if Odd (edgeDegree a b v) then 1 else 0) / 2 := by
    rw [← hinl, ← hsplit, hT_balanced, edgeDegree_extended_some]
  constructor
  · intro hEven
    have hNotOdd : ¬Odd (edgeDegree a b v) := by
      intro hOdd
      rcases hEven with ⟨k, hk⟩
      rcases hOdd with ⟨l, hl⟩
      omega
    have hadded : added = 0 := by
      dsimp [added]
      rw [Finset.card_eq_zero]
      ext o
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
        iff_false]
      intro ho
      rcases hT_endpoint (Sum.inr o) with h | h
      · have hov : o.1 = v := Option.some.inj (h.symm.trans ho)
        exact hNotOdd (by simpa [hov] using o.2)
      · simp [extendedB] at h
        simp [h] at ho
    simp [hNotOdd, hadded] at hcount
    simp [edgeImbalance]
    rcases hEven with ⟨k, hk⟩
    norm_num at *
    omega
  · intro hOdd
    have hadded : added ≤ 1 := by
      apply Finset.card_le_one.mpr
      intro x hx y hy
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx hy
      have value_eq (o : OddVertex a b) (ho : T (Sum.inr o) = some v) : o.1 = v := by
        rcases hT_endpoint (Sum.inr o) with h | h
        · exact Option.some.inj (h.symm.trans ho)
        · simp [extendedB] at h
          simp [h] at ho
      exact Subtype.ext ((value_eq x hx).trans (value_eq y hy).symm)
    simp [hOdd] at hcount
    rcases hOdd with ⟨k, hk⟩
    rcases Nat.eq_zero_or_pos added with hz | hp
    · left
      simp [edgeImbalance]
      norm_num at *
      omega
    · right
      simp [edgeImbalance]
      norm_num at *
      omega

end MinMax
