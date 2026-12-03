import Mathlib.Data.Fintype.Perm
import Mathlib.Data.List.NodupEquivFin
import Mathlib.GroupTheory.Perm.Cycle.Concrete
import Mathlib.Topology.MetricSpace.Lipschitz
import Mathlib.Tactic

/-!
# Finite signed endpoint matching duality

For two finite endpoint families in a pseudometric space, a minimum-cost
matching is calibrated by a real-valued `1`-Lipschitz function.  The finite
difference constraints behind the calibration are solved by shortest simple
paths: optimality makes every simple directed cycle have nonnegative weight.
-/

namespace MinMax

open Function

private def pathWeight {α : Type*} (w : α → α → ℝ) : List α → ℝ
  | [] => 0
  | [_] => 0
  | a :: b :: l => w a b + pathWeight w (b :: l)

private def cycleWeight {α : Type*} (w : α → α → ℝ) : List α → ℝ
  | [] => 0
  | a :: l => pathWeight w (a :: l) + w ((a :: l).getLast (by simp)) a

private theorem pathWeight_append_singleton {α : Type*} (w : α → α → ℝ)
    {l : List α} (hl : l ≠ []) (b : α) :
    pathWeight w (l ++ [b]) = pathWeight w l + w (l.getLast hl) b := by
  induction l with
  | nil => simp at hl
  | cons a l ih =>
      rcases l with _ | ⟨c, l⟩
      · simp [pathWeight]
      · simp only [List.cons_append, pathWeight]
        rw [show c :: (l ++ [b]) = (c :: l) ++ [b] by rfl, ih (by simp)]
        simp only [add_assoc]
        congr 2

private theorem pathWeight_append {α : Type*} (w : α → α → ℝ)
    {l r : List α} (hl : l ≠ []) (hr : r ≠ []) :
    pathWeight w (l ++ r) =
      pathWeight w l + w (l.getLast hl) (r.head hr) + pathWeight w r := by
  induction l with
  | nil => simp at hl
  | cons a l ih =>
      rcases l with _ | ⟨c, l⟩
      · rcases r with _ | ⟨b, r⟩
        · simp at hr
        · simp [pathWeight]
      · simp only [List.cons_append, pathWeight]
        rw [show c :: (l ++ r) = (c :: l) ++ r by rfl, ih (by simp)]
        simp only [add_assoc]
        congr 2

private theorem pathWeight_append_cycle {α : Type*} (w : α → α → ℝ)
    (a b : List α) (j : α) :
    pathWeight w ((a ++ [j]) ++ b ++ [j]) =
      pathWeight w (a ++ [j]) + cycleWeight w (j :: b) := by
  rw [show (a ++ [j]) ++ b ++ [j] = (a ++ [j]) ++ (b ++ [j]) by simp]
  rw [pathWeight_append w (by simp) (by simp)]
  rcases b with _ | ⟨c, b⟩
  · simp [cycleWeight, pathWeight]
  · rw [pathWeight_append_singleton w (l := c :: b) (by simp) j]
    simp [cycleWeight, pathWeight, add_assoc]

private theorem pathWeight_eq_sum {α : Type*} (w : α → α → ℝ) (l : List α) :
    pathWeight w l = ∑ i : Fin (l.length - 1),
      w (l.get ⟨i, by omega⟩) (l.get ⟨i + 1, by omega⟩) := by
  induction l with
  | nil => simp [pathWeight]
  | cons a l ih =>
      rcases l with _ | ⟨b, l⟩
      · simp [pathWeight]
      · rw [pathWeight, ih]
        simp only [List.length_cons, Nat.succ_sub_one]
        rw [Fin.sum_univ_succ]
        simp only [Fin.val_zero, Fin.val_succ, List.get_cons_succ]
        congr 1

private theorem cycleWeight_eq_sum_get {α : Type*} [DecidableEq α]
    (w : α → α → ℝ) {l : List α} (hl : l.Nodup) :
    cycleWeight w l = ∑ i : Fin l.length, w (l.get i) (l.formPerm (l.get i)) := by
  rcases l with _ | ⟨a, l⟩
  · simp [cycleWeight]
  · rw [cycleWeight, pathWeight_eq_sum]
    simp only [List.length_cons, Nat.succ_sub_one]
    rw [Fin.sum_univ_castSucc]
    have hform (i : Fin (a :: l).length) :
        (a :: l).formPerm ((a :: l).get i) =
          (a :: l).get ⟨(i + 1) % (a :: l).length, Nat.mod_lt _ (by simp)⟩ := by
      exact List.formPerm_apply_getElem (a :: l) hl i i.isLt
    congr 1
    · apply Finset.sum_congr rfl
      intro i _
      congr 2
      rw [hform]
      congr 1
      apply Fin.ext
      simp only [Fin.val_castSucc, List.length_cons]
      rw [Nat.mod_eq_of_lt]
      omega
    · congr 2
      · simp [List.getLast_eq_getElem]
      · rw [hform]
        simp

private theorem cycleWeight_eq_sum_formPerm {α : Type*} [Fintype α] [DecidableEq α]
    (w : α → α → ℝ) (hdiag : ∀ i, w i i = 0) {l : List α} (hl : l.Nodup) :
    cycleWeight w l = ∑ i, w i (l.formPerm i) := by
  classical
  rw [cycleWeight_eq_sum_get w hl]
  have he := Equiv.sum_comp (hl.getEquiv l)
    (fun x : {x // x ∈ l} => w x (l.formPerm x))
  change (∑ i : Fin l.length, w (l.get i) (l.formPerm (l.get i))) =
    ∑ x : {x // x ∈ l}, w x (l.formPerm x) at he
  rw [he]
  rw [← Finset.sum_subtype l.toFinset (by simp) (fun x => w x (l.formPerm x))]
  exact Finset.sum_subset (Finset.subset_univ l.toFinset) fun x _ hx => by
    rw [List.formPerm_apply_of_notMem (by simpa using hx), hdiag]

private abbrev SimplePath (α : Type*) := {l : List α // l.Nodup}

private abbrev SimplePathTo (α : Type*) (j : α) :=
  {l : SimplePath α // l.1.getLast? = some j}

private noncomputable instance {α : Type*} [Fintype α] [DecidableEq α] (j : α) :
    Fintype (SimplePathTo α j) := Fintype.ofFinite _

private theorem exists_feasiblePotential_of_perm_sum_nonneg
    {α : Type*} [Fintype α] [DecidableEq α] (w : α → α → ℝ)
    (hdiag : ∀ i, w i i = 0)
    (hperm : ∀ τ : Equiv.Perm α, 0 ≤ ∑ i, w i (τ i)) :
    ∃ potential : α → ℝ, ∀ i j, potential j - potential i ≤ w i j := by
  classical
  have hpaths (j : α) : (Finset.univ : Finset (SimplePathTo α j)).Nonempty := by
    refine ⟨⟨⟨[j], by simp⟩, by simp⟩, Finset.mem_univ _⟩
  choose P hPmem hPmin using fun j => Finset.exists_min_image
    (Finset.univ : Finset (SimplePathTo α j))
      (fun l => pathWeight w l.1.1) (hpaths j)
  let potential (j : α) := pathWeight w (P j).1.1
  refine ⟨potential, fun i j => ?_⟩
  let l := (P i).1.1
  have hlnodup : l.Nodup := (P i).1.2
  have hlast? : l.getLast? = some i := (P i).2
  have hlne : l ≠ [] := by
    intro hl
    simp [hl] at hlast?
  have hlast : l.getLast hlne = i := by
    apply Option.some.inj
    rw [← List.getLast?_eq_getLast_of_ne_nil hlne, hlast?]
  rw [sub_le_iff_le_add]
  change pathWeight w (P j).1.1 ≤ w i j + pathWeight w l
  by_cases hj : j ∈ l
  · obtain ⟨a, b, hab⟩ := List.mem_iff_append.mp hj
    have hfullNodup : (a ++ j :: b).Nodup := by simpa only [hab] using hlnodup
    have hfullNe : a ++ j :: b ≠ [] := by simp
    have hlastFull : (a ++ j :: b).getLast hfullNe = i := by
      exact (List.getLast_congr hfullNe hlne hab.symm).trans hlast
    have hpref : (a ++ [j]).Nodup := by
      apply List.Nodup.of_append_left (l₂ := b)
      simpa only [List.append_assoc, List.singleton_append] using hfullNodup
    let Q : SimplePathTo α j := ⟨⟨a ++ [j], hpref⟩, by simp⟩
    have hmin := hPmin j Q (Finset.mem_univ Q)
    have hcycleNodup : (j :: b).Nodup := by
      apply List.Nodup.of_append_right (l₁ := a)
      exact hfullNodup
    have hcycle : 0 ≤ cycleWeight w (j :: b) := by
      rw [cycleWeight_eq_sum_formPerm w hdiag hcycleNodup]
      exact hperm (j :: b).formPerm
    have happ := pathWeight_append_singleton w hfullNe j
    rw [hlastFull] at happ
    have hsplit := pathWeight_append_cycle w a b j
    change pathWeight w (P j).1.1 ≤ pathWeight w (a ++ [j]) at hmin
    rw [hab]
    simp only [List.append_assoc, List.singleton_append] at hsplit
    simp only [List.append_assoc] at happ
    linarith
  · let Q : SimplePathTo α j := ⟨⟨l ++ [j], by
        rw [List.nodup_append]
        refine ⟨hlnodup, by simp, ?_⟩
        intro a ha b hb
        simp only [List.mem_singleton] at hb
        subst b
        exact fun h => hj (h ▸ ha)⟩, by simp⟩
    have hmin := hPmin j Q (Finset.mem_univ Q)
    have happ := pathWeight_append_singleton w hlne j
    rw [hlast] at happ
    change pathWeight w (P j).1.1 ≤ pathWeight w (l ++ [j]) at hmin
    simpa only [add_comm] using hmin.trans_eq happ

private theorem exists_min_matching {α : Type*} [Fintype α] [DecidableEq α]
    (c : α → α → ℝ) :
    ∃ σ : Equiv.Perm α, ∀ τ : Equiv.Perm α, (∑ i, c i (σ i)) ≤ ∑ i, c i (τ i) := by
  classical
  obtain ⟨σ, _, hσ⟩ := Finset.exists_min_image
    (Finset.univ : Finset (Equiv.Perm α)) (fun τ => ∑ i, c i (τ i)) Finset.univ_nonempty
  exact ⟨σ, fun τ => hσ τ (Finset.mem_univ τ)⟩

/-- A minimum matching between two finite endpoint families is calibrated by a
real-valued `1`-Lipschitz function. Repeated endpoints are allowed. -/
theorem exists_perm_lipschitzWith_one_sum_dist_eq_sum_sub
    {X : Type*} [PseudoMetricSpace X] {n : ℕ} (p q : Fin n → X) :
    ∃ (σ : Equiv.Perm (Fin n)) (f : X → ℝ), LipschitzWith 1 f ∧
      (∑ i, dist (p i) (q (σ i))) = ∑ i, (f (q i) - f (p i)) := by
  classical
  by_cases hn : n = 0
  · subst n
    refine ⟨Equiv.refl _, fun _ => 0, (LipschitzWith.const (α := X) 0).weaken (by simp), by simp⟩
  · have hnpos : 0 < n := Nat.pos_of_ne_zero hn
    obtain ⟨σ, hσ⟩ := exists_min_matching (fun i j => dist (p i) (q j))
    let q' (i : Fin n) := q (σ i)
    let w (i j : Fin n) := dist (p i) (q' j) - dist (p i) (q' i)
    have hwdiag (i : Fin n) : w i i = 0 := by simp [w]
    have hwperm (τ : Equiv.Perm (Fin n)) : 0 ≤ ∑ i, w i (τ i) := by
      have h := hσ (τ.trans σ)
      rw [← sub_nonneg] at h
      simpa only [w, q', Equiv.trans_apply, Finset.sum_sub_distrib] using h
    obtain ⟨potential, hpotential⟩ :=
      exists_feasiblePotential_of_perm_sum_nonneg w hwdiag hwperm
    let cone (i : Fin n) (x : X) :=
      dist (p i) x + potential i - dist (p i) (q' i)
    have hindices : (Finset.univ : Finset (Fin n)).Nonempty :=
      ⟨⟨0, hnpos⟩, Finset.mem_univ _⟩
    choose k hk hmin using fun x : X => Finset.exists_min_image
      (Finset.univ : Finset (Fin n)) (fun i => cone i x) hindices
    let f (x : X) := cone (k x) x
    have hfmin (x : X) (i : Fin n) : f x ≤ cone i x := by
      exact hmin x i (Finset.mem_univ i)
    have hfLip : LipschitzWith 1 f := LipschitzWith.of_le_add fun x y => by
      calc
        f x ≤ cone (k y) x := hfmin x (k y)
        _ ≤ cone (k y) y + dist x y := by
          dsimp [cone]
          have htri := dist_triangle (p (k y)) y x
          rw [dist_comm y x] at htri
          linarith
        _ = f y + dist x y := rfl
    have hfq (i : Fin n) : f (q' i) = potential i := by
      apply le_antisymm
      · calc
          f (q' i) ≤ cone i (q' i) := hfmin (q' i) i
          _ = potential i := by simp [cone]
      · have hp := hpotential (k (q' i)) i
        dsimp [w] at hp
        dsimp [f, cone]
        linarith
    have hfp (i : Fin n) : f (p i) = potential i - dist (p i) (q' i) := by
      apply le_antisymm
      · calc
          f (p i) ≤ cone i (p i) := hfmin (p i) i
          _ = potential i - dist (p i) (q' i) := by simp [cone]
      · have hp := hpotential (k (p i)) i
        have htri := dist_triangle (p (k (p i))) (p i) (q' i)
        dsimp [w] at hp
        dsimp [f, cone]
        linarith
    refine ⟨σ, f, hfLip, ?_⟩
    calc
      (∑ i, dist (p i) (q (σ i))) = ∑ i, (f (q' i) - f (p i)) := by
        apply Finset.sum_congr rfl
        intro i _
        rw [hfq, hfp]
        simp only [q']
        ring
      _ = (∑ i, f (q' i)) - ∑ i, f (p i) := by rw [Finset.sum_sub_distrib]
      _ = (∑ i, f (q i)) - ∑ i, f (p i) := by
        rw [show (∑ i, f (q' i)) = ∑ i, f (q i) by
          simpa only [q', Function.comp_apply] using Equiv.sum_comp σ (f ∘ q)]
      _ = ∑ i, (f (q i) - f (p i)) := by
        symm
        exact Finset.sum_sub_distrib (s := Finset.univ)
          (fun i : Fin n => f (q i)) (fun i => f (p i))

end MinMax
