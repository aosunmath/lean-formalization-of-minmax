import Mathlib.Order.Preorder.Finite
import Mathlib.Topology.Separation.Regular

/-!
# Open covers adapted to finite strata

Closed upper loci let us cover the strata in decreasing order. Each new
neighborhood can avoid the closures already assigned to incomparable strata.
-/

namespace MinMax

open Set

/-- Refine local neighborhoods of closed pieces of strata to a finite open cover
whose members with incomparable labels have disjoint closures. -/
theorem exists_stratified_openCover {X I : Type*} [TopologicalSpace X] [NormalSpace X]
    [Fintype I] [PartialOrder I] (label : X → I)
    (hclosed : ∀ i, IsClosed {x | i ≤ label x})
    (localProperty : I → Set X → Prop)
    (hempty : ∀ i, localProperty i ∅)
    (hmono : ∀ i {U V}, U ⊆ V → localProperty i V → localProperty i U)
    (hlocal : ∀ i (K : Set X), IsClosed K → (∀ x ∈ K, label x = i) →
      ∃ V, IsOpen V ∧ K ⊆ V ∧ localProperty i V) :
    ∃ W : I → Set X, (∀ i, IsOpen (W i) ∧ localProperty i (W i)) ∧
      (∀ i, closure (W i) ⊆ {x | label x ≤ i}) ∧
      (∀ i j, ¬ i ≤ j → ¬ j ≤ i → Disjoint (closure (W i)) (closure (W j))) ∧
      (⋃ i, W i) = univ := by
  classical
  have hopen_lower (i : I) : IsOpen {x | label x ≤ i} := by
    have heq : {x | label x ≤ i}ᶜ =
        ⋃ j ∈ Finset.univ.filter (fun j => ¬ j ≤ i), {x | j ≤ label x} := by
      ext x
      simp only [mem_compl_iff, mem_ofPred_eq, mem_iUnion, Finset.mem_filter, Finset.mem_univ,
        true_and]
      exact ⟨fun h => ⟨label x, h, le_rfl⟩, fun ⟨j, hj, hx⟩ h => hj (hx.trans h)⟩
    rw [← isClosed_compl_iff]
    rw [heq]
    exact isClosed_biUnion_finset fun j _ => hclosed j
  suffices aux : ∀ s : Finset I, IsUpperSet (s : Set I) →
      ∃ W : I → Set X, (∀ i, IsOpen (W i) ∧ localProperty i (W i)) ∧
        (∀ i, i ∉ s → W i = ∅) ∧
        (∀ i, closure (W i) ⊆ {x | label x ≤ i}) ∧
        (∀ i j, ¬ i ≤ j → ¬ j ≤ i → Disjoint (closure (W i)) (closure (W j))) ∧
        (∀ x, label x ∈ s → ∃ i ∈ s, x ∈ W i) by
    obtain ⟨W, hW, _, hsub, hdisj, hcover⟩ := aux Finset.univ (by simp [isUpperSet_univ])
    refine ⟨W, hW, hsub, hdisj, eq_univ_of_forall ?_⟩
    intro x
    obtain ⟨i, _, hi⟩ := hcover x (Finset.mem_univ _)
    exact mem_iUnion.mpr ⟨i, hi⟩
  intro s
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    intro hupper
    obtain rfl | hne := s.eq_empty_or_nonempty
    · exact ⟨fun _ => ∅, fun i => ⟨isOpen_empty, hempty i⟩, fun _ _ => rfl,
        by simp, by simp, by simp⟩
    obtain ⟨a, ha, hmin⟩ := s.exists_minimal hne
    let rest := s.erase a
    have hrest_upper : IsUpperSet (rest : Set I) := by
      intro i j hij hi
      obtain ⟨hia, his⟩ := Finset.mem_erase.mp hi
      have hjs : j ∈ s := hupper hij his
      exact Finset.mem_erase.mpr ⟨fun h => hia (le_antisymm (h ▸ hij) (hmin his (h ▸ hij))), hjs⟩
    obtain ⟨W, hW, hWempty, hWsub, hWdisj, hWcover⟩ :=
      ih rest (Finset.erase_ssubset ha) hrest_upper
    let covered := ⋃ i ∈ rest, W i
    have hcovered : IsOpen covered := isOpen_biUnion fun i _ => (hW i).1
    let K := {x | a ≤ label x} \ covered
    have hK : IsClosed K := (hclosed a).sdiff hcovered
    have hKlabel (x : X) (hx : x ∈ K) : label x = a := by
      by_contra hne
      have hx_mem : label x ∈ rest := Finset.mem_erase.mpr ⟨hne, hupper hx.1 ha⟩
      obtain ⟨i, hi, hxW⟩ := hWcover x hx_mem
      exact hx.2 (mem_iUnion.mpr ⟨i, mem_iUnion.mpr ⟨hi, hxW⟩⟩)
    obtain ⟨V, hVopen, hKV, hVok⟩ := hlocal a K hK hKlabel
    let incomparable := rest.filter (fun i => ¬ a ≤ i ∧ ¬ i ≤ a)
    let avoid := ⋃ i ∈ incomparable, closure (W i)
    have havoid : IsClosed avoid := isClosed_biUnion_finset fun _ _ => isClosed_closure
    let allowed := {x | label x ≤ a} ∩ avoidᶜ ∩ V
    have hallowed : IsOpen allowed := ((hopen_lower a).inter havoid.isOpen_compl).inter hVopen
    have hKallowed : K ⊆ allowed := by
      intro x hx
      refine ⟨⟨(hKlabel x hx).le, ?_⟩, hKV hx⟩
      intro hxavoid
      obtain ⟨i, hi⟩ := mem_iUnion.mp hxavoid
      obtain ⟨hi, hxW⟩ := mem_iUnion.mp hi
      exact (Finset.mem_filter.mp hi).2.1 ((hKlabel x hx).symm.le.trans (hWsub i hxW))
    obtain ⟨U, hUopen, hKU, hUsub⟩ := normal_exists_closure_subset hK hallowed hKallowed
    have hUlocal : localProperty a U :=
      hmono a (fun _ hx => (hUsub (subset_closure hx)).2) hVok
    have hUdisj (i : I) (hai : ¬ a ≤ i) (hia : ¬ i ≤ a) :
        Disjoint (closure U) (closure (W i)) := by
      by_cases hi : i ∈ rest
      · refine disjoint_left.mpr fun x hxU hxW => (hUsub hxU).1.2 ?_
        exact mem_iUnion.mpr ⟨i, mem_iUnion.mpr ⟨Finset.mem_filter.mpr ⟨hi, hai, hia⟩, hxW⟩⟩
      · rw [hWempty i hi, closure_empty]
        exact disjoint_bot_right
    refine ⟨Function.update W a U, ?_, ?_, ?_, ?_, ?_⟩
    · intro i
      by_cases hi : i = a
      · subst i
        simpa using And.intro hUopen hUlocal
      · simpa only [Function.update_of_ne hi] using hW i
    · intro i hi
      have hia : i ≠ a := fun e => hi (e ▸ ha)
      rw [Function.update_of_ne hia]
      exact hWempty i (fun hm => hi (Finset.mem_erase.mp hm).2)
    · intro i
      by_cases hi : i = a
      · subst i
        rw [Function.update_self]
        exact fun _ hx => (hUsub hx).1.1
      · simpa only [Function.update_of_ne hi] using hWsub i
    · intro i j hij hji
      by_cases hi : i = a
      · subst i
        rw [Function.update_self, Function.update_of_ne (fun e => hji e.le)]
        exact hUdisj j hij hji
      · rw [Function.update_of_ne hi]
        by_cases hj : j = a
        · subst j
          rw [Function.update_self]
          exact (hUdisj i hji hij).symm
        · rw [Function.update_of_ne hj]
          exact hWdisj i j hij hji
    · intro x hx
      by_cases hxc : x ∈ covered
      · obtain ⟨i, hi⟩ := mem_iUnion.mp hxc
        obtain ⟨hi, hxW⟩ := mem_iUnion.mp hi
        obtain ⟨hia, his⟩ := Finset.mem_erase.mp hi
        exact ⟨i, his, by simpa only [Function.update_of_ne hia] using hxW⟩
      · have heq : label x = a := by
          by_contra hne
          obtain ⟨i, hi, hxW⟩ := hWcover x (Finset.mem_erase.mpr ⟨hne, hx⟩)
          exact hxc (mem_iUnion.mpr ⟨i, mem_iUnion.mpr ⟨hi, hxW⟩⟩)
        exact ⟨a, ha, by rw [Function.update_self]; exact hKU ⟨heq.symm.le, hxc⟩⟩

end MinMax
