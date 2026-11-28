import Mathlib.Data.Finset.Powerset
import Mathlib.Topology.Separation.Hausdorff

/-!
# Strata of realized homology classes

A compact space of representatives gives closed loci of slices realizing a
prescribed homology label. A common finite set of labels then gives closed
cardinality superlevel sets and relatively closed exact-class strata.
-/

namespace MinMax.FlatTorus.HomologyStrata

variable {Slice Label : Type*} (classes : Slice → Finset Label)

section Representatives

variable {Representative : Type*} [TopologicalSpace Representative] [CompactSpace Representative]
  [TopologicalSpace Label]
  {project : Representative → Slice} {label : Representative → Label}
  (hlabel : Continuous label)
  (hrealizes : ∀ x a, a ∈ classes x ↔ ∃ r, project r = x ∧ label r = a)

include hlabel hrealizes in
/-- The slices realizing a specified class form the image of a compact fiber. -/
theorem isClosed_realizes_of_compact_representatives [TopologicalSpace Slice] [T2Space Slice]
    [T1Space Label]
    (hproject : Continuous project) (a : Label) : IsClosed {x | a ∈ classes x} := by
  have himage : project '' (label ⁻¹' {a}) = {x | a ∈ classes x} := by
    ext x
    rw [Set.mem_ofPred_eq, hrealizes]
    exact ⟨fun ⟨r, ha, hx⟩ => ⟨r, hx, ha⟩, fun ⟨r, hx, ha⟩ => ⟨r, ha, hx⟩⟩
  rw [← himage]
  exact ((isClosed_singleton.preimage hlabel).isCompact.image hproject).isClosed

include hlabel hrealizes in
/-- Compactness and discreteness give a common finite set of realized labels. -/
theorem exists_finite_label_bound_of_compact_representatives [DiscreteTopology Label] :
    ∃ all : Finset Label, ∀ x, classes x ⊆ all := by
  let hfinite := (isCompact_range hlabel).finite_of_discrete
  refine ⟨hfinite.toFinset, fun x a ha => hfinite.mem_toFinset.mpr ?_⟩
  obtain ⟨r, _, hr⟩ := (hrealizes x a).mp ha
  exact ⟨r, hr⟩

end Representatives

variable [TopologicalSpace Slice] (hclosed : ∀ a : Label, IsClosed {x | a ∈ classes x})

include hclosed in
/-- The locus of slices realizing every prescribed class is closed. -/
theorem isClosed_realizes_all (S : Finset Label) : IsClosed {x | S ⊆ classes x} := by
  have heq : {x | S ⊆ classes x} = ⋂ a ∈ S, {x | a ∈ classes x} := by
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_iInter]
    rfl
  rw [heq]
  exact isClosed_biInter fun a _ => hclosed a

include hclosed in
/-- Every monotone condition on the realized classes has a closed locus when
the classes belong to a common finite set. -/
theorem isClosed_of_monotone (all : Finset Label) (hbound : ∀ x, classes x ⊆ all)
    (test : Finset Label → Prop) (hmono : Monotone test) : IsClosed {x | test (classes x)} := by
  classical
  have heq : {x | test (classes x)} =
      ⋃ S ∈ all.powerset.filter test, {x | S ⊆ classes x} := by
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Finset.mem_filter, Finset.mem_powerset]
    exact ⟨fun hx => ⟨classes x, ⟨hbound x, hx⟩, Finset.Subset.rfl⟩,
      fun ⟨_, ⟨_, hS⟩, hsub⟩ => hmono hsub hS⟩
  rw [heq]
  exact isClosed_biUnion_finset fun S _ => isClosed_realizes_all classes hclosed S

include hclosed in
/-- Realizing at least a given number of distinct classes is a closed condition. -/
theorem isClosed_card_ge (all : Finset Label) (hbound : ∀ x, classes x ⊆ all) (n : ℕ) :
    IsClosed {x | n ≤ (classes x).card} := by
  classical
  have heq : {x | n ≤ (classes x).card} =
      ⋃ S ∈ all.powersetCard n, {x | S ⊆ classes x} := by
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Finset.mem_powersetCard]
    constructor
    · intro hx
      obtain ⟨S, hS, hcard⟩ := Finset.exists_subset_card_eq hx
      exact ⟨S, ⟨hS.trans (hbound x), hcard⟩, hS⟩
    · rintro ⟨S, ⟨_, hcard⟩, hS⟩
      exact hcard ▸ Finset.card_le_card hS
  rw [heq]
  exact isClosed_biUnion_finset fun S _ => isClosed_realizes_all classes hclosed S

include hclosed in
/-- When the realized counts are even, the union above a given layer is closed. -/
theorem isClosed_evenLayers_ge (all : Finset Label) (hbound : ∀ x, classes x ⊆ all)
    (heven : ∀ x, ∃ j : ℕ, (classes x).card = 2 * j) (k : ℕ) :
    IsClosed {x | ∃ j ≥ k, (classes x).card = 2 * j} := by
  have heq : {x | ∃ j ≥ k, (classes x).card = 2 * j} = {x | 2 * k ≤ (classes x).card} := by
    ext x
    simp only [Set.mem_ofPred_eq]
    obtain ⟨j, hj⟩ := heven x
    constructor
    · rintro ⟨m, hm, hc⟩
      omega
    · intro hx
      exact ⟨j, by omega, by omega⟩
  rw [heq]
  exact isClosed_card_ge classes hclosed all hbound (2 * k)

include hclosed in
/-- Among slices with the same number of classes, a fixed exact class set is closed. -/
theorem isClosed_exact_on_cardLayer (S : Finset Label) (n : ℕ) (hS : S.card = n) :
    IsClosed {x : {x : Slice // (classes x).card = n} | classes x.val = S} := by
  have heq : {x : {x : Slice // (classes x).card = n} | classes x.val = S} =
      Subtype.val ⁻¹' {x | S ⊆ classes x} := by
    ext x
    change classes x.val = S ↔ S ⊆ classes x.val
    exact ⟨fun h => h ▸ Finset.Subset.rfl,
      fun h => (Finset.eq_of_subset_of_card_le h (x.property.trans hS.symm).le).symm⟩
  rw [heq]
  exact (isClosed_realizes_all classes hclosed S).preimage continuous_subtype_val

end MinMax.FlatTorus.HomologyStrata
