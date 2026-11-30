import Mathlib.Topology.ContinuousMap.Basic
import Mathlib.Topology.LocallyFinite

/-!
# Pasting a closed parameter cell

Maps on two closed subsets paste over their union when they agree on the
overlap. The pasted map has exactly their combined image.
-/

namespace MinMax

open Set

/-- Continuous maps on two closed subsets paste without changing their
values on either subset. -/
theorem exists_continuous_glue_closed_sets {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {A B : Set X} (hA : IsClosed A) (hB : IsClosed B) (f : C(A, Y)) (g : C(B, Y))
    (hAgree : ∀ x (ha : x ∈ A) (hb : x ∈ B), f ⟨x, ha⟩ = g ⟨x, hb⟩) :
    ∃ F : C((A ∪ B : Set X), Y),
      (∀ x : A, F ⟨x.val, Or.inl x.property⟩ = f x) ∧
      (∀ x : B, F ⟨x.val, Or.inr x.property⟩ = g x) ∧
      range F = range f ∪ range g := by
  classical
  let i : (A ∪ B : Set X) → X := Subtype.val
  let A' := i ⁻¹' A
  let B' := i ⁻¹' B
  let F (x : (A ∪ B : Set X)) : Y := if ha : x.val ∈ A then f ⟨x.val, ha⟩ else
    g ⟨x.val, x.property.resolve_left ha⟩
  have hFA (x : (A ∪ B : Set X)) (ha : x.val ∈ A) : F x = f ⟨x.val, ha⟩ := by
    simp only [F, dite_eq_left ha]
  have hFB (x : (A ∪ B : Set X)) (hb : x.val ∈ B) : F x = g ⟨x.val, hb⟩ := by
    by_cases ha : x.val ∈ A
    · exact (hFA x ha).trans (hAgree x.val ha hb)
    · simp only [F, dite_eq_right ha]
  have hCover : A' ∪ B' = univ := univ_subset_iff.mp (fun x _ => x.property)
  have hCont : Continuous F := by
    rw [← continuousOn_univ, ← hCover, continuousOn_union_iff_of_isClosed
      (hA.preimage continuous_subtype_val) (hB.preimage continuous_subtype_val)]
    constructor
    · apply continuousOn_iff_continuous_domRestrict.mpr
      have he : A'.domRestrict F = fun x : A' => f ⟨x.val.val, x.property⟩ := funext fun x => hFA x.val x.property
      rw [he]
      exact f.continuous.comp ((continuous_subtype_val.comp continuous_subtype_val).subtype_mk _)
    · apply continuousOn_iff_continuous_domRestrict.mpr
      have he : B'.domRestrict F = fun x : B' => g ⟨x.val.val, x.property⟩ := funext fun x => hFB x.val x.property
      rw [he]
      exact g.continuous.comp ((continuous_subtype_val.comp continuous_subtype_val).subtype_mk _)
  refine ⟨⟨F, hCont⟩, fun x => hFA _ x.property, fun x => hFB _ x.property, ?_⟩
  apply subset_antisymm
  · rintro y ⟨x, rfl⟩
    rcases x.property with ha | hb
    · exact Or.inl ⟨⟨x.val, ha⟩, (hFA x ha).symm⟩
    · exact Or.inr ⟨⟨x.val, hb⟩, (hFB x hb).symm⟩
  · rintro y (⟨x, rfl⟩ | ⟨x, rfl⟩)
    · exact ⟨⟨x.val, Or.inl x.property⟩, hFA _ x.property⟩
    · exact ⟨⟨x.val, Or.inr x.property⟩, hFB _ x.property⟩

/-- A finite closed cover admits a single continuous map from compatible
continuous maps on its members. -/
theorem exists_continuous_glue_finite_closed_cover {I X Y : Type*} [Finite I]
    [TopologicalSpace X] [TopologicalSpace Y] (S : I → Set X) (hS : ∀ i, IsClosed (S i))
    (f : ∀ i, C(S i, Y))
    (hAgree : ∀ i j x (hi : x ∈ S i) (hj : x ∈ S j), f i ⟨x, hi⟩ = f j ⟨x, hj⟩) :
    ∃ F : C((⋃ i, S i : Set X), Y),
      (∀ i (x : S i), F ⟨x.val, mem_iUnion.mpr ⟨i, x.property⟩⟩ = f i x) ∧
      range F = ⋃ i, range (f i) := by
  classical
  let X' := (⋃ i, S i : Set X)
  let T (i : I) := (Subtype.val : X' → X) ⁻¹' S i
  have hPick (x : X') : ∃ i, x ∈ T i := by
    obtain ⟨j, hj⟩ := mem_iUnion.mp (show x.val ∈ ⋃ i, S i from x.property)
    exact ⟨j, hj⟩
  choose i hi using hPick
  let F (x : X') : Y := f (i x) ⟨x.val, hi x⟩
  have hF (j : I) (x : X') (hj : x ∈ T j) : F x = f j ⟨x.val, hj⟩ :=
    hAgree (i x) j x.val (hi x) hj
  have hCover : ⋃ j, T j = univ := univ_subset_iff.mp fun x _ => mem_iUnion.mpr ⟨i x, hi x⟩
  have hCont : Continuous F := (locallyFinite_of_finite T).continuous hCover
    (fun j => (hS j).preimage continuous_subtype_val) fun j => by
      apply continuousOn_iff_continuous_domRestrict.mpr
      have he : (T j).domRestrict F = fun x : T j => f j ⟨x.val.val, x.property⟩ :=
        funext fun x => hF j x.val x.property
      rw [he]
      exact (f j).continuous.comp ((continuous_subtype_val.comp continuous_subtype_val).subtype_mk _)
  refine ⟨⟨F, hCont⟩, fun j x => hF j _ x.property, ?_⟩
  apply subset_antisymm
  · rintro y ⟨x, rfl⟩
    exact mem_iUnion.mpr ⟨i x, ⟨⟨x.val, hi x⟩, rfl⟩⟩
  · intro y hy
    obtain ⟨j, x, rfl⟩ := mem_iUnion.mp hy
    exact ⟨⟨x.val, mem_iUnion.mpr ⟨j, x.property⟩⟩, hF j _ x.property⟩

end MinMax
