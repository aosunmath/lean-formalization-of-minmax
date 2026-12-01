import MinMax.VolumeSpectrum.ScaledGridFaces
import MinMax.VolumeSpectrum.UnitGridComplexExtension

/-! # A common refinement of a finite cubical layer -/

namespace MinMax

open Set CubicalRefinement

namespace UnitGridFace

variable {ι : Type*} [DecidableEq ι]

/-- The ambient aligned lattice cell associated to a unit grid face. -/
def alignedCell (L : ℤ) (f : UnitGridFace ι) : AlignedCell ι (2 * L) where
  active := f.active
  lower := fun i => 2 * L * f.lower i
  lower_aligned := fun i => ⟨f.lower i, rfl⟩

theorem alignedCell_contains_iff (L : ℤ) (f : UnitGridFace ι) (x : ι → ℤ) :
    (f.alignedCell L).Contains x ↔ x ∈ f.scaledVertices L := by
  change (∀ i, _) ↔ (∀ i, _)
  refine forall_congr' fun i => ?_
  by_cases hi : i ∈ f.active
  · simp [alignedCell, hi]
  · simp [alignedCell, hi, le_antisymm_iff, and_comm]

theorem alignedCell_boundary_iff (L : ℤ) (f : UnitGridFace ι) (x : ι → ℤ) :
    (f.alignedCell L).IsBoundary x ↔ x ∈ f.scaledBoundary L :=
  and_congr (f.alignedCell_contains_iff L x) Iff.rfl

theorem alignedCell_injective {L : ℤ} (hL : 0 < L) :
    Function.Injective (alignedCell (ι := ι) L) := by
  intro f g h
  have hActive := congrArg AlignedCell.active h
  refine UnitGridFace.ext (funext fun i => ?_) hActive
  have he : 2 * L * f.lower i = 2 * L * g.lower i :=
    congrFun (congrArg AlignedCell.lower h) i
  exact (mul_left_cancel₀ (show (2 : ℤ) * L ≠ 0 by omega) he)

end UnitGridFace

namespace UnitGridComplex

variable {ι : Type*} [DecidableEq ι] (K : UnitGridComplex ι)

/-- Glue the refinements on all faces of the next dimension. On each
previous face the result is exactly the old labeling pulled back by the
global parent map. -/
theorem exists_gluing_of_scaled_face_refinements {Y : Type*} (n : ℕ) {L M : ℤ}
    (hL : 0 < L) (hM : 0 < M)
    (b : (ι → ℤ) → Y)
    (p : {f : UnitGridFace ι // f ∈ K.faces ∧ f.active.card = n + 1} → (ι → ℤ) → Y)
    (hBoundary : ∀ i x, x ∈ i.val.scaledBoundary (M * L) →
      p i x = b (parentVertex M x)) :
    ∃ F : (ι → ℤ) → Y,
      (∀ i x, x ∈ i.val.scaledVertices (M * L) → F x = p i x) ∧
      ∀ f ∈ K.faces, f.active.card ≤ n → ∀ x ∈ f.scaledVertices (M * L),
        F x = b (parentVertex M x) := by
  classical
  let I := {f : UnitGridFace ι // f ∈ K.faces ∧ f.active.card = n + 1}
  let _ : Fintype I := (K.finite_faces.subset fun _ (hf : _ ∧ _) => hf.1).fintype
  let C (i : I) := i.val.alignedCell (M * L)
  let old (x : ι → ℤ) := b (parentVertex M x)
  have hML : 0 < M * L := mul_pos hM hL
  have hStep : 0 < 2 * (M * L) := by omega
  have hDim (i j : I) : (C i).active.card = (C j).active.card :=
    i.property.2.trans j.property.2.symm
  have hInj : Function.Injective C := fun _ _ he =>
    Subtype.ext (UnitGridFace.alignedCell_injective hML he)
  let F := finiteGlue C p old
  have hAgree := local_eq_of_aligned_boundary_values hStep C hDim hInj p b
    (fun i x hx => hBoundary i x ((i.val.alignedCell_boundary_iff (M * L) x).mp hx))
  have hLocal (i : I) (x : ι → ℤ) (hx : x ∈ i.val.scaledVertices (M * L)) : F x = p i x :=
    finiteGlue_eq_local C p old hAgree ((i.val.alignedCell_contains_iff (M * L) x).mpr hx)
  refine ⟨F, hLocal, ?_⟩
  intro f _ hfDim x hx
  by_cases h : ∃ i : I, x ∈ i.val.scaledVertices (M * L)
  · obtain ⟨i, hi⟩ := h
    have hle : f.active.card ≤ i.val.active.card := by rw [i.property.2]; omega
    have hne : i.val ≠ f := fun he => by rw [← he, i.property.2] at hfDim; omega
    exact (hLocal i x hi).trans (hBoundary i x
      (i.val.inter_scaledVertices_subset_scaledBoundary_of_card_le hML hne hle ⟨hi, hx⟩))
  · exact finiteGlue_eq_outside C p old (fun i hi =>
      h ⟨i, (i.val.alignedCell_contains_iff (M * L) x).mp hi⟩)

end UnitGridComplex

end MinMax
