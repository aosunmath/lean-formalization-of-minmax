import MinMax.FlatTorus.QuotientEquivariantSegmentAtoms
import MinMax.FlatTorus.QuotientRelativeRegularGeneration

/-! # Finite families of affine translates of regular short segments -/

namespace MinMax.FlatTorus.AffineTorusAction

open Set

variable {G : Type*} [Group G] [Fintype G] {basis : LatticeBasis} (A : AffineTorusAction G basis)

/-- Adjoin one chosen lift of every affine translate of every segment. -/
noncomputable def affineClosedShortSegmentFamily (s : Finset (ShortTorusSegment basis)) :
    Finset (ShortTorusSegment basis) := by
  classical
  exact s ∪ Finset.univ.biUnion fun g : G => s.image (A.mappedShortTorusSegment g)

theorem subset_affineClosedShortSegmentFamily (s : Finset (ShortTorusSegment basis)) :
    s ⊆ A.affineClosedShortSegmentFamily s := by
  classical
  exact Finset.subset_union_left

/-- The finite family contains a segment with the transported
parametrization of each member. -/
theorem exists_affineClosedShortSegmentFamily_mapped_path (s : Finset (ShortTorusSegment basis))
    (P : ShortTorusSegment basis) (hP : P ∈ A.affineClosedShortSegmentFamily s) (g : G) :
    ∃ Q ∈ A.affineClosedShortSegmentFamily s, ∀ t : unitInterval,
      torusSegmentPath basis Q.start Q.finish t =
        A.smulHomeomorph g (torusSegmentPath basis P.start P.finish t) := by
  classical
  let _ := A.torusMulAction
  have hMem (k : G) {Q : ShortTorusSegment basis} (hQ : Q ∈ s) :
      A.mappedShortTorusSegment k Q ∈ A.affineClosedShortSegmentFamily s :=
    Finset.mem_union_right _ (Finset.mem_biUnion.mpr
      ⟨k, Finset.mem_univ _, Finset.mem_image_of_mem _ hQ⟩)
  rcases Finset.mem_union.mp hP with h | h
  · exact ⟨A.mappedShortTorusSegment g P, hMem g h, A.torusSegmentPath_mappedShortTorusSegment g P⟩
  · obtain ⟨k, _, hk⟩ := Finset.mem_biUnion.mp h
    obtain ⟨Q, hQ, rfl⟩ := Finset.mem_image.mp hk
    refine ⟨A.mappedShortTorusSegment (g * k) Q, hMem (g * k) hQ, fun t => ?_⟩
    rw [A.torusSegmentPath_mappedShortTorusSegment, A.torusSegmentPath_mappedShortTorusSegment]
    exact mul_smul g k (torusSegmentPath basis Q.start Q.finish t)

omit [Fintype G] in
theorem stronglyShort_mappedShortTorusSegment (g : G) {P : ShortTorusSegment basis} (h : P.StronglyShort) :
    (A.mappedShortTorusSegment g P).StronglyShort := by
  let t := (QuotientAddGroup.mk_surjective (A.translation g)).choose
  change ENNReal.ofReal (2 * ‖A.linear g P.finish + t - (A.linear g P.start + t)‖) < latticeSystole basis
  rw [show A.linear g P.finish + t - (A.linear g P.start + t) = A.linear g (P.finish - P.start) by
    rw [map_sub]
    abel, (A.linear g).norm_map]
  exact h

omit [Fintype G] in
theorem regularSegmentInterior_mappedShortTorusSegment (g : G) {P : ShortTorusSegment basis}
    (h : A.regularSegmentInterior P) : A.regularSegmentInterior (A.mappedShortTorusSegment g P) := by
  let _ := A.torusMulAction
  intro r hr
  rw [A.torusSegmentPath_mappedShortTorusSegment, A.torusOrbitProjection_affine]
  exact h r hr

end MinMax.FlatTorus.AffineTorusAction
