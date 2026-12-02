import MinMax.FlatTorus.QuotientSingularSegmentCuts
import MinMax.FlatTorus.TorusCollinearAtomRigidity

/-! # Shared segment refinements at singular quotient orbits -/

namespace MinMax.FlatTorus.AffineTorusAction

open Set

variable {G : Type*} [Group G] {basis : LatticeBasis} (A : AffineTorusAction G basis)

private def nonregularSegmentParameters (P : ShortTorusSegment basis) : Set unitInterval := by
  letI := A.torusMulAction
  exact {r | torusOrbitProjection G basis (torusSegmentPath basis P.start P.finish r) ∉ A.regularOrbitLocus}

/-- Collect projected nonregular points on a segment when their parameters
form a finite set. Mirror segments are treated as a whole. -/
noncomputable def nonregularSegmentCutSet (P : ShortTorusSegment basis) : Finset (Torus basis) := by
  classical
  exact if h : (A.nonregularSegmentParameters P).Finite then
    h.toFinset.image (torusSegmentPath basis P.start P.finish) else ∅

/-- Include the source endpoints, the crossings, and the isolated nonregular
points of all the sources in a single shared cut set. -/
noncomputable def quotientSingularGlobalCutSet (s : Finset (ShortTorusSegment basis)) : Finset (Torus basis) := by
  classical
  exact shortTorusSegmentGlobalCutSet s ∪ s.biUnion A.nonregularSegmentCutSet

/-- Every finite strongly short family admits one exact global-cut refinement
in which each source is a mirror segment or all its atomic interiors project
to regular quotient orbits. -/
theorem exists_exactGlobalCutRefinement_regular_or_mirror [Finite G]
    (hEffective : ∀ g : G, A.linear g = 1 → A.translation g = 0 → g = 1)
    (s : Finset (ShortTorusSegment basis)) (hShort : ∀ P ∈ s, P.StronglyShort)
    (cuts : Finset (Torus basis)) (hCuts : A.quotientSingularGlobalCutSet s ⊆ cuts) :
    letI := A.torusMulAction
    ∃ R : ExactGlobalCutRefinement s cuts,
      ∀ P (hP : P ∈ s),
        (∃ g : G, LinearMap.det (A.linear g).toLinearMap < 0 ∧
          ∀ t : unitInterval,
            A.smulHomeomorph g (torusSegmentPath basis P.start P.finish t) =
              torusSegmentPath basis P.start P.finish t) ∨
          ∀ i : Fin (R.subdivision P hP).pieceCount, ∀ q ∈ (R.subdivision P hP).pieceInterior i,
            torusOrbitProjection G basis q ∈ A.regularOrbitLocus := by
  classical
  let _ := A.torusMulAction
  have hStart (P : ShortTorusSegment basis) (hP : P ∈ s) : (P.start : Torus basis) ∈ cuts :=
    hCuts (Finset.mem_union_left _ (start_mem_shortTorusSegmentGlobalCutSet s P hP))
  have hFinish (P : ShortTorusSegment basis) (hP : P ∈ s) : (P.finish : Torus basis) ∈ cuts :=
    hCuts (Finset.mem_union_left _ (finish_mem_shortTorusSegmentGlobalCutSet s P hP))
  obtain ⟨R⟩ := ExactGlobalCutRefinement.exists_refinement s cuts hStart hFinish
  refine ⟨R, ?_⟩
  intro P hP
  rcases A.mirror_or_finite_nonregular_segmentParameters hEffective P (hShort P hP) with hMir | hFin
  · exact Or.inl hMir
  · refine Or.inr fun i q hq => ?_
    by_contra hRegular
    have hInterior := hq
    obtain ⟨r, _, hRq⟩ := hq
    have hCut : q ∈ cuts := by
      apply hCuts
      apply Finset.mem_union_right
      apply Finset.mem_biUnion.mpr
      refine ⟨P, hP, ?_⟩
      change (A.nonregularSegmentParameters P).Finite at hFin
      rw [nonregularSegmentCutSet, dite_eq_left hFin]
      refine Finset.mem_image.mpr ⟨r, hFin.mem_toFinset.mpr ?_, hRq⟩
      change torusOrbitProjection G basis (torusSegmentPath basis P.start P.finish r) ∉ A.regularOrbitLocus
      rwa [hRq]
    exact R.toGlobalCutRefinement.cut_not_mem_pieceInterior P hP i hCut hInterior

end MinMax.FlatTorus.AffineTorusAction
