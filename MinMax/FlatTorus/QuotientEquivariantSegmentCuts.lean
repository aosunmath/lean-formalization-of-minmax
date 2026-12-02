import MinMax.FlatTorus.QuotientSingularGlobalRefinement

/-! # Equivariant cut sets for affine quotient segments -/

namespace MinMax.FlatTorus.AffineTorusAction

open Function Set

variable {G : Type*} [Group G] [Fintype G] {basis : LatticeBasis} (A : AffineTorusAction G basis)

/-- Enlarge a finite torus cut set by all of its affine images. -/
noncomputable def orbitClosedCutSet (cuts : Finset (Torus basis)) : Finset (Torus basis) := by
  classical
  exact Finset.univ.biUnion fun g : G => A.mappedCutSet g cuts

theorem mem_orbitClosedCutSet_iff (cuts : Finset (Torus basis)) (q : Torus basis) :
    q ∈ A.orbitClosedCutSet cuts ↔ ∃ g : G, ∃ p ∈ cuts, A.smulHomeomorph g p = q := by
  classical
  simp only [orbitClosedCutSet, Finset.mem_biUnion, Finset.mem_univ, true_and, mappedCutSet, Finset.mem_image]

theorem subset_orbitClosedCutSet (cuts : Finset (Torus basis)) : cuts ⊆ A.orbitClosedCutSet cuts := by
  let _ := A.torusMulAction
  intro q hq
  refine (A.mem_orbitClosedCutSet_iff cuts q).mpr ⟨1, q, hq, ?_⟩
  exact one_smul G q

@[simp] theorem smulHomeomorph_mem_orbitClosedCutSet (g : G) (cuts : Finset (Torus basis)) (q : Torus basis) :
    A.smulHomeomorph g q ∈ A.orbitClosedCutSet cuts ↔ q ∈ A.orbitClosedCutSet cuts := by
  let _ := A.torusMulAction
  simp only [A.mem_orbitClosedCutSet_iff]
  constructor
  · rintro ⟨k, p, hp, hq⟩
    refine ⟨g⁻¹ * k, p, hp, ?_⟩
    change (g⁻¹ * k) • p = q
    change k • p = g • q at hq
    rw [mul_smul, hq, inv_smul_smul]
  · rintro ⟨k, p, hp, hq⟩
    refine ⟨g * k, p, hp, ?_⟩
    change (g * k) • p = g • q
    change k • p = q at hq
    rw [mul_smul, hq]

/-- On an orbit-closed cut set the pullback cut parameters are unchanged by
affine transport of a source segment. -/
theorem shortTorusSegmentCutParameterFinset_mapped_orbitClosedCutSet (g : G)
    (P : ShortTorusSegment basis) (cuts : Finset (Torus basis)) :
    shortTorusSegmentCutParameterFinset (A.mappedShortTorusSegment g P) (A.orbitClosedCutSet cuts) =
      shortTorusSegmentCutParameterFinset P (A.orbitClosedCutSet cuts) := by
  ext t
  simp only [mem_shortTorusSegmentCutParameterFinset, A.torusSegmentPath_mappedShortTorusSegment,
    A.smulHomeomorph_mem_orbitClosedCutSet]

/-- An invariant set of cuts can be used at the same time for crossings and
for mirror and cone separation. -/
theorem exists_orbitClosedExactGlobalCutRefinement_regular_or_mirror
    (hEffective : ∀ g : G, A.linear g = 1 → A.translation g = 0 → g = 1)
    (s : Finset (ShortTorusSegment basis)) (hShort : ∀ P ∈ s, P.StronglyShort) :
    letI := A.torusMulAction
    ∃ R : ExactGlobalCutRefinement s (A.orbitClosedCutSet (A.quotientSingularGlobalCutSet s)),
      ∀ P (hP : P ∈ s),
        (∃ g : G, LinearMap.det (A.linear g).toLinearMap < 0 ∧
          ∀ t : unitInterval,
            A.smulHomeomorph g (torusSegmentPath basis P.start P.finish t) =
              torusSegmentPath basis P.start P.finish t) ∨
          ∀ i : Fin (R.subdivision P hP).pieceCount, ∀ q ∈ (R.subdivision P hP).pieceInterior i,
            torusOrbitProjection G basis q ∈ A.regularOrbitLocus :=
  A.exists_exactGlobalCutRefinement_regular_or_mirror hEffective s hShort _ (A.subset_orbitClosedCutSet _)

end MinMax.FlatTorus.AffineTorusAction
