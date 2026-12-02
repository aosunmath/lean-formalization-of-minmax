import MinMax.FlatTorus.QuotientRegularSegmentOrbitFamily
import MinMax.FlatTorus.TorusPolyhedralMultiplicityOne

/-! # Reduction of segment families modulo two and affine changes of lift -/

namespace MinMax.FlatTorus.AffineTorusAction

open Set
open scoped Pointwise

variable {G : Type*} [Group G] {basis : LatticeBasis} (A : AffineTorusAction G basis)

/-- The relative one-chain of a short torus segment. -/
noncomputable def relativeShortSegmentChain (P : ShortTorusSegment basis) : A.RelativePolyhedralOneChains :=
  A.projectRelativePolyhedralOne
    (torusPolyhedralOneChainModTwo basis ⟨P.vectorMeasure, P.vectorMeasure_mem_polyhedral⟩)

@[simp] theorem add_self_relativePolyhedralOneChains (x : A.RelativePolyhedralOneChains) : x + x = 0 := by
  obtain ⟨u, rfl⟩ := QuotientAddGroup.mk_surjective x
  change A.projectRelativePolyhedralOne u + A.projectRelativePolyhedralOne u = 0
  rw [← map_add, add_self_torusPolyhedralOneChainsModTwo, map_zero]

/-- The relative chain depends only on the affine orbit of the closed
segment carrier. -/
theorem relativeShortSegmentChain_eq_of_affine_carrier (g : G) (P Q : ShortTorusSegment basis)
    (h : (A.smulHomeomorph g) '' P.carrier = Q.carrier) :
    A.relativeShortSegmentChain Q = A.relativeShortSegmentChain P := by
  let R := A.mappedShortTorusSegment g P
  have hCarrier : Q.carrier = R.carrier := (A.carrier_mappedShortTorusSegment g P).trans h |>.symm
  have hPush : (⟨R.vectorMeasure, R.vectorMeasure_mem_polyhedral⟩ : torusPolyhedralOneChains basis) =
      A.pushPolyhedralOneChain g ⟨P.vectorMeasure, P.vectorMeasure_mem_polyhedral⟩ :=
    Subtype.ext (A.vectorMeasure_mappedShortTorusSegment g P)
  calc
    A.relativeShortSegmentChain Q = A.relativeShortSegmentChain R :=
      congrArg A.projectRelativePolyhedralOne (R.modTwoChain_eq_of_carrier_eq Q hCarrier)
    _ = A.relativeShortSegmentChain P := by
      rw [relativeShortSegmentChain, hPush, ← A.pushPolyhedralOneChainModTwo_mk,
        A.projectRelativePolyhedralOne_push]
      rfl

/-- Every finite weighted segment family can be reduced to one representative
for each affine carrier orbit with odd total coefficient. -/
theorem exists_reduced_relativeShortSegment_family (s : Finset (ShortTorusSegment basis))
    (c : ShortTorusSegment basis → ℤ) :
    ∃ t ⊆ s, ((t : Set (ShortTorusSegment basis)).Pairwise fun P Q =>
      ∀ g : G, (A.smulHomeomorph g) '' P.carrier ≠ Q.carrier) ∧
      (∑ P ∈ t, A.relativeShortSegmentChain P) = ∑ P ∈ s, c P • A.relativeShortSegmentChain P := by
  classical
  let _ := A.torusMulAction
  let key (P : ShortTorusSegment basis) : MulAction.orbitRel.Quotient G (Set (Torus basis)) :=
    Quotient.mk'' P.carrier
  have hAgree (P : ShortTorusSegment basis) (_ : P ∈ s) (Q : ShortTorusSegment basis) (_ : Q ∈ s)
      (he : key P = key Q) : A.relativeShortSegmentChain P = A.relativeShortSegmentChain Q := by
    have hOrbit : MulAction.orbitRel G (Set (Torus basis)) P.carrier Q.carrier := Quotient.exact' he
    obtain ⟨g, hg⟩ := MulAction.mem_orbit_iff.mp (MulAction.orbitRel_apply.mp hOrbit)
    exact A.relativeShortSegmentChain_eq_of_affine_carrier g Q P hg
  obtain ⟨t, hSub, hInj, hSum⟩ := exists_parity_reduced_finset s key A.relativeShortSegmentChain c
    A.add_self_relativePolyhedralOneChains hAgree
  refine ⟨t, hSub, ?_, hSum⟩
  intro P hP Q hQ hne g h
  apply hne (hInj hP hQ ?_)
  symm
  apply Quotient.sound'
  exact MulAction.orbitRel_apply.mpr (MulAction.mem_orbit_iff.mpr ⟨g, h⟩)

end MinMax.FlatTorus.AffineTorusAction
