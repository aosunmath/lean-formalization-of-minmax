import MinMax.FlatTorus.QuotientRelativeEndpointSegments
import MinMax.VolumeSpectrum.MirrorCollapsedMatchingDual

/-!
# Relative endpoint cost through the collapsed mirror locus

A relative endpoint pair may be joined directly, or each endpoint may be
joined to the mirror locus.  The endpoint norm is bounded by the smaller of
these two costs.
-/

namespace MinMax.FlatTorus.AffineTorusAction

open Metric Set

variable {G : Type*} [Group G] [Finite G] {basis : LatticeBasis}
  (A : AffineTorusAction G basis)

attribute [local instance] torusAmbientPolyhedralFlatGroup

/-- Routing a pair through any two mirror points bounds its relative endpoint
norm by the sum of the two route lengths. -/
theorem norm_relativePolyhedralEndpoint_le_dist_add_dist_of_mirrors :
    letI := A.torusMulAction
    letI := A.orbitMetric
    ∀ (q r m n : TorusOrbit G basis),
      m ∈ A.quotientMirrorLocus → n ∈ A.quotientMirrorLocus →
      ∀ u : A.RelativePolyhedralOneChains,
        (∀ y : A.QuotientInteriorOrbit, A.relativePolyhedralBoundaryOne u y =
          (Finsupp.single r (1 : ZMod 2) - Finsupp.single q (1 : ZMod 2)) y.val) →
        ‖A.relativePolyhedralEndpointNormed u‖ ≤ dist q m + dist n r := by
  let _ := A.torusMulAction
  let _ := A.orbitMetric
  intro q r m n hm hn u hu
  obtain ⟨Uq, _, hUq⟩ := A.exists_relativePolyhedralLift_between q m
  obtain ⟨Ur, _, hUr⟩ := A.exists_relativePolyhedralLift_between n r
  let vq := A.projectRelativePolyhedralOne (torusPolyhedralOneChainModTwo basis Uq)
  let vr := A.projectRelativePolyhedralOne (torusPolyhedralOneChainModTwo basis Ur)
  have hq : ‖A.relativePolyhedralEndpointNormed vq‖ ≤ dist q m :=
    A.norm_relativePolyhedralEndpoint_le_dist_of_pair q m vq hUq
  have hr : ‖A.relativePolyhedralEndpointNormed vr‖ ≤ dist n r :=
    A.norm_relativePolyhedralEndpoint_le_dist_of_pair n r vr hUr
  have hagree : A.relativePolyhedralEndpointNormed u =
      A.relativePolyhedralEndpointNormed (vq + vr) := by
    apply (A.relativePolyhedralEndpointNormed_eq_iff u (vq + vr)).mpr
    ext y
    rw [map_add, hu]
    change (Finsupp.single r (1 : ZMod 2) - Finsupp.single q (1 : ZMod 2)) y.val =
      A.quotientRelativeEndpointOfPolyhedralLift
          (torusPolyhedralOneChainModTwo basis Uq) y +
        A.quotientRelativeEndpointOfPolyhedralLift
          (torusPolyhedralOneChainModTwo basis Ur) y
    rw [hUq, hUr]
    have hmy : m ≠ y.val := by
      intro h
      exact y.property (h ▸ hm)
    have hny : n ≠ y.val := by
      intro h
      exact y.property (h ▸ hn)
    simp [Finsupp.sub_apply, hmy, hny]
    rw [CharTwo.sub_eq_add, add_comm]
  calc
    ‖A.relativePolyhedralEndpointNormed u‖ =
        ‖A.relativePolyhedralEndpointNormed (vq + vr)‖ := congrArg norm hagree
    _ = ‖A.relativePolyhedralEndpointNormed vq +
        A.relativePolyhedralEndpointNormed vr‖ := by rw [map_add]
    _ ≤ ‖A.relativePolyhedralEndpointNormed vq‖ +
        ‖A.relativePolyhedralEndpointNormed vr‖ :=
      norm_add_le (A.relativePolyhedralEndpointNormed vq)
        (A.relativePolyhedralEndpointNormed vr)
    _ ≤ dist q m + dist n r := add_le_add hq hr

/-- Routing through arbitrarily near mirror points gives the sum of the two
distances to the mirror locus. -/
theorem norm_relativePolyhedralEndpoint_le_infDist_add_infDist_of_pair :
    letI := A.torusMulAction
    letI := A.orbitMetric
    ∀ (_hM : A.quotientMirrorLocus.Nonempty) (q r : TorusOrbit G basis)
      (u : A.RelativePolyhedralOneChains),
      (∀ y : A.QuotientInteriorOrbit, A.relativePolyhedralBoundaryOne u y =
        (Finsupp.single r (1 : ZMod 2) - Finsupp.single q (1 : ZMod 2)) y.val) →
      ‖A.relativePolyhedralEndpointNormed u‖ ≤
        infDist q A.quotientMirrorLocus + infDist r A.quotientMirrorLocus := by
  let _ := A.torusMulAction
  let _ := A.orbitMetric
  intro hM q r u hu
  by_contra hle
  have hstrict : infDist q A.quotientMirrorLocus + infDist r A.quotientMirrorLocus <
      ‖A.relativePolyhedralEndpointNormed u‖ := lt_of_not_ge hle
  let ε := (‖A.relativePolyhedralEndpointNormed u‖ -
    (infDist q A.quotientMirrorLocus + infDist r A.quotientMirrorLocus)) / 4
  have hε : 0 < ε := by dsimp only [ε]; linarith
  obtain ⟨m, hm, hqm⟩ := (infDist_lt_iff hM).mp
    (lt_add_of_pos_right (infDist q A.quotientMirrorLocus) hε)
  obtain ⟨n, hn, hrn⟩ := (infDist_lt_iff hM).mp
    (lt_add_of_pos_right (infDist r A.quotientMirrorLocus) hε)
  have hbound := A.norm_relativePolyhedralEndpoint_le_dist_add_dist_of_mirrors
    q r m n hm hn u hu
  rw [dist_comm r n] at hrn
  dsimp only [ε] at hqm hrn
  linarith

/-- The norm of a relative endpoint pair is bounded by its distance after the
whole mirror locus is collapsed. -/
theorem norm_relativePolyhedralEndpoint_le_mirrorCollapsedDist_of_pair :
    letI := A.torusMulAction
    letI := A.orbitMetric
    ∀ (_hM : A.quotientMirrorLocus.Nonempty) (q r : TorusOrbit G basis)
      (u : A.RelativePolyhedralOneChains),
      (∀ y : A.QuotientInteriorOrbit, A.relativePolyhedralBoundaryOne u y =
        (Finsupp.single r (1 : ZMod 2) - Finsupp.single q (1 : ZMod 2)) y.val) →
      ‖A.relativePolyhedralEndpointNormed u‖ ≤
        MinMax.mirrorCollapsedDist A.quotientMirrorLocus q r := by
  let _ := A.torusMulAction
  let _ := A.orbitMetric
  intro hM q r u hu
  rw [MinMax.mirrorCollapsedDist]
  apply le_min
  · exact A.norm_relativePolyhedralEndpoint_le_dist_of_pair q r u hu
  · exact A.norm_relativePolyhedralEndpoint_le_infDist_add_infDist_of_pair hM q r u hu

end MinMax.FlatTorus.AffineTorusAction
