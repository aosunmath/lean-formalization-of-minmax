import MinMax.FlatTorus.TorusPolyhedralCyclesModTwo
import MinMax.FlatTorus.TorusPolyhedralCycleWinding

/-! # Mod-two homology of polyhedral torus cycles -/

namespace MinMax.FlatTorus

open MeasureTheory Set

variable {basis : LatticeBasis}

/-- The straight segment from zero to a lattice vector is an oriented cycle. -/
@[simp] theorem torusPolyhedralEndpoint_latticeSegment (z : lattice basis) :
    torusPolyhedralEndpoint basis (torusPolyhedralSegment basis 0 z) = 0 := by
  have hz : ((z : Plane) : Torus basis) = 0 := (QuotientAddGroup.eq_zero_iff _).mpr z.property
  change torusPolyhedralEndpoint basis ⟨_, _⟩ = _
  rw [torusPolyhedralEndpoint_segment, hz, show ((0 : Plane) : Torus basis) = 0 from rfl, sub_self]

/-- A closed oriented polyhedral representative defines a mod-two
polyhedral boundary exactly when its lattice winding is even. -/
theorem mem_range_torusPolyhedralBoundaryInclusion_iff_even_winding (U : torusPolyhedralOneChains basis)
    (hU : torusPolyhedralEndpoint basis U = 0) :
    torusPolyhedralOneChainModTwo basis U ∈ range (torusPolyhedralBoundaryInclusion basis) ↔
      ∃ z : lattice basis, U.val univ = (z : Plane) + (z : Plane) := by
  constructor
  · rintro ⟨x, hx⟩
    obtain ⟨⟨_, a, rfl⟩, rfl⟩ := QuotientAddGroup.mk_surjective x
    change torusPolyhedralBoundaryInclusion basis (torusPolyhedralBoundaryModTwo basis a) = _ at hx
    rw [torusPolyhedralBoundaryInclusion_boundaryModTwo] at hx
    obtain ⟨W, hW⟩ := (torusPolyhedralOneChainModTwo_eq_iff _ _).mp hx.symm
    have hE := congrArg (torusPolyhedralEndpoint basis) hW
    rw [map_sub, map_add, hU, torusPolyhedralEndpoint_boundary, sub_self] at hE
    have hClosed : torusPolyhedralEndpoint basis W = 0 := by
      ext q
      have hq := congrArg (fun d : Torus basis →₀ ℤ => d q) hE
      rw [Finsupp.zero_apply, Finsupp.add_apply] at hq
      exact add_self_eq_zero.mp hq.symm
    obtain ⟨z, hz, _⟩ := exists_torusPolyhedralBoundary_sub_latticeReference W hClosed
    refine ⟨z, ?_⟩
    have hT := congrArg (fun V : torusPolyhedralOneChains basis => V.val univ) hW
    change U.val univ - (torusPolyhedralBoundary basis a).val univ = W.val univ + W.val univ at hT
    rwa [(torusPolyhedralBoundary_zero_totalVector_and_exact_eval a).1, sub_zero, hz] at hT
  · rintro ⟨z, hz⟩
    let R := torusPolyhedralSegment basis 0 z
    have hEndpoint : torusPolyhedralEndpoint basis (U - R - R) = 0 := by
      rw [map_sub, map_sub, hU, show torusPolyhedralEndpoint basis R = 0 from torusPolyhedralEndpoint_latticeSegment z,
        sub_self, sub_self]
    have hT : R.val univ = (z : Plane) := by
      change (torusSegmentVectorMeasure basis 0 z) univ = _
      rw [torusSegmentVectorMeasure_univ, sub_zero]
    have hTot : (U - R - R).val univ = 0 := by
      change U.val univ - R.val univ - R.val univ = 0
      rw [hz, hT]
      abel
    obtain ⟨a, ha⟩ := (mem_torusPolyhedralBoundaries_iff_endpoint_and_totalVector_eq_zero _).mpr ⟨hEndpoint, hTot⟩
    refine ⟨torusPolyhedralBoundaryModTwo basis a, ?_⟩
    rw [torusPolyhedralBoundaryInclusion_boundaryModTwo, ha]
    exact (torusPolyhedralOneChainModTwo_eq_iff _ _).mpr ⟨-R, by abel⟩

/-- Every closed mod-two polyhedral chain is a polyhedral boundary plus the
mod-two class of a single straight lattice loop. -/
theorem exists_torusPolyhedralBoundary_add_latticeReference_of_endpoint_eq_zero
    (x : TorusPolyhedralOneChainsModTwo basis) (hx : torusPolyhedralEndpointModTwo basis x = 0) :
    ∃ (a : torusPolyhedralDensities basis) (z : lattice basis),
      x = torusPolyhedralBoundaryInclusion basis (torusPolyhedralBoundaryModTwo basis a) +
        torusPolyhedralOneChainModTwo basis (torusPolyhedralSegment basis 0 z) := by
  obtain ⟨U, hRep, hU⟩ := exists_closed_representative_torusPolyhedralEndpointModTwo_eq_zero x hx
  obtain ⟨z, _, a, ha⟩ := exists_torusPolyhedralBoundary_sub_latticeReference U hU
  refine ⟨a, z, ?_⟩
  rw [← hRep, torusPolyhedralBoundaryInclusion_boundaryModTwo, ← map_add, ha, sub_add_cancel]

end MinMax.FlatTorus
