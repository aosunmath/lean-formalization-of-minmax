import MinMax.FlatTorus.TorusAmbientPolyhedralFlatGroup
import MinMax.FlatTorus.TorusPolyhedralEndpoints

/-! # Closed polyhedral torus chains modulo two -/

namespace MinMax.FlatTorus

variable {basis : LatticeBasis}

private noncomputable def reduceEndpointCoefficients (basis : LatticeBasis) :
    (Torus basis →₀ ℤ) →+ (Torus basis →₀ ZMod 2) :=
  Finsupp.mapRange.addMonoidHom (Int.castAddHom (ZMod 2))

private theorem reduceEndpointCoefficients_apply (d : Torus basis →₀ ℤ) (q : Torus basis) :
    reduceEndpointCoefficients basis d q = (d q : ZMod 2) :=
  rfl

private theorem exists_half_endpoint_of_reduce_eq_zero (d : Torus basis →₀ ℤ)
    (hd : reduceEndpointCoefficients basis d = 0) : ∃ e : Torus basis →₀ ℤ, d = e + e := by
  let e := d.mapRange (fun k => k / 2) (by decide)
  refine ⟨e, ?_⟩
  ext q
  have hq := congrArg (fun v : Torus basis →₀ ZMod 2 => v q) hd
  rw [reduceEndpointCoefficients_apply, Finsupp.zero_apply] at hq
  obtain ⟨k, hk⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd (d q) 2).1 hq
  change d q = d q / 2 + d q / 2
  omega

/-- Reduce the endpoint boundary to coefficients modulo two. -/
noncomputable def torusPolyhedralEndpointModTwo (basis : LatticeBasis) :
    TorusPolyhedralOneChainsModTwo basis →+ (Torus basis →₀ ZMod 2) :=
  QuotientAddGroup.lift (evenTorusPolyhedralOneChains basis)
    ((reduceEndpointCoefficients basis).comp (torusPolyhedralEndpoint basis)) (by
      intro U hU
      obtain ⟨W, hW⟩ : ∃ W : torusPolyhedralOneChains basis, (2 : ℕ) • W = U := hU
      change reduceEndpointCoefficients basis (torusPolyhedralEndpoint basis U) = 0
      rw [← hW, two_nsmul, map_add]
      ext q
      rw [reduceEndpointCoefficients_apply, Finsupp.zero_apply, Finsupp.add_apply, Int.cast_add, ← two_mul]
      rw [show (2 : ZMod 2) = 0 by decide, zero_mul])

@[simp] theorem torusPolyhedralEndpointModTwo_mk (U : torusPolyhedralOneChains basis) :
    torusPolyhedralEndpointModTwo basis (torusPolyhedralOneChainModTwo basis U) =
      reduceEndpointCoefficients basis (torusPolyhedralEndpoint basis U) := rfl

@[simp] theorem torusPolyhedralEndpointModTwo_boundaryInclusion (x : TorusPolyhedralBoundariesModTwo basis) :
    torusPolyhedralEndpointModTwo basis (torusPolyhedralBoundaryInclusion basis x) = 0 := by
  obtain ⟨⟨_, a, rfl⟩, rfl⟩ := QuotientAddGroup.mk_surjective x
  change torusPolyhedralEndpointModTwo basis
    (torusPolyhedralBoundaryInclusion basis (torusPolyhedralBoundaryModTwo basis a)) = 0
  rw [torusPolyhedralBoundaryInclusion_boundaryModTwo, torusPolyhedralEndpointModTwo_mk,
    torusPolyhedralEndpoint_boundary, map_zero]

/-- A polyhedral chain whose endpoint counts are even can be corrected by
twice an oriented segment chain to give an oriented cycle. -/
theorem exists_closed_representative_torusPolyhedralEndpointModTwo_eq_zero
    (x : TorusPolyhedralOneChainsModTwo basis) (hx : torusPolyhedralEndpointModTwo basis x = 0) :
    ∃ U : torusPolyhedralOneChains basis, torusPolyhedralOneChainModTwo basis U = x ∧
      torusPolyhedralEndpoint basis U = 0 := by
  obtain ⟨V, rfl⟩ := QuotientAddGroup.mk_surjective x
  change torusPolyhedralEndpointModTwo basis (torusPolyhedralOneChainModTwo basis V) = 0 at hx
  rw [torusPolyhedralEndpointModTwo_mk] at hx
  obtain ⟨d, hd⟩ := exists_half_endpoint_of_reduce_eq_zero _ hx
  have hDegree := torusEndpointDegree_polyhedralEndpoint V
  rw [hd, map_add] at hDegree
  obtain ⟨W, hW⟩ := exists_torusPolyhedralOneChain_endpoint d (add_self_eq_zero.mp hDegree)
  refine ⟨V - W - W, ?_, ?_⟩
  · change torusPolyhedralOneChainModTwo basis (V - W - W) = torusPolyhedralOneChainModTwo basis V
    exact (torusPolyhedralOneChainModTwo_eq_iff _ _).mpr ⟨-W, by abel⟩
  · rw [map_sub, map_sub, hd, hW, add_sub_cancel_right, sub_self]

end MinMax.FlatTorus
