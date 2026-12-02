import MinMax.FlatTorus.AffineQuotientSegmentTransfer
import MinMax.FlatTorus.TorusPolyhedralCyclesModTwo

/-! # Affine endpoint transport and transfer for polyhedral segment chains -/

namespace MinMax.FlatTorus.AffineTorusAction

variable {G : Type*} [Group G] {basis : LatticeBasis} (A : AffineTorusAction G basis)

/-- Applying the endpoint operator commutes with affine transport. -/
theorem endpoint_pushPolyhedralOneChain (g : G) (U : torusPolyhedralOneChains basis) :
    torusPolyhedralEndpoint basis (A.pushPolyhedralOneChain g U) =
      (torusPolyhedralEndpoint basis U).mapDomain (A.smulHomeomorph g) := by
  let E := torusPolyhedralEndpoint basis
  let P := A.pushPolyhedralOneChain g
  let Q := Finsupp.mapDomain.addMonoidHom (M := ℤ) (A.smulHomeomorph g)
  change E (P U) = Q (E U)
  apply AddSubgroup.closure_induction (p := fun v hv => E (P ⟨v, hv⟩) = Q (E ⟨v, hv⟩)) ?_ ?_ ?_ ?_ U.property
  · rintro _ ⟨⟨a, b⟩, rfl⟩
    obtain ⟨t, ht⟩ := QuotientAddGroup.mk_surjective (A.translation g)
    let V := torusPolyhedralSegment basis a b
    have hP : P V = torusPolyhedralSegment basis (A.linear g a + t) (A.linear g b + t) :=
      Subtype.ext (A.pushVectorMeasure_torusSegment g t ht a b)
    change E (P V) = Q (E V)
    rw [hP]
    change torusPolyhedralEndpoint basis ⟨_, _⟩ = Q (torusPolyhedralEndpoint basis ⟨_, _⟩)
    rw [torusPolyhedralEndpoint_segment, torusPolyhedralEndpoint_segment, Q.map_sub]
    simp only [Q, Finsupp.mapDomain.addMonoidHom_apply, Finsupp.mapDomain_single,
      A.smul_homeomorph_lift g t ht]
  · change E (P 0) = Q (E 0)
    simp
  · intro u v hu hv hU hV
    change E (P (⟨u, hu⟩ + ⟨v, hv⟩)) = Q (E (⟨u, hu⟩ + ⟨v, hv⟩))
    simp only [map_add, hU, hV]
  · intro u hu hU
    change E (P (-⟨u, hu⟩)) = Q (E (-⟨u, hu⟩))
    simp only [map_neg, hU]

/-- Affine transport also commutes with endpoints modulo two. -/
theorem endpoint_pushPolyhedralOneChainModTwo (g : G) (x : TorusPolyhedralOneChainsModTwo basis) :
    torusPolyhedralEndpointModTwo basis (A.pushPolyhedralOneChainModTwo g x) =
      (torusPolyhedralEndpointModTwo basis x).mapDomain (A.smulHomeomorph g) := by
  obtain ⟨U, rfl⟩ := QuotientAddGroup.mk_surjective x
  let F := torusPolyhedralOneChainModTwo basis
  change torusPolyhedralEndpointModTwo basis (A.pushPolyhedralOneChainModTwo g (F U)) =
    (torusPolyhedralEndpointModTwo basis (F U)).mapDomain (A.smulHomeomorph g)
  rw [A.pushPolyhedralOneChainModTwo_mk, torusPolyhedralEndpointModTwo_mk,
    torusPolyhedralEndpointModTwo_mk, A.endpoint_pushPolyhedralOneChain]
  exact (DFunLike.congr_fun
    (Finsupp.mapDomain.addMonoidHom_comp_mapRange (A.smulHomeomorph g) (Int.castAddHom (ZMod 2)))
    (torusPolyhedralEndpoint basis U)).symm

variable [Fintype G]

/-- The torus endpoints of a transferred segment are the group sums of
the two endpoint lifts, so stabilizer multiplicity is retained. -/
theorem endpoint_orbitPolyhedralTransfer_segment (a b : Plane) :
    torusPolyhedralEndpointModTwo basis
        (A.orbitPolyhedralTransfer (torusPolyhedralOneChainModTwo basis (torusPolyhedralSegment basis a b))) =
      (∑ g : G, Finsupp.single (A.smulHomeomorph g (b : Torus basis)) (1 : ZMod 2)) -
        (∑ g : G, Finsupp.single (A.smulHomeomorph g (a : Torus basis)) (1 : ZMod 2)) := by
  rw [orbitPolyhedralTransfer, map_sum, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro g _
  rw [A.endpoint_pushPolyhedralOneChainModTwo, torusPolyhedralEndpointModTwo_mk]
  change (((Finsupp.mapRange.addMonoidHom (Int.castAddHom (ZMod 2)))
    (torusPolyhedralEndpoint basis ⟨_, _⟩)).mapDomain (A.smulHomeomorph g)) = _
  rw [torusPolyhedralEndpoint_segment, map_sub]
  simp only [Finsupp.mapRange.addMonoidHom_apply, Finsupp.mapRange_single, Int.coe_castAddHom, Int.cast_one]
  change (Finsupp.mapDomain.addMonoidHom (A.smulHomeomorph g)) (_ - _) = _
  rw [map_sub]
  simp only [Finsupp.mapDomain.addMonoidHom_apply, Finsupp.mapDomain_single]

/-- Involution-fixed endpoint lifts cancel in the group sum modulo two.
This applies to order-two rotations as well as to mirrors. -/
theorem orbitEndpointSum_eq_zero_of_fixed_involution (h : G) (hNe : h ≠ 1) (hh : h * h = 1)
    (q : Torus basis) (hq : A.smulHomeomorph h q = q) :
    (∑ g : G, Finsupp.single (A.smulHomeomorph g q) (1 : ZMod 2)) = 0 := by
  classical
  let := A.torusMulAction
  have hq' : h • q = q := hq
  apply Finset.sum_ninvolution (s := Finset.univ) (f := fun g : G => Finsupp.single (g • q) (1 : ZMod 2))
    (fun g => g * h)
  · intro g
    rw [mul_smul, hq', ← Finsupp.single_add, show (1 + 1 : ZMod 2) = 0 by decide, Finsupp.single_zero]
  · intro g _ he
    exact hNe (mul_left_cancel (he.trans (mul_one g).symm))
  · exact fun _ => Finset.mem_univ _
  · intro g
    rw [mul_assoc, hh, mul_one]

end MinMax.FlatTorus.AffineTorusAction
