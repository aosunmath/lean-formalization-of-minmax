import MinMax.FlatTorus.TorusPolyhedralEndpoints
import MinMax.FlatTorus.TorusPolyhedralModTwo

/-! # Oriented polyhedral torus cycles modulo triangle boundaries -/

namespace MinMax.FlatTorus

open MeasureTheory Set

variable {basis : LatticeBasis}

/-- An oriented projected segment as a member of the polyhedral chain group. -/
noncomputable def torusPolyhedralSegment (basis : LatticeBasis) (a b : Plane) : torusPolyhedralOneChains basis :=
  ⟨torusSegmentVectorMeasure basis a b, torusSegmentVectorMeasure_mem_oneChains a b⟩

private noncomputable def moduloBoundaries (basis : LatticeBasis) :=
  QuotientAddGroup.mk' (TorusPolyhedralBoundaries basis)

private theorem moduloBoundaries_triangle (a b c : Plane) :
    moduloBoundaries basis (torusPolyhedralSegment basis a b) +
        moduloBoundaries basis (torusPolyhedralSegment basis b c) =
      moduloBoundaries basis (torusPolyhedralSegment basis a c) := by
  let t : torusPolyhedralDensities basis := ⟨_, torusTriangleDensity_mem_polyhedral a b c⟩
  let U := torusPolyhedralSegment basis a b + torusPolyhedralSegment basis b c - torusPolyhedralSegment basis a c
  have hU : U ∈ TorusPolyhedralBoundaries basis :=
    ⟨t, Subtype.ext (boundary_triangle_eq_segment_sum a b c)⟩
  have hQ : moduloBoundaries basis U = 0 := (QuotientAddGroup.eq_zero_iff U).mpr hU
  change moduloBoundaries basis (_ + _ - _) = 0 at hQ
  rw [map_sub, map_add] at hQ
  exact sub_eq_zero.mp hQ

/-- A common lattice translation does not change the projected segment. -/
theorem torusPolyhedralSegment_add_lattice (a b : Plane) (z : lattice basis) :
    torusPolyhedralSegment basis (a + z) (b + z) = torusPolyhedralSegment basis a b := by
  apply Subtype.ext
  apply torusVectorMeasure_ext_of_smooth_tests
  intro ω _
  simp only [torusPolyhedralSegment, vectorMeasureOneFormEval_torusSegment, torusSegmentEval_add_lattice]

private noncomputable def latticeReferenceModuloBoundaries (basis : LatticeBasis) :
    lattice basis →+ (torusPolyhedralOneChains basis ⧸ TorusPolyhedralBoundaries basis) where
  toFun z := moduloBoundaries basis (torusPolyhedralSegment basis 0 z)
  map_zero' := by
    have h : torusPolyhedralSegment basis 0 0 = 0 := Subtype.ext (torusSegmentVectorMeasure_self _)
    rw [Submodule.coe_zero, h, map_zero]
  map_add' z w := by
    change moduloBoundaries basis (torusPolyhedralSegment basis 0 ((z : Plane) + w)) =
      moduloBoundaries basis (torusPolyhedralSegment basis 0 z) +
        moduloBoundaries basis (torusPolyhedralSegment basis 0 w)
    have hShift := torusPolyhedralSegment_add_lattice (basis := basis) 0 (w : Plane) z
    rw [zero_add, add_comm (w : Plane)] at hShift
    rw [← hShift]
    exact (moduloBoundaries_triangle 0 (z : Plane) ((z : Plane) + w)).symm

private noncomputable def torusPlaneRepresentative (basis : LatticeBasis) (q : Torus basis) : Plane :=
  (QuotientAddGroup.mk_surjective (s := (lattice basis).toAddSubgroup) q).choose

private theorem torusPlaneRepresentative_projects (q : Torus basis) :
    ((torusPlaneRepresentative basis q : Plane) : Torus basis) = q :=
  (QuotientAddGroup.mk_surjective (s := (lattice basis).toAddSubgroup) q).choose_spec

private noncomputable def connectorModuloBoundaries (basis : LatticeBasis) :
    (Torus basis →₀ ℤ) →+ (torusPolyhedralOneChains basis ⧸ TorusPolyhedralBoundaries basis) :=
  endpointEval fun q => moduloBoundaries basis (torusPolyhedralSegment basis 0 (torusPlaneRepresentative basis q))

private noncomputable def segmentLatticeOffset (basis : LatticeBasis) (a : Plane) : lattice basis :=
  ⟨a - torusPlaneRepresentative basis a, QuotientAddGroup.eq_iff_sub_mem.mp
    (torusPlaneRepresentative_projects (a : Torus basis)).symm⟩

private theorem moduloBoundaries_segment_from_origin (a : Plane) :
    moduloBoundaries basis (torusPolyhedralSegment basis 0 a) =
      latticeReferenceModuloBoundaries basis (segmentLatticeOffset basis a) +
        moduloBoundaries basis (torusPolyhedralSegment basis 0 (torusPlaneRepresentative basis a)) := by
  let p := torusPlaneRepresentative basis (a : Torus basis)
  let z := segmentLatticeOffset basis a
  have hShift := torusPolyhedralSegment_add_lattice (basis := basis) 0 p z
  have hz : p + (z : Plane) = a := by change p + (a - p) = a; abel
  rw [zero_add, hz] at hShift
  change _ = moduloBoundaries basis (torusPolyhedralSegment basis 0 z) +
    moduloBoundaries basis (torusPolyhedralSegment basis 0 p)
  rw [← hShift]
  exact (moduloBoundaries_triangle 0 (z : Plane) a).symm

private theorem exists_latticeReference_moduloBoundaries (U : torusPolyhedralOneChains basis) :
    ∃ z : lattice basis, moduloBoundaries basis U = latticeReferenceModuloBoundaries basis z +
      connectorModuloBoundaries basis (torusPolyhedralEndpoint basis U) := by
  let Q := moduloBoundaries basis
  let R := latticeReferenceModuloBoundaries basis
  let C := connectorModuloBoundaries basis
  let E := torusPolyhedralEndpoint basis
  change ∃ z, Q U = R z + C (E U)
  apply AddSubgroup.closure_induction (p := fun v hv => ∃ z, Q ⟨v, hv⟩ = R z + C (E ⟨v, hv⟩)) ?_ ?_ ?_ ?_ U.property
  · rintro _ ⟨⟨a, b⟩, rfl⟩
    refine ⟨segmentLatticeOffset basis b - segmentLatticeOffset basis a, ?_⟩
    let S := torusPolyhedralSegment basis
    have h : Q (S a b) = Q (S 0 b) - Q (S 0 a) := by
      rw [eq_sub_iff_add_eq, add_comm]
      exact moduloBoundaries_triangle 0 a b
    change Q (S a b) = R (_ - _) + C (E (S a b))
    have hC (q : Torus basis) : C (Finsupp.single q 1) = Q (S 0 (torusPlaneRepresentative basis q)) := by
      change endpointEval (fun q => Q (S 0 (torusPlaneRepresentative basis q))) (Finsupp.single q 1) = _
      rw [endpointEval_single, one_zsmul]
    rw [h, moduloBoundaries_segment_from_origin (basis := basis) b,
      moduloBoundaries_segment_from_origin (basis := basis) a, R.map_sub,
      show E (S a b) = _ from torusPolyhedralEndpoint_segment a b, C.map_sub, hC, hC]
    dsimp only [R, Q, S]
    abel
  · exact ⟨0, by change Q 0 = R 0 + C (E 0); simp⟩
  · rintro u v hu hv ⟨z, hz⟩ ⟨w, hw⟩
    refine ⟨z + w, ?_⟩
    change Q (⟨u, hu⟩ + ⟨v, hv⟩) = R (z + w) + C (E (⟨u, hu⟩ + ⟨v, hv⟩))
    rw [Q.map_add, hz, hw, R.map_add, E.map_add, C.map_add]
    abel
  · rintro u hu ⟨z, hz⟩
    refine ⟨-z, ?_⟩
    change Q (-⟨u, hu⟩) = R (-z) + C (E (-⟨u, hu⟩))
    rw [Q.map_neg, hz, R.map_neg, E.map_neg, C.map_neg, neg_add]

private noncomputable def totalVectorModuloBoundaries (basis : LatticeBasis) :
    (torusPolyhedralOneChains basis ⧸ TorusPolyhedralBoundaries basis) →+ Plane :=
  QuotientAddGroup.lift _
    { toFun := fun U => U.val univ
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
    (by rintro _ ⟨u, rfl⟩; exact (torusPolyhedralBoundary_zero_totalVector_and_exact_eval u).1)

/-- Every closed oriented polyhedral cycle is a straight lattice loop
plus a signed polyhedral triangle boundary. Its total vector is its winding. -/
theorem exists_torusPolyhedralBoundary_sub_latticeReference (U : torusPolyhedralOneChains basis)
    (hU : torusPolyhedralEndpoint basis U = 0) :
    ∃ z : lattice basis, U.val univ = (z : Plane) ∧
      U - torusPolyhedralSegment basis 0 z ∈ TorusPolyhedralBoundaries basis := by
  obtain ⟨z, hz⟩ := exists_latticeReference_moduloBoundaries U
  rw [hU, map_zero, add_zero] at hz
  change moduloBoundaries basis U = moduloBoundaries basis (torusPolyhedralSegment basis 0 z) at hz
  refine ⟨z, ?_, QuotientAddGroup.eq_iff_sub_mem.mp hz⟩
  have h := congrArg (totalVectorModuloBoundaries basis) hz
  change U.val univ = (torusSegmentVectorMeasure basis 0 z) univ at h
  rwa [torusSegmentVectorMeasure_univ, sub_zero] at h

/-- Zero endpoint boundary and zero oriented winding characterize the
boundaries among oriented polyhedral segment chains. -/
theorem mem_torusPolyhedralBoundaries_iff_endpoint_and_totalVector_eq_zero (U : torusPolyhedralOneChains basis) :
    U ∈ TorusPolyhedralBoundaries basis ↔ torusPolyhedralEndpoint basis U = 0 ∧ U.val univ = 0 := by
  constructor
  · rintro ⟨a, rfl⟩
    exact ⟨torusPolyhedralEndpoint_boundary a, (torusPolyhedralBoundary_zero_totalVector_and_exact_eval a).1⟩
  · rintro ⟨hU, hTot⟩
    obtain ⟨z, hz, hB⟩ := exists_torusPolyhedralBoundary_sub_latticeReference U hU
    have hZero : z = 0 := Subtype.ext (hz.symm.trans hTot)
    rw [hZero, Submodule.coe_zero, show torusPolyhedralSegment basis 0 0 = 0 from
      Subtype.ext (torusSegmentVectorMeasure_self _), sub_zero] at hB
    exact hB

end MinMax.FlatTorus
