import MinMax.FlatTorus.TorusAmbientPolyhedralCompletion
import MinMax.FlatTorus.TorusPolyhedralEvenWinding

/-! # The four lattice winding classes in the polyhedral flat completion -/

namespace MinMax.FlatTorus

open MeasureTheory Set Topology UniformSpace

variable {basis : LatticeBasis}

private noncomputable def latticeFromCoordinates (basis : LatticeBasis) (k : Fin 2 → ℤ) : lattice basis :=
  (basis.restrictScalars ℤ).repr.symm (Finsupp.equivFunOnFinite.symm k)

private theorem latticeFromCoordinates_repr (k : Fin 2 → ℤ) (i : Fin 2) :
    (basis.restrictScalars ℤ).repr (latticeFromCoordinates basis k) i = k i := by
  simp [latticeFromCoordinates]

/-- The four lattice representatives with basis coordinates in `{0,1}`. -/
noncomputable def latticeParityRepresentative (basis : LatticeBasis) (r : Fin 2 → Fin 2) : lattice basis :=
  latticeFromCoordinates basis fun i => ((r i).val : ℤ)

@[simp] theorem latticeParityRepresentative_repr (r : Fin 2 → Fin 2) (i : Fin 2) :
    (basis.restrictScalars ℤ).repr (latticeParityRepresentative basis r) i = (r i).val :=
  latticeFromCoordinates_repr _ _

theorem exists_latticeParityRepresentative_evenDifference (z : lattice basis) :
    ∃ (r : Fin 2 → Fin 2) (w : lattice basis), z - latticeParityRepresentative basis r = w + w := by
  let k (i : Fin 2) : ℤ := (basis.restrictScalars ℤ).repr z i
  let r (i : Fin 2) : Fin 2 := ⟨(k i % 2).toNat, by omega⟩
  let w := latticeFromCoordinates basis fun i => k i / 2
  let R : lattice basis ≃ₗ[ℤ] (Fin 2 →₀ ℤ) := (basis.restrictScalars ℤ).repr
  refine ⟨r, w, ?_⟩
  apply R.injective
  ext i
  change R (z - latticeParityRepresentative basis r) i = R (w + w) i
  have hr : R (latticeParityRepresentative basis r) i = (r i).val :=
    latticeFromCoordinates_repr (fun j => ((r j).val : ℤ)) i
  have hw : R w i = k i / 2 := latticeFromCoordinates_repr _ i
  calc
    _ = R z i - R (latticeParityRepresentative basis r) i :=
      congrArg (fun f : Fin 2 →₀ ℤ => f i) (R.map_sub z (latticeParityRepresentative basis r))
    _ = R w i + R w i := by
      rw [hr, hw]
      change k i - ((k i % 2).toNat : ℤ) = k i / 2 + k i / 2
      omega
    _ = _ := (congrArg (fun f : Fin 2 →₀ ℤ => f i) (R.map_add w w)).symm

/-- The polyhedral mod-two cycle that represents a coordinate winding class. -/
noncomputable def torusPolyhedralWindingReference (basis : LatticeBasis) (r : Fin 2 → Fin 2) :
    TorusPolyhedralOneChainsModTwo basis :=
  torusPolyhedralOneChainModTwo basis (torusPolyhedralSegment basis 0 (latticeParityRepresentative basis r))

/-- Every closed polyhedral mod-two chain is a boundary translated by
one of the four coordinate winding representatives. -/
theorem exists_torusPolyhedralBoundary_add_windingReference (x : TorusPolyhedralOneChainsModTwo basis)
    (hx : torusPolyhedralEndpointModTwo basis x = 0) :
    ∃ (r : Fin 2 → Fin 2) (y : TorusPolyhedralBoundariesModTwo basis),
      x = torusPolyhedralBoundaryInclusion basis y + torusPolyhedralWindingReference basis r := by
  obtain ⟨a, z, hX⟩ := exists_torusPolyhedralBoundary_add_latticeReference_of_endpoint_eq_zero x hx
  obtain ⟨r, w, hw⟩ := exists_latticeParityRepresentative_evenDifference z
  let z' := latticeParityRepresentative basis r
  let S (v : lattice basis) := torusPolyhedralSegment basis 0 v
  have hE : torusPolyhedralEndpoint basis (S z - S z') = 0 := by
    simp only [map_sub, S, torusPolyhedralEndpoint_latticeSegment, sub_zero]
  have hT : (S z - S z').val univ = (w : Plane) + (w : Plane) := by
    change (torusSegmentVectorMeasure basis 0 (z : Plane)) univ -
      (torusSegmentVectorMeasure basis 0 (z' : Plane)) univ = _
    rw [torusSegmentVectorMeasure_univ, torusSegmentVectorMeasure_univ, sub_zero, sub_zero]
    exact congrArg Subtype.val hw
  obtain ⟨y, hy⟩ := (mem_range_torusPolyhedralBoundaryInclusion_iff_even_winding (S z - S z') hE).mpr ⟨w, hT⟩
  refine ⟨r, torusPolyhedralBoundaryModTwo basis a + y, ?_⟩
  change torusPolyhedralBoundaryInclusion basis y = torusPolyhedralOneChainModTwo basis (S z - S z') at hy
  change _ = _ + torusPolyhedralOneChainModTwo basis (S z')
  rw [hX, (torusPolyhedralBoundaryInclusion basis).map_add, hy, map_sub]
  change _ + torusPolyhedralOneChainModTwo basis (S z) = _
  abel

/-- Closed polyhedral mod-two cycles inside the ambient flat completion. -/
noncomputable def torusPolyhedralCyclesInAmbientCompletion (basis : LatticeBasis) :
    Set (TorusAmbientFlatChains basis) :=
  letI := torusAmbientPolyhedralFlatGroup basis
  (fun x : TorusPolyhedralOneChainsModTwo basis => (x : TorusAmbientFlatChains basis)) ''
    {x | torusPolyhedralEndpointModTwo basis x = 0}

/-- The closure of all polyhedral mod-two cycles is covered by four
translates of the completed boundary space. -/
theorem closure_torusPolyhedralCyclesInAmbientCompletion :
    letI := torusAmbientPolyhedralFlatGroup basis
    closure (torusPolyhedralCyclesInAmbientCompletion basis) =
      ⋃ r : Fin 2 → Fin 2,
        (fun x : TorusAmbientFlatChains basis => x + (torusPolyhedralWindingReference basis r : TorusAmbientFlatChains basis)) ''
          range (torusIndicatorBoundaryInAmbientCompletion basis) := by
  let _ := torusAmbientPolyhedralFlatGroup basis
  let F (r : Fin 2 → Fin 2) (x : TorusAmbientFlatChains basis) :=
    x + (torusPolyhedralWindingReference basis r : TorusAmbientFlatChains basis)
  let J := torusPolyhedralBoundaryInAmbientCompletion basis
  have hEq : torusPolyhedralCyclesInAmbientCompletion basis = ⋃ r, F r '' range J := by
    ext x
    constructor
    · rintro ⟨z, hZ, rfl⟩
      obtain ⟨r, y, hY⟩ := exists_torusPolyhedralBoundary_add_windingReference z hZ
      refine mem_iUnion.mpr ⟨r, J y, mem_range_self y, ?_⟩
      change ((torusPolyhedralBoundaryInclusion basis y : TorusPolyhedralOneChainsModTwo basis) :
        TorusAmbientFlatChains basis) + (torusPolyhedralWindingReference basis r : TorusAmbientFlatChains basis) =
        (z : TorusAmbientFlatChains basis)
      rw [← Completion.coe_add, ← hY]
    · intro hx
      obtain ⟨r, _, ⟨y, rfl⟩, rfl⟩ := mem_iUnion.mp hx
      refine ⟨torusPolyhedralBoundaryInclusion basis y + torusPolyhedralWindingReference basis r, ?_, ?_⟩
      · change torusPolyhedralEndpointModTwo basis (_ + _) = 0
        simp [torusPolyhedralWindingReference]
      · exact Completion.coe_add _ _
  rw [hEq, closure_iUnion_of_finite]
  apply iUnion_congr
  intro r
  have hF : Isometry (F r) := isometry_add_right _
  rw [hF.isClosedEmbedding.closure_image_eq, ← range_torusIndicatorBoundaryInAmbientCompletion]

end MinMax.FlatTorus
