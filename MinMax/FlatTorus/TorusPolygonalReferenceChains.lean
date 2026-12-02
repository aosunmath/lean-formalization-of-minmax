import MinMax.FlatTorus.TorusPolyhedralEvenWinding

/-! # Polyhedral chains for polygonal loops and lattice references -/

namespace MinMax.FlatTorus

open MeasureTheory Set

variable {basis : LatticeBasis}

namespace TorusPolygonalLoop

/-- The oriented polyhedral chain carried by a projected polygonal loop. -/
noncomputable def oneChain (P : TorusPolygonalLoop basis) : torusPolyhedralOneChains basis :=
  ∑ i ∈ Finset.range P.edges, torusPolyhedralSegment basis (P.vertex i) (P.vertex (i + 1))

theorem oneChain_val (P : TorusPolygonalLoop basis) : P.oneChain.val = P.vectorMeasure :=
  map_sum (torusPolyhedralOneChains basis).subtype
    (fun i => torusPolyhedralSegment basis (P.vertex i) (P.vertex (i + 1))) (Finset.range P.edges)

theorem endpoint_oneChain (P : TorusPolygonalLoop basis) : torusPolyhedralEndpoint basis P.oneChain = 0 := by
  let f (i : ℕ) : Torus basis →₀ ℤ := Finsupp.single (P.vertex i : Torus basis) 1
  unfold oneChain
  rw [map_sum]
  have h (i : ℕ) : torusPolyhedralEndpoint basis (torusPolyhedralSegment basis (P.vertex i) (P.vertex (i + 1))) =
      f (i + 1) - f i := torusPolyhedralEndpoint_segment _ _
  simp only [h]
  rw [Finset.sum_range_sub]
  have he : (P.vertex P.edges : Torus basis) = (P.vertex 0 : Torus basis) :=
    QuotientAddGroup.eq_iff_sub_mem.mpr P.winding_mem_lattice
  change Finsupp.single (P.vertex P.edges : Torus basis) 1 - Finsupp.single (P.vertex 0 : Torus basis) 1 = 0
  rw [he, sub_self]

theorem totalVector_oneChain (P : TorusPolygonalLoop basis) : P.oneChain.val univ = P.winding := by
  let V : torusPolyhedralOneChains basis →+ Plane := ⟨⟨fun U => U.val univ, rfl⟩, fun _ _ => rfl⟩
  change V P.oneChain = _
  unfold oneChain
  rw [map_sum]
  have h (i : ℕ) : V (torusPolyhedralSegment basis (P.vertex i) (P.vertex (i + 1))) =
      P.vertex (i + 1) - P.vertex i := torusSegmentVectorMeasure_univ _ _
  simp only [h, Finset.sum_range_sub, winding]

end TorusPolygonalLoop

private noncomputable def integerCoordinate (z : lattice basis) (i : Fin 2) : ℤ :=
  (basis.restrictScalars ℤ).repr z i

private theorem integerCoordinate_cast (z : lattice basis) (i : Fin 2) :
    (integerCoordinate z i : ℝ) = basis.repr (z : Plane) i :=
  basis.restrictScalars_repr_apply ℤ z i

/-- The integral linear combination of the two basis segment loops. -/
noncomputable def torusPolyhedralLatticeReference (basis : LatticeBasis) :
    lattice basis →+ torusPolyhedralOneChains basis where
  toFun z := ∑ i : Fin 2, integerCoordinate z i • torusPolyhedralSegment basis 0 (basis i)
  map_zero' := by
    have h : ∀ i, integerCoordinate (0 : lattice basis) i = 0 := by
      intro i
      exact congrArg (fun f : Fin 2 →₀ ℤ => f i) ((basis.restrictScalars ℤ).repr.map_zero)
    simp only [h, zero_zsmul, Finset.sum_const_zero]
  map_add' u v := by
    have hi (i : Fin 2) : integerCoordinate (u + v) i = integerCoordinate u i + integerCoordinate v i := by
      exact congrArg (fun w : Fin 2 →₀ ℤ => w i) ((basis.restrictScalars ℤ).repr.map_add u v)
    simp only [hi, add_zsmul, Finset.sum_add_distrib]

@[simp] theorem torusPolyhedralEndpoint_latticeReference (z : lattice basis) :
    torusPolyhedralEndpoint basis (torusPolyhedralLatticeReference basis z) = 0 := by
  change torusPolyhedralEndpoint basis (∑ i : Fin 2, integerCoordinate z i • torusPolyhedralSegment basis 0 (basis i)) = 0
  rw [map_sum]
  apply Finset.sum_eq_zero
  intro i _
  rw [map_zsmul]
  have hz : torusPolyhedralEndpoint basis (torusPolyhedralSegment basis 0 (basis i)) = 0 :=
    torusPolyhedralEndpoint_latticeSegment (latticeBasisVector basis i)
  rw [hz, smul_zero]

theorem totalVector_torusPolyhedralLatticeReference (z : lattice basis) :
    (torusPolyhedralLatticeReference basis z).val univ = (z : Plane) := by
  let V : torusPolyhedralOneChains basis →+ Plane := ⟨⟨fun U => U.val univ, rfl⟩, fun _ _ => rfl⟩
  change V (∑ i : Fin 2, integerCoordinate z i • torusPolyhedralSegment basis 0 (basis i)) = _
  rw [map_sum]
  have h (i : Fin 2) : V (integerCoordinate z i • torusPolyhedralSegment basis 0 (basis i)) =
      basis.repr (z : Plane) i • basis i := by
    rw [map_zsmul, ← Int.cast_smul_eq_zsmul ℝ, integerCoordinate_cast]
    change _ • (torusSegmentVectorMeasure basis 0 (basis i)) univ = _
    rw [torusSegmentVectorMeasure_univ, sub_zero]
  simp only [h, basis.sum_repr]

theorem eval_torusPolyhedralLatticeReference (z : lattice basis) (ω : ContinuousOneForm basis) :
    vectorMeasureOneFormEval (torusPolyhedralLatticeReference basis z).val ω = latticeReferenceEval (z : Plane) ω := by
  let S (i : Fin 2) := torusPolyhedralSegment basis 0 (basis i)
  let V : torusPolyhedralOneChains basis →+ ℝ :=
    { toFun := fun U => vectorMeasureOneFormEval U.val ω
      map_zero' := vectorMeasureOneFormEval_zero _
      map_add' U W := vectorMeasureOneFormEval_add U.val W.val ω.continuous.measurable ω.norm_coe_le_norm }
  change V (∑ i : Fin 2, integerCoordinate z i • S i) = _
  rw [map_sum]
  have h (i : Fin 2) : V (integerCoordinate z i • S i) =
      basis.repr (z : Plane) i * translatedReferenceLoopEval 0 (basis i) ω := by
    rw [map_zsmul, zsmul_eq_mul, integerCoordinate_cast]
    change _ * vectorMeasureOneFormEval (torusSegmentVectorMeasure basis 0 (basis i)) ω = _
    rw [vectorMeasureOneFormEval_torusSegment]
    simp only [torusSegmentEval, planeSegmentEval, translatedReferenceLoopEval, sub_zero]
  simp only [h, Fin.sum_univ_two, latticeReferenceEval]

end MinMax.FlatTorus
