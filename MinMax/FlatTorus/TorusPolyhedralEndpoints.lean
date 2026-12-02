import MinMax.FlatTorus.TorusPolyhedralBoundaryProperties

/-! # The endpoint boundary of oriented polyhedral torus chains -/

namespace MinMax.FlatTorus

open MeasureTheory Set

variable {basis : LatticeBasis}

/-- Exact torus test forms determine the endpoints of each polyhedral segment chain. -/
noncomputable def torusPolyhedralEndpoint (basis : LatticeBasis) :
    torusPolyhedralOneChains basis →+ (Torus basis →₀ ℤ) := by
  let h (U : torusPolyhedralOneChains basis) :=
    (arcGeneratedMeasure_of_torusPolyhedralOneChain U).existsUnique_endpoint_chain
  refine ⟨⟨fun U => (h U).choose, ?_⟩, ?_⟩
  · symm
    apply (h 0).choose_spec.2 0
    intro ψ _
    change vectorMeasureOneFormEval 0 (testDerivative ψ) = _
    rw [map_zero, vectorMeasureOneFormEval_zero]
  · intro U V
    symm
    apply (h (U + V)).choose_spec.2
    intro ψ hψ
    let ω : ContinuousOneForm basis := ⟨testDerivative ψ, continuous_testDerivative hψ⟩
    change vectorMeasureOneFormEval (U.val + V.val) ω = _
    rw [vectorMeasureOneFormEval_add _ _ ω.continuous.measurable ω.norm_coe_le_norm, map_add]
    exact congrArg₂ (· + ·) ((h U).choose_spec.1 ψ hψ) ((h V).choose_spec.1 ψ hψ)

theorem torusPolyhedralEndpoint_spec (U : torusPolyhedralOneChains basis) :
    ∀ ψ : C(Torus basis, ℝ), ψ ∈ differentiableTestAlgebra basis →
      vectorMeasureOneFormEval U.val (testDerivative ψ) = endpointEval ψ (torusPolyhedralEndpoint basis U) :=
  (arcGeneratedMeasure_of_torusPolyhedralOneChain U).existsUnique_endpoint_chain.choose_spec.1

theorem torusPolyhedralEndpoint_eq_iff (U : torusPolyhedralOneChains basis) (d : Torus basis →₀ ℤ) :
    torusPolyhedralEndpoint basis U = d ↔
      ∀ ψ : C(Torus basis, ℝ), ψ ∈ differentiableTestAlgebra basis →
        vectorMeasureOneFormEval U.val (testDerivative ψ) = endpointEval ψ d := by
  constructor
  · rintro rfl
    exact torusPolyhedralEndpoint_spec U
  · intro h
    exact ((arcGeneratedMeasure_of_torusPolyhedralOneChain U).existsUnique_endpoint_chain.choose_spec.2 d h).symm

/-- The endpoint of a projected segment is its target minus its source. -/
theorem torusPolyhedralEndpoint_segment (a b : Plane) :
    torusPolyhedralEndpoint basis ⟨torusSegmentVectorMeasure basis a b, torusSegmentVectorMeasure_mem_oneChains a b⟩ =
      Finsupp.single (b : Torus basis) 1 - Finsupp.single (a : Torus basis) 1 := by
  apply (torusPolyhedralEndpoint_eq_iff _ _).mpr
  intro ψ hψ
  rw [map_sub, endpointEval_single, endpointEval_single, one_zsmul, one_zsmul]
  exact vectorMeasureOneFormEval_torusSegment_exact a b ψ hψ

@[simp] theorem torusPolyhedralEndpoint_boundary (a : torusPolyhedralDensities basis) :
    torusPolyhedralEndpoint basis (torusPolyhedralBoundary basis a) = 0 := by
  apply (torusPolyhedralEndpoint_eq_iff _ _).mpr
  intro ψ hψ
  rw [map_zero]
  exact (torusPolyhedralBoundary_zero_totalVector_and_exact_eval a).2 ψ hψ

/-- A finite endpoint chain has degree equal to the sum of its coefficients. -/
noncomputable def torusEndpointDegree (basis : LatticeBasis) : (Torus basis →₀ ℤ) →+ ℤ :=
  endpointEval fun _ => 1

@[simp] theorem torusEndpointDegree_single (q : Torus basis) (k : ℤ) :
    torusEndpointDegree basis (Finsupp.single q k) = k := by
  change endpointEval (fun _ : Torus basis => (1 : ℤ)) (Finsupp.single q k) = k
  simp

theorem torusEndpointDegree_polyhedralEndpoint (U : torusPolyhedralOneChains basis) :
    torusEndpointDegree basis (torusPolyhedralEndpoint basis U) = 0 := by
  let D := (torusEndpointDegree basis).comp (torusPolyhedralEndpoint basis)
  change D U = 0
  apply AddSubgroup.closure_induction (p := fun v hv => D ⟨v, hv⟩ = 0) ?_ ?_ ?_ ?_ U.property
  · rintro _ ⟨⟨a, b⟩, rfl⟩
    change torusEndpointDegree basis (torusPolyhedralEndpoint basis ⟨_, _⟩) = 0
    rw [torusPolyhedralEndpoint_segment, map_sub, torusEndpointDegree_single, torusEndpointDegree_single, sub_self]
  · exact D.map_zero
  · intro a b ha hb hA hB
    change D (⟨a, ha⟩ + ⟨b, hb⟩) = 0
    rw [map_add, hA, hB, add_zero]
  · intro a ha hA
    change D (-⟨a, ha⟩) = 0
    rw [map_neg, hA, neg_zero]

private noncomputable def endpointConnector (basis : LatticeBasis) (q : Torus basis) :
    torusPolyhedralOneChains basis := by
  let p := (QuotientAddGroup.mk_surjective (s := (lattice basis).toAddSubgroup) q).choose
  exact ⟨torusSegmentVectorMeasure basis 0 p, torusSegmentVectorMeasure_mem_oneChains 0 p⟩

private theorem torusPolyhedralEndpoint_connector (q : Torus basis) :
    torusPolyhedralEndpoint basis (endpointConnector basis q) = Finsupp.single q 1 - Finsupp.single 0 1 := by
  dsimp only [endpointConnector]
  rw [torusPolyhedralEndpoint_segment, (QuotientAddGroup.mk_surjective (s := (lattice basis).toAddSubgroup) q).choose_spec]
  rfl

/-- Every finite endpoint chain of degree zero is the boundary of an oriented segment chain. -/
theorem exists_torusPolyhedralOneChain_endpoint (d : Torus basis →₀ ℤ) (hd : torusEndpointDegree basis d = 0) :
    ∃ U : torusPolyhedralOneChains basis, torusPolyhedralEndpoint basis U = d := by
  let C := endpointEval (endpointConnector basis)
  let E := torusPolyhedralEndpoint basis
  let D := torusEndpointDegree basis
  let o : Torus basis →₀ ℤ := Finsupp.single 0 1
  let P : ℤ →+ (Torus basis →₀ ℤ) := endpointEval (fun _ : Torus basis => o) |>.comp (Finsupp.singleAddHom 0)
  have hP (k : ℤ) : P k = k • o := by
    change endpointEval (fun _ : Torus basis => o) (Finsupp.single 0 k) = _
    rw [endpointEval_single]
  have h := Finsupp.addHom_ext (f := E.comp C) (g := AddMonoidHom.id _ - P.comp D) (fun q k => by
    change E (C (Finsupp.single q k)) = Finsupp.single q k - P (D (Finsupp.single q k))
    rw [show C (Finsupp.single q k) = k • endpointConnector basis q from endpointEval_single _ _ _,
      map_zsmul, torusPolyhedralEndpoint_connector, torusEndpointDegree_single, hP, smul_sub]
    congr 1
    ext x
    by_cases hqx : x = q <;> simp [hqx])
  refine ⟨C d, ?_⟩
  have hD := DFunLike.congr_fun h d
  change E (C d) = d - P (D d) at hD
  rw [show D d = 0 from hd, map_zero, sub_zero] at hD
  exact hD

end MinMax.FlatTorus
