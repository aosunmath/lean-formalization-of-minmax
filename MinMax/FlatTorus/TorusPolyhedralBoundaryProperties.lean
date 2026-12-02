import MinMax.FlatTorus.TorusPolyhedralSubdivisions
import MinMax.FlatTorus.TorusArcCycleDensity

/-! # Endpoint and winding conditions for oriented polyhedral boundaries -/

namespace MinMax.FlatTorus

open MeasureTheory Set

variable {basis : LatticeBasis}

/-- The oriented boundary of a projected triangle is its three oriented edges. -/
theorem boundary_triangle_eq_segment_sum (a b c : Plane) :
    (torusPolyhedralBoundary basis ⟨torusTriangleDensity basis a b c, torusTriangleDensity_mem_polyhedral a b c⟩).val =
      torusSegmentVectorMeasure basis a b + torusSegmentVectorMeasure basis b c - torusSegmentVectorMeasure basis a c := by
  let t : torusPolyhedralDensities basis := ⟨_, torusTriangleDensity_mem_polyhedral a b c⟩
  let A : torusPolyhedralOneChains basis := ⟨_, torusSegmentVectorMeasure_mem_oneChains a b⟩
  let B : torusPolyhedralOneChains basis := ⟨_, torusSegmentVectorMeasure_mem_oneChains b c⟩
  let C : torusPolyhedralOneChains basis := ⟨_, torusSegmentVectorMeasure_mem_oneChains a c⟩
  change (torusPolyhedralBoundary basis t).val = (A + B - C).val
  apply congrArg Subtype.val
  apply (existsUnique_torusPolyhedralBoundary t).unique (torusPolyhedralBoundary_apply t)
  intro ω
  change areaDensityBoundary ω.val ω.property (torusTriangleDensity basis a b c) =
    vectorMeasureOneFormEval ((A + B).val - C.val) ω.val
  rw [areaDensityBoundary_torusTriangleDensity, vectorMeasureOneFormEval_sub]
  change _ = vectorMeasureOneFormEval (A.val + B.val) ω.val - vectorMeasureOneFormEval C.val ω.val
  rw [vectorMeasureOneFormEval_add _ _ ω.val.continuous.measurable ω.val.norm_coe_le_norm]
  simp only [A, B, C, vectorMeasureOneFormEval_torusSegment]

private noncomputable def totalVector (basis : LatticeBasis) : torusPolyhedralOneChains basis →+ Plane where
  toFun U := U.val univ
  map_zero' := rfl
  map_add' _ _ := rfl

private noncomputable def exactFormEval (ψ : C(Torus basis, ℝ)) (hψ : ψ ∈ differentiableTestAlgebra basis) :
    torusPolyhedralOneChains basis →+ ℝ where
  toFun U := vectorMeasureOneFormEval U.val (testDerivative ψ)
  map_zero' := vectorMeasureOneFormEval_zero _
  map_add' U V := by
    let ω : ContinuousOneForm basis := ⟨testDerivative ψ, continuous_testDerivative hψ⟩
    exact vectorMeasureOneFormEval_add U.val V.val ω.continuous.measurable ω.norm_coe_le_norm

/-- An oriented polyhedral boundary has zero total vector and vanishes
on the differentials of all continuously differentiable periodic tests. -/
theorem torusPolyhedralBoundary_zero_totalVector_and_exact_eval (u : torusPolyhedralDensities basis) :
    (torusPolyhedralBoundary basis u).val univ = 0 ∧
      ∀ ψ : C(Torus basis, ℝ), ψ ∈ differentiableTestAlgebra basis →
        vectorMeasureOneFormEval (torusPolyhedralBoundary basis u).val (testDerivative ψ) = 0 := by
  change totalVector basis (torusPolyhedralBoundary basis u) = 0 ∧
    ∀ (ψ : C(Torus basis, ℝ)) (hψ : ψ ∈ differentiableTestAlgebra basis),
      exactFormEval ψ hψ (torusPolyhedralBoundary basis u) = 0
  apply AddSubgroup.closure_induction (p := fun v hv =>
    totalVector basis (torusPolyhedralBoundary basis ⟨v, hv⟩) = 0 ∧
      ∀ (ψ : C(Torus basis, ℝ)) (hψ : ψ ∈ differentiableTestAlgebra basis),
        exactFormEval ψ hψ (torusPolyhedralBoundary basis ⟨v, hv⟩) = 0) ?_ ?_ ?_ ?_ u.property
  · rintro _ ⟨⟨a, b, c⟩, rfl⟩
    refine ⟨?_, fun ψ hψ => ?_⟩
    · change (torusPolyhedralBoundary basis ⟨torusTriangleDensity basis a b c, _⟩).val univ = 0
      rw [boundary_triangle_eq_segment_sum]
      simp only [sub_apply, add_apply, torusSegmentVectorMeasure_univ]
      abel
    · let ω : ContinuousOneForm basis := ⟨testDerivative ψ, continuous_testDerivative hψ⟩
      change vectorMeasureOneFormEval (torusPolyhedralBoundary basis ⟨_, _⟩).val ω = _
      rw [boundary_triangle_eq_segment_sum]
      let _ : IsFiniteMeasure
          (torusSegmentVectorMeasure basis a b + torusSegmentVectorMeasure basis b c).variation :=
        isFiniteMeasure_of_le _ VectorMeasure.variation_add_le
      rw [vectorMeasureOneFormEval_sub, vectorMeasureOneFormEval_add _ _ ω.continuous.measurable ω.norm_coe_le_norm]
      change vectorMeasureOneFormEval (torusSegmentVectorMeasure basis a b) (testDerivative ψ) +
        vectorMeasureOneFormEval (torusSegmentVectorMeasure basis b c) (testDerivative ψ) -
        vectorMeasureOneFormEval (torusSegmentVectorMeasure basis a c) (testDerivative ψ) = 0
      rw [vectorMeasureOneFormEval_torusSegment_exact _ _ ψ hψ,
        vectorMeasureOneFormEval_torusSegment_exact _ _ ψ hψ,
        vectorMeasureOneFormEval_torusSegment_exact _ _ ψ hψ]
      ring
  · exact ⟨by change totalVector basis (torusPolyhedralBoundary basis 0) = 0; simp,
      fun ψ hψ => by change exactFormEval ψ hψ (torusPolyhedralBoundary basis 0) = 0; simp⟩
  · intro a b ha hb hA hB
    let A : torusPolyhedralDensities basis := ⟨a, ha⟩
    let B : torusPolyhedralDensities basis := ⟨b, hb⟩
    refine ⟨?_, fun ψ hψ => ?_⟩
    · change totalVector basis (torusPolyhedralBoundary basis (A + B)) = 0
      rw [map_add, map_add, hA.1, hB.1, add_zero]
    · change exactFormEval ψ hψ (torusPolyhedralBoundary basis (A + B)) = 0
      rw [map_add, map_add, hA.2 ψ hψ, hB.2 ψ hψ, add_zero]
  · intro a ha hA
    let A : torusPolyhedralDensities basis := ⟨a, ha⟩
    refine ⟨?_, fun ψ hψ => ?_⟩
    · change totalVector basis (torusPolyhedralBoundary basis (-A)) = 0
      rw [map_neg, map_neg, hA.1, neg_zero]
    · change exactFormEval ψ hψ (torusPolyhedralBoundary basis (-A)) = 0
      rw [map_neg, map_neg, hA.2 ψ hψ, neg_zero]

/-- Every oriented polyhedral straight-segment measure is generated by
simple Lipschitz arcs, using subdivision below the systole. -/
theorem arcGeneratedMeasure_of_torusPolyhedralOneChain (U : torusPolyhedralOneChains basis) :
    ArcGeneratedMeasure (univ : Set (Torus basis)) U.val := by
  apply AddSubgroup.closure_induction (p := fun v _ => ArcGeneratedMeasure univ v) ?_ ?_ ?_ ?_ U.property
  · rintro _ ⟨⟨a, b⟩, rfl⟩
    obtain ⟨n, hn, hshort⟩ := exists_torusSegmentSubdivision_short (basis := basis) a b
    change ArcGeneratedMeasure univ (torusSegmentVectorMeasure basis a b)
    rw [torusSegmentVectorMeasure_eq_sum_subdivision a b hn]
    let x := torusSegmentSubdivisionVertex a b n
    have hArc (j : ℕ) : ArcGeneratedMeasure (univ : Set (Torus basis))
        (torusSegmentVectorMeasure basis (x j) (x (j + 1))) := by
      by_cases h : x j = x (j + 1)
      · rw [h, torusSegmentVectorMeasure_self]
        exact .zero
      · exact .arc (x j) rfl (lipschitzWith_torusSegmentPath _ _)
          (injective_torusSegmentPath_of_length_lt_systole _ _ h (hshort j)).injOn (subset_univ _)
    have hSum (s : Finset ℕ) : ArcGeneratedMeasure (univ : Set (Torus basis))
        (∑ j ∈ s, torusSegmentVectorMeasure basis (x j) (x (j + 1))) := by
      classical
      induction s using Finset.induction_on with
      | empty => simpa only [Finset.sum_empty] using (ArcGeneratedMeasure.zero (H := (univ : Set (Torus basis))))
      | insert j s hj ih =>
        rw [Finset.sum_insert hj]
        exact .add (hArc j) ih
    exact hSum _
  · exact .zero
  · exact fun _ _ _ _ => ArcGeneratedMeasure.add
  · exact fun _ _ => ArcGeneratedMeasure.neg

end MinMax.FlatTorus
