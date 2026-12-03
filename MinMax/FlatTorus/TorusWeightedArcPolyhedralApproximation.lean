import MinMax.FlatTorus.TorusEndpointPreservingArcApproximation

/-! # Mass bounds for polyhedral approximation of weighted arc families -/

namespace MinMax.FlatTorus

open Filter MeasureTheory Set Topology
open scoped ENNReal

variable {basis : LatticeBasis}

private theorem real_intCast_smul_vectorMeasure (k : ℤ) (U : VectorMeasure (Torus basis) Plane) :
    (k : ℝ) • U = k • U := by
  apply VectorMeasure.ext
  intro B _
  change (k : ℝ) • U B = k • U B
  exact Int.cast_smul_eq_zsmul ℝ k _

private theorem vectorMeasureOneFormEval_rectifiable_sum {J : Type*} (s : Finset J)
    (U : J → torusIntegerRectifiableOneMeasures basis) (ω : ContinuousOneForm basis) :
    vectorMeasureOneFormEval (∑ j ∈ s, U j).val ω =
      ∑ j ∈ s, vectorMeasureOneFormEval (U j).val ω := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty, AddSubgroup.coe_zero, vectorMeasureOneFormEval_zero]
  | insert j s hj ih =>
    rw [Finset.sum_insert hj, Finset.sum_insert hj]
    let V := ∑ j ∈ s, U j
    change vectorMeasureOneFormEval ((U j).val + V.val) ω = _
    rw [vectorMeasureOneFormEval_add _ _ ω.continuous.measurable ω.norm_coe_le_norm, ih]

private theorem vectorMeasureOneFormEval_rectifiable_weighted_sum {J : Type*} (s : Finset J)
    (U : J → torusIntegerRectifiableOneMeasures basis) (k : J → ℤ) (ω : ContinuousOneForm basis) :
    vectorMeasureOneFormEval (∑ j ∈ s, k j • U j).val ω =
      ∑ j ∈ s, (k j : ℝ) * vectorMeasureOneFormEval (U j).val ω := by
  rw [vectorMeasureOneFormEval_rectifiable_sum]
  apply Finset.sum_congr rfl
  intro j _
  change vectorMeasureOneFormEval (k j • (U j).val) ω = _
  rw [← real_intCast_smul_vectorMeasure, vectorMeasureOneFormEval_smul]

/-- Dyadic replacements of each arc preserve the weighted endpoints and
have masses bounded by the sum of weighted arc lengths. They converge to
the original weighted measure on smooth torus one-forms. -/
theorem exists_polyhedral_approximation_of_weighted_embeddedArcs
    {J : Type*} (s : Finset J) (γ : J → EmbeddedTorusArc basis) (k : J → ℤ) :
    let V (j : J) := torusPathVectorMeasure (γ j).initialLift (γ j).path (γ j).projects
    ∃ P : ℕ → torusPolyhedralOneChains basis,
      (∀ n, torusPolyhedralEndpoint basis (P n) =
        ∑ j ∈ s, k j • (Finsupp.single (γ j).target 1 - Finsupp.single (γ j).source 1)) ∧
      (∀ n, (P n).val.variation.real univ ≤ ∑ j ∈ s, |(k j : ℝ)| * (V j).variation.real univ) ∧
      ∀ ω : SmoothTorusOneForm basis,
        Tendsto (fun n => vectorMeasureOneFormEval (P n).val ω.val) atTop
          (𝓝 (vectorMeasureOneFormEval (∑ j ∈ s, k j • V j) ω.val)) := by
  intro V
  let Q (n : ℕ) (j : J) := torusDyadicArcChain (γ j).initialLift (γ j).path (γ j).projects n
  let P (n : ℕ) := ∑ j ∈ s, k j • Q n j
  refine ⟨P, ?_, ?_, ?_⟩
  · intro n
    change torusPolyhedralEndpoint basis (∑ j ∈ s, k j • Q n j) = _
    simp only [map_sum, map_zsmul, Q, endpoint_torusDyadicArcChain]
  · intro n
    have hMass (j : J) : (Q n j).val.variation univ ≤ (V j).variation univ := by
      rw [show (V j).variation univ = eVariationOn (γ j).path univ from
        variation_torusPathVectorMeasure_univ_eq_length_of_injOn (γ j).initialLift (γ j).path (γ j).projects
          (γ j).lipschitz (γ j).injective.injOn]
      exact variation_torusDyadicArcChain_univ_le_length (γ j).initialLift (γ j).path (γ j).projects n
    let D (j : J) := (k j : ℝ) • (Q n j).val
    have hRep : (P n).val = ∑ j ∈ s, D j := by
      change (torusPolyhedralOneChains basis).subtype (∑ j ∈ s, k j • Q n j) = _
      simp only [map_sum, map_zsmul, AddSubgroup.subtype_apply, D, real_intCast_smul_vectorMeasure]
    have hFinite (j : J) : (D j).variation univ ≠ ∞ := by
      let _ := (Q n j).property
      change (((k j : ℝ) • (Q n j).val).variation univ) ≠ ∞
      rw [VectorMeasure.variation_smul, Measure.smul_apply, Measure.nnreal_smul_coe_apply]
      exact ENNReal.mul_ne_top ENNReal.coe_ne_top (measure_ne_top _ _)
    have hBnd : (P n).val.variation univ ≤ ∑ j ∈ s, (D j).variation univ := by
      rw [hRep]
      simpa only [Measure.finsetSum_apply] using VectorMeasure.variation_finsetSum_le s D univ
    have hReal := ENNReal.toReal_mono (ENNReal.sum_ne_top.mpr fun j _ => hFinite j) hBnd
    rw [ENNReal.toReal_sum (fun j _ => hFinite j)] at hReal
    refine hReal.trans (Finset.sum_le_sum fun j _ => ?_)
    change (((k j : ℝ) • (Q n j).val).variation univ).toReal ≤ _
    rw [VectorMeasure.variation_smul, Measure.smul_apply, Measure.nnreal_smul_coe_apply,
      ENNReal.toReal_mul, ENNReal.coe_toReal, coe_nnnorm, Real.norm_eq_abs]
    have hFin : (V j).variation univ ≠ ∞ := by
      let _ := isFiniteMeasure_variation_torusPathVectorMeasure (γ j).initialLift (γ j).path (γ j).projects (γ j).lipschitz
      exact measure_ne_top _ _
    exact mul_le_mul_of_nonneg_left (ENNReal.toReal_mono hFin (hMass j)) (abs_nonneg _)
  · intro ω
    have hLimit (j : J) :
        Tendsto (fun n => vectorMeasureOneFormEval (Q n j).val ω.val) atTop
          (𝓝 (vectorMeasureOneFormEval (V j) ω.val)) := by
      choose u _ hBound hEval using fun n => exists_integral_torus_filling_of_arc_sub_dyadicPolygon
        (γ j).initialLift (γ j).path (γ j).projects (γ j).lipschitz n
      have hu : Tendsto u atTop (𝓝 0) :=
        squeeze_zero_norm hBound (tendsto_dyadicArcFillingBound_zero (γ j).lipConstant)
      have hWeak := ((areaDensityBoundary ω.val ω.property).continuous.tendsto 0).comp hu
      rw [map_zero] at hWeak
      have hEq (n : ℕ) : vectorMeasureOneFormEval (Q n j).val ω.val =
          vectorMeasureOneFormEval (V j) ω.val - areaDensityBoundary ω.val ω.property (u n) := by
        rw [hEval n ω]
        abel
      simp_rw [hEq]
      simpa only [sub_zero, Function.comp_apply] using tendsto_const_nhds.sub hWeak
    let R (j : J) : torusIntegerRectifiableOneMeasures basis :=
      ⟨V j, torusEmbeddedArcMeasures_le_integerRectifiable (AddSubgroup.subset_closure ⟨γ j, rfl⟩)⟩
    let Q' (n : ℕ) (j : J) : torusIntegerRectifiableOneMeasures basis :=
      ⟨(Q n j).val, torusPolyhedralOneChains_le_integerRectifiable (Q n j).property⟩
    have hRep (n : ℕ) : (P n).val = (∑ j ∈ s, k j • Q' n j).val := by
      change (torusPolyhedralOneChains basis).subtype (∑ j ∈ s, k j • Q n j) =
        (torusIntegerRectifiableOneMeasures basis).subtype (∑ j ∈ s, k j • Q' n j)
      simp only [map_sum, map_zsmul, AddSubgroup.subtype_apply, Q']
    have hR : (∑ j ∈ s, k j • V j) = (∑ j ∈ s, k j • R j).val := by
      change _ = (torusIntegerRectifiableOneMeasures basis).subtype (∑ j ∈ s, k j • R j)
      simp only [map_sum, map_zsmul, AddSubgroup.subtype_apply, R]
    simp_rw [hRep, hR, vectorMeasureOneFormEval_rectifiable_weighted_sum]
    exact tendsto_finsetSum s fun j _ => (hLimit j).const_mul (k j : ℝ)

end MinMax.FlatTorus
