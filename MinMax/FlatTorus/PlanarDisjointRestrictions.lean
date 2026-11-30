import MinMax.FlatTorus.PlanarSplicePerimeter
import MinMax.FlatTorus.SpliceParity
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# Boundary measures for finite disjoint restrictions

Restricting a density to a finite disjoint union adds the boundaries of
its restrictions to the individual regions.
-/

namespace MinMax.FlatTorus

open MeasureTheory Set

private theorem integral_densitySplice_zero_eq_setIntegral
    (u : Lp ℝ 1 (volume : Measure Plane)) (S : Set Plane) (hS : MeasurableSet S)
    (d : Plane → ℝ) :
    (∫ x, densitySplice S hS 0 u x * d x) = ∫ x in S, u x * d x := by
  rw [← integral_indicator hS]
  apply integral_congr_ae
  filter_upwards [ae_densitySplice_zero_eq_indicator S hS u] with x hx
  rw [hx]
  by_cases h : x ∈ S <;> simp [h]

private theorem finiteVariation_finsetSum {ι : Type*} (s : Finset ι)
    (U : ι → VectorMeasure Plane Plane) (hFin : ∀ i ∈ s, IsFiniteMeasure (U i).variation) :
    IsFiniteMeasure (∑ i ∈ s, U i).variation := by
  classical
  induction s using Finset.induction_on with
  | empty =>
      rw [Finset.sum_empty, VectorMeasure.variation_zero]
      infer_instance
  | insert i s hi ih =>
      rw [Finset.sum_insert hi]
      let _ := hFin i (Finset.mem_insert_self i s)
      let _ := ih fun j hj => hFin j (Finset.mem_insert_of_mem hj)
      exact isFiniteMeasure_of_le _ VectorMeasure.variation_add_le

private theorem vectorMeasureOneFormEval_finsetSum {ι : Type*} (s : Finset ι)
    (U : ι → VectorMeasure Plane Plane) (hFin : ∀ i ∈ s, IsFiniteMeasure (U i).variation)
    {ω : Plane → Plane →L[ℝ] ℝ} (hω : Measurable ω) {C : ℝ} (hC : ∀ x, ‖ω x‖ ≤ C) :
    vectorMeasureOneFormEval (∑ i ∈ s, U i) ω = ∑ i ∈ s, vectorMeasureOneFormEval (U i) ω := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty, vectorMeasureOneFormEval_zero]
  | insert i s hi ih =>
      let _ := hFin i (Finset.mem_insert_self i s)
      have hTail (j : ι) (hj : j ∈ s) : IsFiniteMeasure (U j).variation :=
        hFin j (Finset.mem_insert_of_mem hj)
      let _ := finiteVariation_finsetSum s U hTail
      rw [Finset.sum_insert hi, Finset.sum_insert hi,
        vectorMeasureOneFormEval_add _ _ hω hC, ih hTail]

/-- On a finite disjoint union, the restricted density has the sum of the
boundary measures of the separate restrictions. Its variation is bounded
by the sum of their variations. -/
theorem exists_planarBoundary_of_disjoint_restrictions {ι : Type*} (s : Finset ι)
    (A : ι → Set Plane) (hA : ∀ i, MeasurableSet (A i))
    (hDisj : (s : Set ι).PairwiseDisjoint A)
    (u : Lp ℝ 1 (volume : Measure Plane)) (U : ι → VectorMeasure Plane Plane)
    (hFin : ∀ i ∈ s, IsFiniteMeasure (U i).variation)
    (hU : ∀ i ∈ s, HasPlanarDensityBoundary (densitySplice (A i) (hA i) 0 u) (U i)) :
    ∃ V : VectorMeasure Plane Plane, IsFiniteMeasure V.variation ∧
      HasPlanarDensityBoundary
        (densitySplice (⋃ i ∈ s, A i) (s.measurableSet_biUnion fun i _ => hA i) 0 u) V ∧
      V.variation ≤ ∑ i ∈ s, (U i).variation := by
  let V := ∑ i ∈ s, U i
  refine ⟨V, finiteVariation_finsetSum s U hFin, ?_, VectorMeasure.variation_finsetSum_le s U⟩
  intro ω hω hωS
  let d := planarExteriorDerivativeCoefficient ω
  have hD := continuous_planarExteriorDerivativeCoefficient hω
  have hDS := hasCompactSupport_planarExteriorDerivativeCoefficient hωS
  obtain ⟨M, hM⟩ := hDS.exists_bound_of_continuous hD
  have hInt : Integrable (fun x => u x * d x) volume :=
    (L1.integrable_coeFn u).mul_bdd hD.aestronglyMeasurable (Filter.Eventually.of_forall hM)
  obtain ⟨C, hC⟩ := hωS.exists_bound_of_continuous hω.continuous
  rw [integral_densitySplice_zero_eq_setIntegral,
    integral_biUnion_finset s (fun i _ => hA i) hDisj (fun _ _ => hInt.integrableOn)]
  change (∑ i ∈ s, ∫ x in A i, u x * d x) = vectorMeasureOneFormEval (∑ i ∈ s, U i) ω
  rw [vectorMeasureOneFormEval_finsetSum s U hFin hω.continuous.measurable hC]
  apply Finset.sum_congr rfl
  intro i hi
  rw [← integral_densitySplice_zero_eq_setIntegral u (A i) (hA i)]
  exact hU i hi ω hω hωS

end MinMax.FlatTorus
