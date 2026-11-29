import MinMax.FlatTorus.AffineDensityRepresentatives
import MinMax.FlatTorus.TorusVectorMeasureMass

/-!
# Boundary measures of affine-invariant fillings

The boundary of an affine-invariant area indicator pushes forward with the
orientation sign of the affine symmetry. Its variation is invariant.
-/

namespace MinMax.FlatTorus.AffineTorusAction

open Filter MeasureTheory Set
open scoped ENNReal

variable {G : Type*} [Group G] {basis : LatticeBasis} (A : AffineTorusAction G basis)

/-- The boundary of an invariant indicator transforms by the determinant. -/
theorem pushVectorMeasure_eq_det_smul_of_invariant_indicatorBoundary (g : G)
    (f : IndicatorFilling (latticeArea basis))
    (hf : ∀ᵐ x ∂latticeArea basis, f.val (A.smulHomeomorph g⁻¹ x) = f.val x)
    (U : VectorMeasure (Torus basis) Plane) [IsFiniteMeasure U.variation]
    (hU : ∀ ω : SmoothTorusOneForm basis, areaDensityBoundary ω.val ω.property f.val =
      vectorMeasureOneFormEval U ω.val) :
    A.pushVectorMeasure g U = LinearMap.det (A.linear g).toLinearMap • U := by
  let δ := LinearMap.det (A.linear g).toLinearMap
  have hδ : δ * δ = 1 := by
    rcases det_isometry_eq_one_or_neg_one (A.linear g) with h | h
    · change LinearMap.det (A.linear g).toLinearMap * LinearMap.det (A.linear g).toLinearMap = 1
      rw [h, one_mul]
    · change LinearMap.det (A.linear g).toLinearMap * LinearMap.det (A.linear g).toLinearMap = 1
      rw [h]
      norm_num
  have hfTrans : A.transportDensity g 1 f.val = f.val := by
    apply Lp.ext
    filter_upwards [A.ae_transportDensity g 1 f.val, hf] with x hx he
    rw [hx, he, one_mul]
  let V := A.pushVectorMeasure g U
  let W := δ • U
  let : IsFiniteMeasure V.variation := A.finiteVariation_pushVectorMeasure g U
  let : IsFiniteMeasure W.variation := by
    change IsFiniteMeasure (δ • U).variation
    rw [VectorMeasure.variation_smul]
    infer_instance
  let : IsFiniteMeasure (V - W).variation :=
    isFiniteMeasure_of_le (V.variation + W.variation) VectorMeasure.variation_sub_le
  have he (ω : SmoothTorusOneForm basis) : vectorMeasureOneFormEval V ω.val =
      vectorMeasureOneFormEval W ω.val := by
    have h := A.transportDensity_boundary g 1 f.val ω
    rw [hfTrans, one_mul, hU ω, hU (A.pullbackSmoothOneForm g ω)] at h
    change vectorMeasureOneFormEval U ω.val = δ * vectorMeasureOneFormEval U (A.pullbackOneForm g ω.val) at h
    change vectorMeasureOneFormEval (A.pushVectorMeasure g U) ω.val = vectorMeasureOneFormEval (δ • U) ω.val
    rw [A.vectorMeasureOneFormEval_pushVectorMeasure, vectorMeasureOneFormEval_smul, h, ← mul_assoc, hδ, one_mul]
  have hMass : (V - W).variation.real univ ≤ 0 := by
    apply torusVectorMeasure_variation_le_of_smooth_tests
    intro ω hω _
    rw [vectorMeasureOneFormEval_sub, he ⟨ω, hω⟩, sub_self, abs_zero]
  have hZero : (V - W).variation univ = 0 :=
    (measureReal_eq_zero_iff (measure_ne_top _ _)).mp (le_antisymm hMass ENNReal.toReal_nonneg)
  exact sub_eq_zero.mp (VectorMeasure.variation_eq_zero.mp (Measure.measure_univ_eq_zero.mp hZero))

/-- The mass measure of the boundary of an invariant filling is invariant. -/
theorem map_variation_eq_of_invariant_indicatorBoundary (g : G)
    (f : IndicatorFilling (latticeArea basis))
    (hf : ∀ᵐ x ∂latticeArea basis, f.val (A.smulHomeomorph g⁻¹ x) = f.val x)
    (U : VectorMeasure (Torus basis) Plane) [IsFiniteMeasure U.variation]
    (hU : ∀ ω : SmoothTorusOneForm basis, areaDensityBoundary ω.val ω.property f.val =
      vectorMeasureOneFormEval U ω.val) :
    U.variation.map (A.smulHomeomorph g) = U.variation := by
  rw [← A.variation_pushVectorMeasure g U, A.pushVectorMeasure_eq_det_smul_of_invariant_indicatorBoundary g f hf U hU]
  rw [VectorMeasure.variation_smul]
  rcases det_isometry_eq_one_or_neg_one (A.linear g) with h | h <;> simp [h]

end MinMax.FlatTorus.AffineTorusAction
