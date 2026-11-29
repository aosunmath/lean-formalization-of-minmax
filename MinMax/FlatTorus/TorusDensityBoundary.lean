import MinMax.FlatTorus.TorusAreaTrace
import MinMax.FlatTorus.TorusVectorMeasureMass

/-!
# Vector-measure boundaries of integrable torus densities

Two finite directional variations suffice to extend the boundary
functional to continuous one-forms. Signed Riesz representation
gives its two coordinate measures.
-/

namespace MinMax.FlatTorus

open Filter MeasureTheory Set Topology
open scoped InnerProductSpace

variable {basis : LatticeBasis}

private theorem integrable_mul_testDerivative (u : Lp ℝ 1 (latticeProbability basis))
    (ψ : differentiableTestAlgebra basis) (v : Plane) :
    Integrable (fun x => u x * testDerivative ψ.val x v) (latticeProbability basis) := by
  have hC : Continuous (fun x => testDerivative ψ.val x v) :=
    (continuous_testDerivative ψ.property).clm_apply continuous_const
  let d : C(Torus basis, ℝ) := ⟨_, hC⟩
  exact (L1.integrable_coeFn u).mul_bdd hC.aestronglyMeasurable (Eventually.of_forall d.norm_coe_le_norm)

private noncomputable def densityDirectionalAction (u : Lp ℝ 1 (latticeProbability basis))
    (v : Plane) : differentiableTestAlgebra basis →ₗ[ℝ] ℝ where
  toFun ψ := ∫ x, u x * testDerivative ψ.val x v ∂latticeProbability basis
  map_add' ψ φ := by
    simp only [Subalgebra.coe_add, ContinuousMap.coe_add, testDerivative_add ψ.property φ.property, add_apply, mul_add]
    exact integral_add (integrable_mul_testDerivative u ψ v) (integrable_mul_testDerivative u φ v)
  map_smul' r ψ := by
    simp only [Subalgebra.coe_smul, ContinuousMap.coe_smul, testDerivative_smul ψ.property,
      smul_apply, smul_eq_mul, mul_left_comm (u _)]
    exact integral_const_mul r _

private theorem exists_signedMeasure_of_torusDirectionalVariation
    (u : Lp ℝ 1 (latticeProbability basis)) (v : Plane) {B : ℝ}
    (hV : TorusDirectionalVariationBound u v B) :
    ∃ m : SignedMeasure (Torus basis), ∀ ψ : differentiableTestAlgebra basis,
      (∫ᵛ x, ψ.val x ∂<•m) = densityDirectionalAction u v ψ := by
  let raw := densityDirectionalAction u v
  let L := raw.mkContinuous B fun ψ => hV ψ.val ψ.property
  obtain ⟨Λ, hΛ, _⟩ := exists_extension_norm_eq (differentiableTestAlgebra basis).toSubmodule L
  refine ⟨signedRiesz Λ, fun ψ => ?_⟩
  rw [integral_signedRiesz]
  exact hΛ ψ

private theorem curl_eq_coordinate_torusDerivatives (ω : ContinuousOneForm basis) (x : Torus basis)
    (hω : ContDiff ℝ 1 (fun p : Plane => ω (p : Torus basis))) :
    exteriorDerivativeCoefficient ω x =
      testDerivative (formComponent 0 ω) x (-coordinateVector 1) +
        testDerivative (formComponent 1 ω) x (coordinateVector 0) := by
  rw [exteriorDerivativeCoefficient, map_neg, testDerivative_formComponent 0 ω hω,
    testDerivative_formComponent 1 ω hω]
  ring

set_option maxHeartbeats 950000 in
/-- Bounded variation in two coordinate directions gives a finite
vector measure representing the distributional boundary. -/
theorem exists_torusDensityBoundary_of_directionalVariation (u : Lp ℝ 1 (latticeProbability basis))
    (B : Fin 2 → ℝ)
    (hV : ∀ i, TorusDirectionalVariationBound u (![-coordinateVector 1, coordinateVector 0] i) (B i)) :
    ∃ U : VectorMeasure (Torus basis) Plane, IsFiniteMeasure U.variation ∧
      ∀ ω : SmoothTorusOneForm basis, densityBoundaryTrace basis u ω = vectorMeasureOneFormEval U ω.val := by
  let d : Fin 2 → Plane := ![-coordinateVector 1, coordinateVector 0]
  choose m hm using fun i : Fin 2 => exists_signedMeasure_of_torusDirectionalVariation u (d i) (hV i)
  let ν := (m 0).variation + (m 1).variation
  let : ∀ i, IsFiniteMeasure (m i).variation := fun i => by
    rw [← SignedMeasure.totalVariation_eq_variation]
    infer_instance
  let : IsFiniteMeasure ν := inferInstanceAs (IsFiniteMeasure ((m 0).variation + (m 1).variation))
  let g (x : Torus basis) : Plane := WithLp.toLp 2 fun i => (m i).rnDeriv ν x
  have hg : Measurable g := (PiLp.continuous_toLp 2 (fun _ : Fin 2 => ℝ)).measurable.comp
    (Measurable.of_eval fun i => SignedMeasure.measurable_rnDeriv (m i) ν)
  have hgi : Integrable g ν := Integrable.of_eval_piLp fun i => SignedMeasure.integrable_rnDeriv (m i) ν
  have hmDensity (i : Fin 2) : ν.withDensityᵥ (fun x => g x i) = m i := by
    apply SignedMeasure.withDensityᵥ_rnDeriv_eq
    rw [SignedMeasure.absolutelyContinuous_ennreal_iff, SignedMeasure.totalVariation_eq_variation,
      VectorMeasure.ennrealToMeasure_toENNRealVectorMeasure]
    apply Measure.absolutelyContinuous_of_le
    fin_cases i
    · exact Measure.le_add_right le_rfl
    · exact Measure.le_add_left le_rfl
  let U := ν.withDensityᵥ g
  have hU : IsFiniteMeasure U.variation := by
    change IsFiniteMeasure (ν.withDensityᵥ g).variation
    rw [Measure.variation_withDensityᵥ hgi]
    exact isFiniteMeasure_withDensity (hasFiniteIntegral_iff_enorm.mp hgi.2).ne
  refine ⟨U, hU, fun ⟨ω, hω⟩ => ?_⟩
  let ψ (i : Fin 2) : differentiableTestAlgebra basis := ⟨formComponent i ω,
    (ContinuousLinearMap.apply ℝ ℝ (coordinateVector i)).contDiff.comp hω⟩
  have hComp (i : Fin 2) :
      (∫ x, (ψ i).val x * g x i ∂ν) = ∫ x, u x * testDerivative (ψ i).val x (d i) ∂latticeProbability basis := by
    calc
      _ = ∫ᵛ x, (ψ i).val x ∂<•m i := by
        rw [← hmDensity i]
        exact (LatticePolygon.integral_signedDensity_of_bounded_measurable (hgi.eval_piLp i)
          ((PiLp.continuous_apply 2 _ i).measurable.comp hg) (ψ i).val.continuous.measurable
          (ψ i).val.norm_coe_le_norm).symm
      _ = _ := hm i (ψ i)
  have hInt (i : Fin 2) : Integrable (fun p => (ψ i).val p * g p i) ν :=
    (hgi.eval_piLp i).bdd_mul (ψ i).val.continuous.aestronglyMeasurable
      (Eventually.of_forall (ψ i).val.norm_coe_le_norm)
  rw [vectorMeasureOneFormEval_eq_integral_of_density hg hgi (show ν.withDensityᵥ g = U from rfl)
    ω.continuous.measurable ω.norm_coe_le_norm]
  change (∫ x, u x * exteriorDerivativeCoefficient ω x ∂latticeProbability basis) = _
  calc
    _ = (∫ x, u x * testDerivative (ψ 0).val x (d 0) ∂latticeProbability basis) +
        ∫ x, u x * testDerivative (ψ 1).val x (d 1) ∂latticeProbability basis := by
      simp_rw [curl_eq_coordinate_torusDerivatives ω _ hω, mul_add]
      exact integral_add (integrable_mul_testDerivative u (ψ 0) (d 0))
        (integrable_mul_testDerivative u (ψ 1) (d 1))
    _ = (∫ x, (ψ 0).val x * g x 0 ∂ν) + ∫ x, (ψ 1).val x * g x 1 ∂ν := by rw [hComp, hComp]
    _ = _ := by
      rw [← integral_add (hInt 0) (hInt 1)]
      exact integral_congr_ae (Eventually.of_forall fun q => (oneForm_apply_eq_coordinate_sum (ω q) (g q)).symm)

end MinMax.FlatTorus
