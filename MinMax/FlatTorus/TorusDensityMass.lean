import MinMax.FlatTorus.TorusDensityBoundary
import MinMax.VolumeSpectrum.IntegralDensityParity

/-!
# Sharp mass contraction under density parity

The boundary of the parity of an integer density has no more mass
than the original density boundary. The proof contracts each scalar
projection separately and integrates over the directions of the plane.
-/

namespace MinMax.FlatTorus

open Filter Function MeasureTheory Set Topology
open scoped InnerProductSpace

variable {basis : LatticeBasis}

private noncomputable def scalarCovectorForm (ψ : C(Torus basis, ℝ)) (a : Plane) :
    ContinuousOneForm basis :=
  ⟨fun x => ψ x • innerSL ℝ a, ψ.continuous.smul continuous_const⟩

private theorem exteriorDerivative_scalarCovectorForm (ψ : C(Torus basis, ℝ))
    (hψ : ψ ∈ differentiableTestAlgebra basis) (a : Plane) (x : Torus basis) :
    exteriorDerivativeCoefficient (scalarCovectorForm ψ a) x =
      testDerivative ψ x (clockwiseQuarterTurn a) := by
  let ℓ := innerSL ℝ a
  have hDeriv (v w : Plane) : testDerivative (scalarCovectorForm ψ a) x v w =
      testDerivative ψ x v * ℓ w := by
    obtain ⟨p, rfl⟩ := QuotientAddGroup.mk_surjective x
    rw [testDerivative_coe, testDerivative_coe]
    have h := ((hasFDerivAt_testDerivative hψ p).smul_const ℓ).fderiv
    rw [testDerivative_coe] at h
    exact congrArg (fun D : Plane →L[ℝ] (Plane →L[ℝ] ℝ) => D v w) h
  have ha (i : Fin 2) : ℓ (coordinateVector i) = a i := by
    simp [ℓ, coordinateVector, innerSL_apply_apply, EuclideanSpace.inner_single_right]
  have ha' : clockwiseQuarterTurn a = a 1 • coordinateVector 0 - a 0 • coordinateVector 1 := by
    ext i
    fin_cases i <;> simp [coordinateVector, clockwiseQuarterTurn, PiLp.smul_apply, PiLp.sub_apply]
  rw [exteriorDerivativeCoefficient, hDeriv, hDeriv, ha, ha, ha', map_sub, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
  ring

private theorem densityDirectional_eq_polar (u : Lp ℝ 1 (latticeProbability basis))
    {U : VectorMeasure (Torus basis) Plane}
    (hU : ∀ ω : SmoothTorusOneForm basis, densityBoundaryTrace basis u ω = vectorMeasureOneFormEval U ω.val)
    {ν : Measure (Torus basis)} {g : Torus basis → Plane} (hg : Measurable g) (hgI : Integrable g ν)
    (hDensity : ν.withDensityᵥ g = U) (a : Plane) (ψ : C(Torus basis, ℝ))
    (hψ : ψ ∈ differentiableTestAlgebra basis) :
    (∫ x, u x * testDerivative ψ x (clockwiseQuarterTurn a) ∂latticeProbability basis) =
      ∫ x, ⟪a, g x⟫_ℝ * ψ x ∂ν := by
  let ω := scalarCovectorForm ψ a
  have hψ' : ContDiff ℝ 1 (fun p : Plane => ψ (p : Torus basis)) := hψ
  have hω : ContDiff ℝ 1 (fun p : Plane => ω (p : Torus basis)) := hψ'.smul contDiff_const
  calc
    _ = densityBoundaryTrace basis u ⟨ω, hω⟩ := by
      change _ = ∫ x, u x * exteriorDerivativeCoefficient ω x ∂latticeProbability basis
      simp only [ω, exteriorDerivative_scalarCovectorForm ψ hψ a]
    _ = vectorMeasureOneFormEval U ω := hU ⟨ω, hω⟩
    _ = ∫ x, ω x (g x) ∂ν :=
      vectorMeasureOneFormEval_eq_integral_of_density hg hgI hDensity ω.continuous.measurable ω.norm_coe_le_norm
    _ = _ := by
      exact integral_congr_ae (Eventually.of_forall fun q => mul_comm (ψ q) ⟪a, g q⟫_ℝ)

private theorem exists_unitPlaneDensity (U : VectorMeasure (Torus basis) Plane) [IsFiniteMeasure U.variation] :
    ∃ g : Torus basis → Plane, Measurable g ∧ Integrable g U.variation ∧
      U.variation.withDensityᵥ g = U ∧ ∀ x, ‖g x‖ = 1 := by
  obtain ⟨f, hf, hfI, hD, hfN⟩ := exists_planeVectorMeasure_polar U
  let g (x : Torus basis) := if ‖f x‖ = 1 then f x else coordinateVector 0
  have hg : Measurable g := Measurable.ite (measurableSet_eq_fun hf.norm measurable_const) hf measurable_const
  have hEq : g =ᵐ[U.variation] f := hfN.mono fun x hx => by simp [g, hx]
  have hgI : Integrable g U.variation := hfI.congr hEq.symm
  refine ⟨g, hg, hgI, ?_, fun x => ?_⟩
  · refine Eq.trans ?_ hD
    apply VectorMeasure.ext
    intro s hs
    rw [withDensityᵥ_apply hgI hs, withDensityᵥ_apply hfI hs]
    exact integral_congr_ae (ae_restrict_of_ae hEq)
  · by_cases hx : ‖f x‖ = 1
    · simp [g, hx]
    · simp [g, hx, coordinateVector, PiLp.norm_single]

private theorem directionalVariation_densityParity (u : Lp ℝ 1 (latticeProbability basis))
    {v : Plane} {B : ℝ} (hB : 0 ≤ B) (hVar : TorusDirectionalVariationBound u v B) :
    TorusDirectionalVariationBound (densityParity u) v B := by
  have h := hVar.comp_lipschitz (L1.integrable_coeFn u) hB lipschitzWith_densityParityValue densityParityValue_zero
  intro ψ hψ
  have hEq := coeFn_densityParity u
  have he :
      (∫ x, densityParity u x * testDerivative ψ x v ∂latticeProbability basis) =
        ∫ x, (densityParityValue ∘ u) x * testDerivative ψ x v ∂latticeProbability basis := by
    apply integral_congr_ae
    filter_upwards [hEq] with x hx
    exact congrArg (fun r : ℝ => r * testDerivative ψ x v) hx
  rw [he]
  exact h ψ hψ

set_option maxHeartbeats 1000000 in
/-- When a torus density has a finite vector-measure boundary, its
parity also has a finite boundary, of no greater mass. -/
theorem exists_torusDensityParityBoundary_mass_le (u : Lp ℝ 1 (latticeProbability basis))
    (U : VectorMeasure (Torus basis) Plane) [IsFiniteMeasure U.variation]
    (hU : ∀ ω : SmoothTorusOneForm basis, densityBoundaryTrace basis u ω = vectorMeasureOneFormEval U ω.val) :
    ∃ W : VectorMeasure (Torus basis) Plane, IsFiniteMeasure W.variation ∧
      (∀ ω : SmoothTorusOneForm basis, densityBoundaryTrace basis (densityParity u) ω =
        vectorMeasureOneFormEval W ω.val) ∧ W.variation.real univ ≤ U.variation.real univ := by
  obtain ⟨g, hg, hgI, hgD, hgN⟩ := exists_unitPlaneDensity U
  have hI (a : Plane) : Integrable (fun x => ⟪a, g x⟫_ℝ) U.variation :=
    (innerSL ℝ a).integrable_comp hgI
  have hB (a : Plane) : 0 ≤ projectionMass U.variation g a := integral_nonneg fun _ => abs_nonneg _
  have hVar (a : Plane) : TorusDirectionalVariationBound u (clockwiseQuarterTurn a) (projectionMass U.variation g a) := by
    intro ψ hψ
    rw [densityDirectional_eq_polar u hU hg hgI hgD a ψ hψ]
    simpa only [projectionMass, Real.norm_eq_abs] using norm_integral_mul_continuousMap_le (hI a) ψ
  have hParity (a : Plane) :
      TorusDirectionalVariationBound (densityParity u) (clockwiseQuarterTurn a) (projectionMass U.variation g a) :=
    directionalVariation_densityParity u (hB a) (hVar a)
  obtain ⟨W, hWfin, hW⟩ := exists_torusDensityBoundary_of_directionalVariation (densityParity u)
    (fun i => projectionMass U.variation g (coordinateVector i)) (by
      intro i
      have he : clockwiseQuarterTurn (coordinateVector i) = ![-coordinateVector 1, coordinateVector 0] i := by
        ext j
        fin_cases i <;> fin_cases j <;> simp [clockwiseQuarterTurn, coordinateVector, PiLp.neg_apply]
      rw [← he]
      exact hParity (coordinateVector i))
  let _ := hWfin
  obtain ⟨w, hw, hwI, hwD, hwN⟩ := exists_unitPlaneDensity W
  have hProjection (a : Plane) : projectionMass W.variation w a ≤ projectionMass U.variation g a := by
    let A (x : Torus basis) := ⟪a, w x⟫_ℝ
    have hA : Integrable A W.variation := (innerSL ℝ a).integrable_comp hwI
    simp only [projectionMass, ← Real.norm_eq_abs]
    apply integral_norm_le_of_continuous_tests hA (hB a)
    let f := integralMulContinuousMap hA
    let S : Set C(Torus basis, ℝ) := {ψ | ‖f ψ‖ ≤ projectionMass U.variation g a * ‖ψ‖}
    have hS : IsClosed S := isClosed_le f.continuous.norm (continuous_const.mul continuous_norm)
    have hsub : (differentiableTestAlgebra basis : Set C(Torus basis, ℝ)) ⊆ S := by
      intro ψ hψ
      have he := hParity a ψ hψ
      rw [densityDirectional_eq_polar (densityParity u) hW hw hwI hwD a ψ hψ] at he
      exact he
    have hAll : univ ⊆ S := (dense_differentiableTestAlgebra basis).closure_eq ▸ closure_minimal hsub hS
    exact fun ψ => hAll (mem_univ ψ)
  refine ⟨W, hWfin, hW, ?_⟩
  have h := intervalIntegral.integral_mono_on Real.pi_pos.le
    (intervalIntegrable_projectionMass hw hwN) (intervalIntegrable_projectionMass hg hgN)
    fun θ _ => hProjection (LatticePolygon.direction θ)
  rw [integral_projectionMass hw hwN, integral_projectionMass hg hgN] at h
  linarith only [h]

end MinMax.FlatTorus
