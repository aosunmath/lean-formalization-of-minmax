import MinMax.FlatTorus.TorusBoundaryProjection
import MinMax.FlatTorus.TorusDensityBoundary
import MinMax.FlatTorus.TorusWeightedVariation
import MinMax.VolumeSpectrum.IntegralDensityParity

/-!
# Sharp mass contraction under density parity

The boundary of the parity of an integer density has no more mass
than the original density boundary. The proof contracts each scalar
projection separately and integrates over the directions of the plane.
-/

namespace MinMax.FlatTorus

open Filter Function MeasureTheory Set Topology
open scoped ENNReal InnerProductSpace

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

/-- With a prescribed constant tangent term, the directional derivative
pairing includes the corresponding constant scalar term. -/
theorem affineDensityDirectional_eq_polar (u : Lp ℝ 1 (latticeProbability basis)) (z : Plane)
    {U : VectorMeasure (Torus basis) Plane}
    (hU : ∀ ω : SmoothTorusOneForm basis, densityBoundaryTrace basis u ω +
      (∫ q, ω.val q z ∂latticeProbability basis) = vectorMeasureOneFormEval U ω.val)
    {ν : Measure (Torus basis)} {g : Torus basis → Plane} (hg : Measurable g) (hgI : Integrable g ν)
    (hDensity : ν.withDensityᵥ g = U) (a : Plane) (ψ : C(Torus basis, ℝ))
    (hψ : ψ ∈ differentiableTestAlgebra basis) :
    (∫ x, u x * testDerivative ψ x (clockwiseQuarterTurn a) ∂latticeProbability basis) +
        ⟪a, z⟫_ℝ * (∫ x, ψ x ∂latticeProbability basis) =
      ∫ x, ⟪a, g x⟫_ℝ * ψ x ∂ν := by
  let ω := scalarCovectorForm ψ a
  have hψ' : ContDiff ℝ 1 (fun p : Plane => ψ (p : Torus basis)) := hψ
  have hω : ContDiff ℝ 1 (fun p : Plane => ω (p : Torus basis)) := hψ'.smul contDiff_const
  have hConst : (∫ x, ω x z ∂latticeProbability basis) = ⟪a, z⟫_ℝ * ∫ x, ψ x ∂latticeProbability basis := by
    rw [← integral_const_mul]
    apply integral_congr_ae
    filter_upwards with x
    change ψ x * ⟪a, z⟫_ℝ = ⟪a, z⟫_ℝ * ψ x
    exact mul_comm _ _
  calc
    _ = densityBoundaryTrace basis u ⟨ω, hω⟩ + (∫ x, ω x z ∂latticeProbability basis) := by
      rw [hConst]
      congr 1
      change _ = ∫ x, u x * exteriorDerivativeCoefficient ω x ∂latticeProbability basis
      simp only [ω, exteriorDerivative_scalarCovectorForm ψ hψ a]
    _ = vectorMeasureOneFormEval U ω := hU ⟨ω, hω⟩
    _ = ∫ x, ω x (g x) ∂ν :=
      vectorMeasureOneFormEval_eq_integral_of_density hg hgI hDensity ω.continuous.measurable ω.norm_coe_le_norm
    _ = _ := by
      exact integral_congr_ae (Eventually.of_forall fun q => mul_comm (ψ q) ⟪a, g q⟫_ℝ)

/-- A directional derivative pairing is the corresponding scalar pairing with the boundary polar vector. -/
theorem densityDirectional_eq_polar (u : Lp ℝ 1 (latticeProbability basis))
    {U : VectorMeasure (Torus basis) Plane}
    (hU : ∀ ω : SmoothTorusOneForm basis, densityBoundaryTrace basis u ω = vectorMeasureOneFormEval U ω.val)
    {ν : Measure (Torus basis)} {g : Torus basis → Plane} (hg : Measurable g) (hgI : Integrable g ν)
    (hDensity : ν.withDensityᵥ g = U) (a : Plane) (ψ : C(Torus basis, ℝ))
    (hψ : ψ ∈ differentiableTestAlgebra basis) :
    (∫ x, u x * testDerivative ψ x (clockwiseQuarterTurn a) ∂latticeProbability basis) =
      ∫ x, ⟪a, g x⟫_ℝ * ψ x ∂ν := by
  have hZero (ω : SmoothTorusOneForm basis) : densityBoundaryTrace basis u ω +
      (∫ q, ω.val q 0 ∂latticeProbability basis) = vectorMeasureOneFormEval U ω.val := by simpa using hU ω
  simpa using affineDensityDirectional_eq_polar u 0 hZero hg hgI hDensity a ψ hψ

theorem exists_torusVectorMeasure_unitDensity (U : VectorMeasure (Torus basis) Plane) [IsFiniteMeasure U.variation] :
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

private theorem integral_weighted_measure (μ : Measure (Torus basis)) {B : Torus basis → ℝ}
    (hB : Measurable B) (hB₀ : ∀ x, 0 ≤ B x) (f : Torus basis → ℝ) :
    (∫ x, f x ∂μ.withDensity (fun x => ENNReal.ofReal (B x))) = ∫ x, B x * f x ∂μ := by
  have hC : Measurable (fun x => ENNReal.ofReal (B x)) := ENNReal.measurable_ofReal.comp hB
  rw [integral_withDensity_eq_integral_toReal_smul (μ := μ) hC
    (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top) f]
  apply integral_congr_ae
  exact Eventually.of_forall fun x => by
    change (ENNReal.ofReal (B x)).toReal • f x = B x * f x
    rw [ENNReal.toReal_ofReal (hB₀ x), smul_eq_mul]

private theorem measure_le_of_nonneg_continuous_integrals (μ ν : Measure (Torus basis))
    [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (h : ∀ B : C(Torus basis, ℝ), (∀ x, 0 ≤ B x) → (∫ x, B x ∂μ) ≤ ∫ x, B x ∂ν) : μ ≤ ν := by
  have hCompact {K : Set (Torus basis)} (hK : IsCompact K) : μ K ≤ ν K := by
    rw [K.measure_eq_iInf_isOpen ν]
    simp only [le_iInf_iff]
    intro V hKV hV
    obtain ⟨B, hBK, _, hBV, hB⟩ := exists_continuousMap_one_of_isCompact_subset_isOpen hK hV hKV
    have hLeft (x : Torus basis) : K.indicator 1 x ≤ B x := by
      by_cases hx : x ∈ K
      · simp [hx, hBK hx]
      · simpa only [indicator_of_notMem hx] using (hB x).1
    have hRight (x : Torus basis) : B x ≤ V.indicator 1 x := by
      by_cases hx : x ∈ V
      · rw [indicator_of_mem hx]
        exact (hB x).2
      · have hx' : x ∉ tsupport B := fun he => hx (hBV he)
        rw [image_eq_zero_of_notMem_tsupport hx', indicator_of_notMem hx]
    have hBμ : Integrable B μ := B.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have hBν : Integrable B ν := B.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have hReal : μ.real K ≤ ν.real V := by
      rw [← integral_indicator_one hK.measurableSet, ← integral_indicator_one hV.measurableSet]
      exact (integral_mono ((integrable_const (1 : ℝ)).indicator hK.measurableSet) hBμ hLeft).trans
        ((h B (fun x => (hB x).1)).trans
          (integral_mono hBν ((integrable_const (1 : ℝ)).indicator hV.measurableSet) hRight))
    exact (ENNReal.toReal_le_toReal (measure_ne_top μ K) (measure_ne_top ν V)).mp hReal
  apply Measure.le_iff.mpr
  intro S hS
  rw [hS.measure_eq_iSup_isCompact μ]
  exact iSup_le fun K => iSup_le fun hKS => iSup_le fun hK => (hCompact hK).trans (measure_mono hKS)

set_option maxHeartbeats 950000 in
/-- Parity contracts the variation measure of every scalar projection. -/
theorem torusDensityParityBoundary_projectionVariation_le (u : Lp ℝ 1 (latticeProbability basis))
    (U W : VectorMeasure (Torus basis) Plane) [IsFiniteMeasure U.variation] [IsFiniteMeasure W.variation]
    (hU : ∀ ω : SmoothTorusOneForm basis, densityBoundaryTrace basis u ω = vectorMeasureOneFormEval U ω.val)
    (hW : ∀ ω : SmoothTorusOneForm basis, densityBoundaryTrace basis (densityParity u) ω =
      vectorMeasureOneFormEval W ω.val) (a : Plane) :
    (vectorMeasureProjection a W).variation ≤ (vectorMeasureProjection a U).variation := by
  obtain ⟨g, hg, hgI, hgD, -⟩ := exists_planeVectorMeasure_polar U
  obtain ⟨w, hw, hwI, hwD, -⟩ := exists_planeVectorMeasure_polar W
  apply measure_le_of_nonneg_continuous_integrals
  intro B hB
  let G (x : Torus basis) := |⟪a, g x⟫_ℝ|
  let K (x : Torus basis) := |⟪a, w x⟫_ℝ|
  have hG : Measurable G := continuous_abs.measurable.comp ((innerSL ℝ a).continuous.measurable.comp hg)
  have hK : Measurable K := continuous_abs.measurable.comp ((innerSL ℝ a).continuous.measurable.comp hw)
  have hGI : Integrable G U.variation := ((innerSL ℝ a).integrable_comp hgI).abs
  let ν := U.variation.withDensity (fun x => ENNReal.ofReal (G x))
  let _ : IsFiniteMeasure ν := isFiniteMeasure_withDensity_ofReal hGI.2
  have hCtrl : TorusDirectionalVariationControlled u (clockwiseQuarterTurn a) ν := by
    intro ψ hψ
    rw [densityDirectional_eq_polar u hU hg hgI hgD a ψ hψ,
      integral_weighted_measure U.variation hG (fun _ => abs_nonneg _) (fun x => ‖ψ x‖)]
    refine (norm_integral_le_integral_norm _).trans_eq ?_
    simp only [norm_mul, Real.norm_eq_abs, G]
  have hParity := hCtrl.comp_lipschitz (L1.integrable_coeFn u) lipschitzWith_densityParityValue densityParityValue_zero
  have hP (q : C(Torus basis, ℝ)) (hq : q ∈ differentiableTestAlgebra basis) :
      ‖∫ x, ⟪a, w x⟫_ℝ * q x ∂W.variation‖ ≤ ∫ x, ‖q x‖ ∂ν := by
    rw [← densityDirectional_eq_polar (densityParity u) hW hw hwI hwD a q hq]
    have hEq := (coeFn_densityParity u).mono fun x hx =>
      congrArg (fun r => r * testDerivative q x (clockwiseQuarterTurn a)) hx
    rw [integral_congr_ae hEq]
    exact hParity q hq
  have hLe := integral_nonneg_weight_mul_norm_le_of_smooth_pairings
    ((innerSL ℝ a).integrable_comp hwI) hP B hB
  rw [show (vectorMeasureProjection a W).variation = W.variation.withDensity (fun x => ENNReal.ofReal (K x)) by
      nth_rw 1 [← hwD]
      exact variation_vectorMeasureProjection_withDensity hwI a,
    show (vectorMeasureProjection a U).variation = ν by
      nth_rw 1 [← hgD]
      exact variation_vectorMeasureProjection_withDensity hgI a,
    integral_weighted_measure W.variation hK (fun _ => abs_nonneg _) B]
  simpa only [Real.norm_eq_abs, innerSL_apply_apply, K, mul_comm (_ : ℝ)] using hLe

set_option maxHeartbeats 1300000 in
/-- The parity boundary's variation is dominated by the original
boundary variation as a measure on the torus. -/
theorem torusDensityParityBoundary_variation_le (u : Lp ℝ 1 (latticeProbability basis))
    (U W : VectorMeasure (Torus basis) Plane) [IsFiniteMeasure U.variation] [IsFiniteMeasure W.variation]
    (hU : ∀ ω : SmoothTorusOneForm basis, densityBoundaryTrace basis u ω = vectorMeasureOneFormEval U ω.val)
    (hW : ∀ ω : SmoothTorusOneForm basis, densityBoundaryTrace basis (densityParity u) ω =
      vectorMeasureOneFormEval W ω.val) : W.variation ≤ U.variation := by
  obtain ⟨g, hg, hgI, hgD, hgN⟩ := exists_torusVectorMeasure_unitDensity U
  obtain ⟨w, hw, hwI, hwD, hwN⟩ := exists_torusVectorMeasure_unitDensity W
  apply measure_le_of_nonneg_continuous_integrals
  intro B hB
  let μ (V : VectorMeasure (Torus basis) Plane) := V.variation.withDensity (fun x => ENNReal.ofReal (B x))
  have hBInt (V : VectorMeasure (Torus basis) Plane) [IsFiniteMeasure V.variation] : Integrable B V.variation :=
    B.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  let _ : IsFiniteMeasure (μ U) := isFiniteMeasure_withDensity_ofReal (hBInt U).2
  let _ : IsFiniteMeasure (μ W) := isFiniteMeasure_withDensity_ofReal (hBInt W).2
  have hBM (V : VectorMeasure (Torus basis) Plane) : (μ V).real univ = ∫ x, B x ∂V.variation := by
    have h := integral_weighted_measure V.variation B.continuous.measurable hB (fun _ => 1)
    change (∫ _ : Torus basis, (1 : ℝ) ∂μ V) = _ at h
    simpa only [integral_const, smul_eq_mul, mul_one] using h
  have hProj (a : Plane) : projectionMass (μ W) w a ≤ projectionMass (μ U) g a := by
    have h := torusDensityParityBoundary_projectionVariation_le u U W hU hW a
    have hUI : Integrable B (vectorMeasureProjection a U).variation :=
      B.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have hLe := integral_mono_measure h (Eventually.of_forall hB) hUI
    have hProjU : (vectorMeasureProjection a U).variation =
        U.variation.withDensity (fun x => ENNReal.ofReal |⟪a, g x⟫_ℝ|) := by
      nth_rw 1 [← hgD]
      exact variation_vectorMeasureProjection_withDensity hgI a
    have hProjW : (vectorMeasureProjection a W).variation =
        W.variation.withDensity (fun x => ENNReal.ofReal |⟪a, w x⟫_ℝ|) := by
      nth_rw 1 [← hwD]
      exact variation_vectorMeasureProjection_withDensity hwI a
    have hG : Measurable (fun x => |⟪a, g x⟫_ℝ|) := continuous_abs.measurable.comp ((innerSL ℝ a).continuous.measurable.comp hg)
    have hF : Measurable (fun x => |⟪a, w x⟫_ℝ|) := continuous_abs.measurable.comp ((innerSL ℝ a).continuous.measurable.comp hw)
    rw [hProjW, hProjU, integral_weighted_measure W.variation hF (fun _ => abs_nonneg _) B,
      integral_weighted_measure U.variation hG (fun _ => abs_nonneg _) B] at hLe
    change (∫ x, |⟪a, w x⟫_ℝ| ∂μ W) ≤ ∫ x, |⟪a, g x⟫_ℝ| ∂μ U
    rw [integral_weighted_measure W.variation B.continuous.measurable hB,
      integral_weighted_measure U.variation B.continuous.measurable hB]
    simpa only [mul_comm (B _)] using hLe
  have h := intervalIntegral.integral_mono_on Real.pi_pos.le
    (intervalIntegrable_projectionMass hw hwN) (intervalIntegrable_projectionMass hg hgN)
    fun θ _ => hProj (LatticePolygon.direction θ)
  rw [integral_projectionMass hw hwN, integral_projectionMass hg hgN, hBM W, hBM U] at h
  linarith only [h]

/-- A density with finite vector-measure boundary has a parity boundary
whose variation is dominated by that of the original boundary. -/
theorem exists_torusDensityParityBoundary_variation_le (u : Lp ℝ 1 (latticeProbability basis))
    (U : VectorMeasure (Torus basis) Plane) [IsFiniteMeasure U.variation]
    (hU : ∀ ω : SmoothTorusOneForm basis, densityBoundaryTrace basis u ω = vectorMeasureOneFormEval U ω.val) :
    ∃ W : VectorMeasure (Torus basis) Plane, IsFiniteMeasure W.variation ∧
      (∀ ω : SmoothTorusOneForm basis, densityBoundaryTrace basis (densityParity u) ω =
        vectorMeasureOneFormEval W ω.val) ∧ W.variation ≤ U.variation := by
  let M := U.variation.real univ
  have hM : 0 ≤ M := measureReal_nonneg
  have hVar : TorusVariationBound u M := by
    apply torusVariationBound_of_densityBoundaryTrace hM
    intro ω
    rw [hU ω, Real.norm_eq_abs, mul_comm]
    exact abs_vectorMeasureOneFormEval_le U ω.val.continuous.measurable ω.val.norm_coe_le_norm
  let d : Fin 2 → Plane := ![-coordinateVector 1, coordinateVector 0]
  have hD (i : Fin 2) : TorusDirectionalVariationBound (densityParity u) (d i) (M * ‖d i‖) :=
    directionalVariation_densityParity u (mul_nonneg hM (norm_nonneg _)) fun ψ hψ => hVar ψ hψ (d i)
  obtain ⟨W, hWfin, hW⟩ := exists_torusDensityBoundary_of_directionalVariation (densityParity u)
    (fun i => M * ‖d i‖) hD
  let _ := hWfin
  exact ⟨W, hWfin, hW, torusDensityParityBoundary_variation_le u U W hU hW⟩

/-- Taking density parity does not increase total boundary mass. -/
theorem exists_torusDensityParityBoundary_mass_le (u : Lp ℝ 1 (latticeProbability basis))
    (U : VectorMeasure (Torus basis) Plane) [IsFiniteMeasure U.variation]
    (hU : ∀ ω : SmoothTorusOneForm basis, densityBoundaryTrace basis u ω = vectorMeasureOneFormEval U ω.val) :
    ∃ W : VectorMeasure (Torus basis) Plane, IsFiniteMeasure W.variation ∧
      (∀ ω : SmoothTorusOneForm basis, densityBoundaryTrace basis (densityParity u) ω =
        vectorMeasureOneFormEval W ω.val) ∧ W.variation.real univ ≤ U.variation.real univ := by
  obtain ⟨W, hWfin, hW, hLe⟩ := exists_torusDensityParityBoundary_variation_le u U hU
  exact ⟨W, hWfin, hW, ENNReal.toReal_mono (measure_ne_top U.variation univ) (Measure.le_iff'.mp hLe univ)⟩

end MinMax.FlatTorus
