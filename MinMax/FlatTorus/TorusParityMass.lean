import MinMax.FlatTorus.TorusAreaNormalization
import MinMax.FlatTorus.TorusDensityMass
import MinMax.FlatTorus.TorusModTwoTrace

/-!
# Parity boundary mass in flat area

Taking the parity of a torus density contracts boundary mass with the
unnormalized flat area as well. At zero winding, the reference terms
vanish, so the boundary of a parity filling minimizes mass among the
representatives in its parity class.
-/

namespace MinMax.FlatTorus

open Filter MeasureTheory Set
open scoped ENNReal

variable {basis : LatticeBasis}

/-- Scalar multiplication of a torus vector measure scales its test pairing. -/
theorem vectorMeasureOneFormEval_smul (c : ℝ)
    (U : VectorMeasure (Torus basis) Plane) (ω : ContinuousOneForm basis) :
    vectorMeasureOneFormEval (c • U) ω = c * vectorMeasureOneFormEval U ω := by
  have h (i : Fin 2) : vectorMeasureCoordinate (c • U) i = c • vectorMeasureCoordinate U i := by
    apply VectorMeasure.ext
    intro s hs
    simp only [vectorMeasureCoordinate_apply, smul_apply, PiLp.smul_apply]
  simp only [vectorMeasureOneFormEval, h, VectorMeasure.integral_smul_vectorMeasure, smul_eq_mul, mul_add]

/-- Normalizing the area rescales the boundary vector measure by the inverse cell area. -/
theorem densityBoundaryTrace_of_flatArea (u : Lp ℝ 1 (latticeArea basis))
    (U : VectorMeasure (Torus basis) Plane)
    (hU : ∀ ω : SmoothTorusOneForm basis,
      areaDensityBoundary ω.val ω.property u = vectorMeasureOneFormEval U ω.val)
    (ω : SmoothTorusOneForm basis) :
    densityBoundaryTrace basis (areaProbabilityDensity basis u) ω =
      vectorMeasureOneFormEval (|signedLatticeArea basis|⁻¹ • U) ω.val := by
  have ha := abs_ne_zero.mpr (signedLatticeArea_ne_zero basis)
  rw [vectorMeasureOneFormEval_smul, ← hU ω, areaDensityBoundary_eq_normalized,
    ← mul_assoc, inv_mul_cancel₀ ha, one_mul]

private theorem measure_le_of_inv_norm_smul_le {μ ν : Measure (Torus basis)} {a : ℝ} (ha : a ≠ 0)
    (h : ‖a⁻¹‖₊ • μ ≤ ‖a⁻¹‖₊ • ν) : μ ≤ ν := by
  have hCancel (η : Measure (Torus basis)) : ‖a‖₊ • (‖a⁻¹‖₊ • η) = η := by
    rw [smul_smul, ← nnnorm_mul, mul_inv_cancel₀ ha, nnnorm_one, one_smul]
  rw [← hCancel μ, ← hCancel ν]
  apply Measure.le_iff'.mpr
  intro s
  rw [Measure.smul_apply, Measure.smul_apply]
  change (↑‖a‖₊ : ℝ≥0∞) * _ ≤ (↑‖a‖₊ : ℝ≥0∞) * _
  exact mul_le_mul_of_nonneg_left (Measure.le_iff'.mp h s) bot_le

/-- Taking density parity contracts the boundary variation in flat area. -/
theorem torusAreaDensityParityBoundary_variation_le (u : Lp ℝ 1 (latticeArea basis))
    (U W : VectorMeasure (Torus basis) Plane) [IsFiniteMeasure U.variation] [IsFiniteMeasure W.variation]
    (hU : ∀ ω : SmoothTorusOneForm basis,
      areaDensityBoundary ω.val ω.property u = vectorMeasureOneFormEval U ω.val)
    (hW : ∀ ω : SmoothTorusOneForm basis,
      areaDensityBoundary ω.val ω.property (densityParity u) = vectorMeasureOneFormEval W ω.val) :
    W.variation ≤ U.variation := by
  let a := |signedLatticeArea basis|
  have h := torusDensityParityBoundary_variation_le (areaProbabilityDensity basis u)
    (a⁻¹ • U) (a⁻¹ • W) (densityBoundaryTrace_of_flatArea u U hU)
    (by simpa only [areaProbabilityDensity_densityParity] using densityBoundaryTrace_of_flatArea _ W hW)
  simp only [VectorMeasure.variation_smul] at h
  exact measure_le_of_inv_norm_smul_le (abs_ne_zero.mpr (signedLatticeArea_ne_zero basis)) h

/-- Taking density parity contracts every scalar boundary projection in flat area. -/
theorem torusAreaDensityParityBoundary_projectionVariation_le (u : Lp ℝ 1 (latticeArea basis))
    (U W : VectorMeasure (Torus basis) Plane) [IsFiniteMeasure U.variation] [IsFiniteMeasure W.variation]
    (hU : ∀ ω : SmoothTorusOneForm basis,
      areaDensityBoundary ω.val ω.property u = vectorMeasureOneFormEval U ω.val)
    (hW : ∀ ω : SmoothTorusOneForm basis,
      areaDensityBoundary ω.val ω.property (densityParity u) = vectorMeasureOneFormEval W ω.val)
    (d : Plane) : (vectorMeasureProjection d W).variation ≤ (vectorMeasureProjection d U).variation := by
  let a := |signedLatticeArea basis|
  have h := torusDensityParityBoundary_projectionVariation_le (areaProbabilityDensity basis u)
    (a⁻¹ • U) (a⁻¹ • W) (densityBoundaryTrace_of_flatArea u U hU)
    (by simpa only [areaProbabilityDensity_densityParity] using densityBoundaryTrace_of_flatArea _ W hW) d
  simp only [map_smul, VectorMeasure.variation_smul] at h
  exact measure_le_of_inv_norm_smul_le (abs_ne_zero.mpr (signedLatticeArea_ne_zero basis)) h

set_option maxHeartbeats 850000 in
/-- Taking density parity contracts the variation of the distributional
boundary measured with flat area. -/
theorem exists_torusAreaDensityParityBoundary_variation_le (u : Lp ℝ 1 (latticeArea basis))
    (U : VectorMeasure (Torus basis) Plane) [IsFiniteMeasure U.variation]
    (hU : ∀ ω : SmoothTorusOneForm basis, areaDensityBoundary ω.val ω.property u = vectorMeasureOneFormEval U ω.val) :
    ∃ W : VectorMeasure (Torus basis) Plane, IsFiniteMeasure W.variation ∧
      (∀ ω : SmoothTorusOneForm basis, areaDensityBoundary ω.val ω.property (densityParity u) =
        vectorMeasureOneFormEval W ω.val) ∧ W.variation ≤ U.variation := by
  let a := |signedLatticeArea basis|
  have ha : 0 < a := abs_pos.mpr (signedLatticeArea_ne_zero basis)
  let v := areaProbabilityDensity basis u
  let V : VectorMeasure (Torus basis) Plane := a⁻¹ • U
  have hV : ∀ ω : SmoothTorusOneForm basis, densityBoundaryTrace basis v ω = vectorMeasureOneFormEval V ω.val := by
    exact densityBoundaryTrace_of_flatArea u U hU
  obtain ⟨W, hWfin, hW, hLe⟩ := exists_torusDensityParityBoundary_variation_le v V hV
  let _ := hWfin
  refine ⟨a • W, inferInstance, ?_, ?_⟩
  · intro ω
    rw [areaDensityBoundary_eq_normalized, areaProbabilityDensity_densityParity, vectorMeasureOneFormEval_smul]
    change a * densityBoundaryTrace basis (densityParity v) ω = a * vectorMeasureOneFormEval W ω.val
    rw [hW ω]
  · calc
      (a • W).variation = ‖a‖₊ • W.variation := VectorMeasure.variation_smul
      _ ≤ ‖a‖₊ • V.variation := by
        apply Measure.le_iff'.mpr
        intro s
        rw [Measure.smul_apply, Measure.smul_apply]
        gcongr
      _ = U.variation := by
        simp only [V, VectorMeasure.variation_smul, smul_smul, ← nnnorm_mul, mul_inv_cancel₀ ha.ne', nnnorm_one, one_smul]

/-- In particular, taking density parity contracts total boundary mass. -/
theorem exists_torusAreaDensityParityBoundary_mass_le (u : Lp ℝ 1 (latticeArea basis))
    (U : VectorMeasure (Torus basis) Plane) [IsFiniteMeasure U.variation]
    (hU : ∀ ω : SmoothTorusOneForm basis, areaDensityBoundary ω.val ω.property u = vectorMeasureOneFormEval U ω.val) :
    ∃ W : VectorMeasure (Torus basis) Plane, IsFiniteMeasure W.variation ∧
      (∀ ω : SmoothTorusOneForm basis, areaDensityBoundary ω.val ω.property (densityParity u) =
        vectorMeasureOneFormEval W ω.val) ∧ W.variation.real univ ≤ U.variation.real univ := by
  obtain ⟨W, hW, hBoundary, hLe⟩ := exists_torusAreaDensityParityBoundary_variation_le u U hU
  exact ⟨W, hW, hBoundary, ENNReal.toReal_mono (measure_ne_top U.variation univ) (Measure.le_iff'.mp hLe univ)⟩

/-- Complementing a torus indicator reverses its distributional boundary. -/
theorem areaDensityBoundary_complement (f : IndicatorFilling (latticeArea basis))
    (ω : SmoothTorusOneForm basis) :
    areaDensityBoundary ω.val ω.property (IndicatorFilling.complement (latticeArea basis) f).val =
      -areaDensityBoundary ω.val ω.property f.val := by
  change areaDensityBoundary ω.val ω.property (Lp.const 1 (latticeArea basis) (1 : ℝ) - f.val) = _
  rw [map_sub]
  have h : areaDensityBoundary ω.val ω.property (Lp.const 1 (latticeArea basis) (1 : ℝ)) = 0 := by
    rw [areaDensityBoundary_apply]
    have he := Lp.coeFn_const (p := 1) (μ := latticeArea basis) (1 : ℝ)
    calc
      _ = ∫ x, exteriorDerivativeCoefficient ω.val x ∂latticeArea basis := by
        apply integral_congr_ae
        filter_upwards [he] with x hx
        change (Lp.const 1 (latticeArea basis) (1 : ℝ)) x = 1 at hx
        simp only [hx, one_mul]
      _ = 0 := integral_exteriorDerivativeCoefficient_eq_zero ω.val ω.property
  rw [h, zero_sub]

private theorem exists_parityFilling_boundary_of_zero_label (U : VectorMeasure (Torus basis) Plane)
    [IsFiniteMeasure U.variation] (hZero : U univ = 0)
    {σ : IndicatorFilling.ComplementQuotient (latticeArea basis)} (hσ : HasTorusDensityParity U σ) :
    ∃ (f : IndicatorFilling (latticeArea basis)) (W : VectorMeasure (Torus basis) Plane),
      IndicatorFilling.project (latticeArea basis) f = σ ∧ IsFiniteMeasure W.variation ∧
      (∀ ω : SmoothTorusOneForm basis, areaDensityBoundary ω.val ω.property f.val =
        vectorMeasureOneFormEval W ω.val) ∧ W.variation.real univ ≤ U.variation.real univ := by
  obtain ⟨u, hu, hσ⟩ := hσ
  have hU (ω : SmoothTorusOneForm basis) :
      areaDensityBoundary ω.val ω.property u = vectorMeasureOneFormEval U ω.val := by
    rw [hu.2 ω.val ω.property, hZero]
    simp [latticeReferenceEval]
  obtain ⟨W, hWfin, hW, hm⟩ := exists_torusAreaDensityParityBoundary_mass_le u U hU
  exact ⟨densityParityFilling u hu.1, W, hσ, hWfin, hW, hm⟩

/-- The mass of the parity filling's boundary is a lower bound for
every finite-mass representative of the same parity at zero winding. -/
theorem parityFilling_boundaryMass_le_of_zero_label (U W : VectorMeasure (Torus basis) Plane)
    [IsFiniteMeasure U.variation] [IsFiniteMeasure W.variation] (hZero : U univ = 0)
    (f : IndicatorFilling (latticeArea basis))
    (hU : HasTorusDensityParity U (IndicatorFilling.project (latticeArea basis) f))
    (hW : ∀ ω : SmoothTorusOneForm basis, areaDensityBoundary ω.val ω.property f.val =
      vectorMeasureOneFormEval W ω.val) : W.variation.real univ ≤ U.variation.real univ := by
  obtain ⟨e, V, he, hVfin, hV, hMass⟩ := exists_parityFilling_boundary_of_zero_label U hZero hU
  let _ := hVfin
  rcases (IndicatorFilling.project_eq_iff (latticeArea basis)).mp he with h | h
  · have hEq : V = W := by
      apply torusVectorMeasure_ext_of_smooth_tests
      intro ω hω
      rw [← hV ⟨ω, hω⟩, ← hW ⟨ω, hω⟩, h]
    rwa [hEq] at hMass
  · have hEq : V = -W := by
      apply torusVectorMeasure_ext_of_smooth_tests
      intro ω hω
      rw [← hV ⟨ω, hω⟩, h, areaDensityBoundary_complement f ⟨ω, hω⟩,
        hW ⟨ω, hω⟩, vectorMeasureOneFormEval_neg]
    rwa [hEq, VectorMeasure.variation_neg] at hMass

end MinMax.FlatTorus
