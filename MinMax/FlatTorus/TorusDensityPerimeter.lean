import MinMax.FlatTorus.TorusParityMass

/-!
# Intrinsic perimeter in the torus density model

A uniform estimate on smooth periodic one-form tests gives a finite
vector-measure boundary. Its total variation is recovered by the same
unit tests, so the test bound has the sharp constant.
-/

namespace MinMax.FlatTorus

open MeasureTheory Set
open scoped ENNReal

variable {basis : LatticeBasis}

/-- A uniform boundary test estimate represents the boundary by a vector
measure with at most the same total mass. -/
theorem exists_torusAreaDensityBoundary_of_test_bound
    (u : Lp ℝ 1 (latticeArea basis)) {B : ℝ} (hB : 0 ≤ B)
    (hTest : ∀ ω : SmoothTorusOneForm basis, |areaDensityBoundary ω.val ω.property u| ≤ B * ‖ω.val‖) :
    ∃ U : VectorMeasure (Torus basis) Plane, IsFiniteMeasure U.variation ∧
      (∀ ω : SmoothTorusOneForm basis, areaDensityBoundary ω.val ω.property u =
        vectorMeasureOneFormEval U ω.val) ∧ U.variation.real univ ≤ B := by
  let a := |signedLatticeArea basis|
  have ha : 0 < a := abs_pos.mpr (signedLatticeArea_ne_zero basis)
  let v := areaProbabilityDensity basis u
  have hVar : TorusVariationBound v (B / a) := by
    apply torusVariationBound_of_densityBoundaryTrace (div_nonneg hB ha.le)
    intro ω
    have h := hTest ω
    rw [areaDensityBoundary_eq_normalized, abs_mul, abs_of_pos ha] at h
    rw [Real.norm_eq_abs, div_mul_eq_mul_div, le_div_iff₀ ha, mul_comm]
    exact h
  let d : Fin 2 → Plane := ![-coordinateVector 1, coordinateVector 0]
  have hDir (i : Fin 2) : TorusDirectionalVariationBound v (d i) (B / a * ‖d i‖) :=
    fun ψ hψ => hVar ψ hψ (d i)
  obtain ⟨V, hFin, hV⟩ := exists_torusDensityBoundary_of_directionalVariation v (fun i => B / a * ‖d i‖) hDir
  let := hFin
  let U := a • V
  let : IsFiniteMeasure U.variation := by
    change IsFiniteMeasure (a • V).variation
    rw [VectorMeasure.variation_smul]
    infer_instance
  have hU (ω : SmoothTorusOneForm basis) : areaDensityBoundary ω.val ω.property u =
      vectorMeasureOneFormEval U ω.val := by
    rw [areaDensityBoundary_eq_normalized, show U = a • V from rfl, vectorMeasureOneFormEval_smul]
    exact congrArg (a * ·) (hV ω)
  refine ⟨U, inferInstance, hU, ?_⟩
  apply torusVectorMeasure_variation_le_of_smooth_tests
  intro ω hω hUnit
  rw [← hU ⟨ω, hω⟩]
  exact (hTest ⟨ω, hω⟩).trans (mul_le_of_le_one_right hB (ContinuousMap.norm_le _ zero_le_one |>.mpr hUnit))

/-- The perimeter is the supremum of the boundary evaluations on one-forms
of pointwise norm at most one. Its value may be infinite. -/
noncomputable def torusAreaDensityPerimeter (u : Lp ℝ 1 (latticeArea basis)) : ℝ≥0∞ :=
  ⨆ ω : {ω : SmoothTorusOneForm basis // ∀ x, ‖ω.val x‖ ≤ 1},
    ENNReal.ofReal |areaDensityBoundary ω.val.val ω.val.property u|

/-- The perimeter defined by the smooth unit tests equals the total
variation of any finite vector-measure boundary. -/
theorem torusAreaDensityPerimeter_eq_variation_univ
    (u : Lp ℝ 1 (latticeArea basis)) (U : VectorMeasure (Torus basis) Plane) [IsFiniteMeasure U.variation]
    (hU : ∀ ω : SmoothTorusOneForm basis, areaDensityBoundary ω.val ω.property u =
      vectorMeasureOneFormEval U ω.val) : torusAreaDensityPerimeter u = U.variation univ := by
  have hUpper : torusAreaDensityPerimeter u ≤ U.variation univ := by
    apply iSup_le
    intro ω
    rw [hU ω.val, ← ENNReal.ofReal_toReal (measure_ne_top U.variation univ)]
    apply ENNReal.ofReal_le_ofReal
    simpa only [one_mul, Measure.real_def] using abs_vectorMeasureOneFormEval_le U ω.val.val.continuous.measurable ω.property
  have hFin : torusAreaDensityPerimeter u ≠ ∞ := ne_top_of_le_ne_top (measure_ne_top U.variation univ) hUpper
  have hLower : U.variation.real univ ≤ (torusAreaDensityPerimeter u).toReal := by
    apply torusVectorMeasure_variation_le_of_smooth_tests
    intro ω hω hn
    rw [← hU ⟨ω, hω⟩]
    have h := ENNReal.toReal_mono hFin (le_iSup
      (fun o : {ω : SmoothTorusOneForm basis // ∀ x, ‖ω.val x‖ ≤ 1} =>
        ENNReal.ofReal |areaDensityBoundary o.val.val o.val.property u|) ⟨⟨ω, hω⟩, hn⟩)
    simpa only [ENNReal.toReal_ofReal (abs_nonneg _)] using h
  exact hUpper.antisymm (by
    rw [← ENNReal.ofReal_toReal (measure_ne_top U.variation univ), ← ENNReal.ofReal_toReal hFin]
    exact ENNReal.ofReal_le_ofReal hLower)

/-- The test-defined perimeter is finite exactly when an integrable density
has a finite vector-measure boundary. -/
theorem torusAreaDensityPerimeter_ne_top_iff
    (u : Lp ℝ 1 (latticeArea basis)) : torusAreaDensityPerimeter u ≠ ∞ ↔
      ∃ U : VectorMeasure (Torus basis) Plane, IsFiniteMeasure U.variation ∧
        ∀ ω : SmoothTorusOneForm basis, areaDensityBoundary ω.val ω.property u =
          vectorMeasureOneFormEval U ω.val := by
  constructor
  · intro hFin
    let B := (torusAreaDensityPerimeter u).toReal
    have hUnit (η : SmoothTorusOneForm basis) (hη : ∀ x, ‖η.val x‖ ≤ 1) :
        |areaDensityBoundary η.val η.property u| ≤ B := by
      have h := ENNReal.toReal_mono hFin (le_iSup
        (fun o : {ω : SmoothTorusOneForm basis // ∀ x, ‖ω.val x‖ ≤ 1} =>
          ENNReal.ofReal |areaDensityBoundary o.val.val o.val.property u|) ⟨η, hη⟩)
      simpa only [B, ENNReal.toReal_ofReal (abs_nonneg _)] using h
    have hNorm (ω : SmoothTorusOneForm basis) : |areaDensityBoundary ω.val ω.property u| ≤ B * ‖ω.val‖ := by
      by_cases h : ω.val = 0
      · have he : areaDensityBoundary ω.val ω.property u = 0 := by
          rw [areaDensityBoundary_apply]
          simp [h, exteriorDerivativeCoefficient, testDerivative]
        rw [he, abs_zero]
        exact mul_nonneg ENNReal.toReal_nonneg (norm_nonneg ω.val)
      let r := ‖ω.val‖⁻¹
      have hω : 0 < ‖ω.val‖ := by
        by_contra! hz
        apply h
        apply ContinuousMap.ext
        intro x
        have hx := (ω.val.norm_coe_le_norm x).trans hz
        exact norm_eq_zero.mp (hx.antisymm (norm_nonneg _))
      have hr : 0 ≤ r := inv_nonneg.mpr hω.le
      let η : SmoothTorusOneForm basis := ⟨r • ω.val, contDiff_const.smul ω.property⟩
      have hη (x : Torus basis) : ‖η.val x‖ ≤ 1 := by
        change ‖r • ω.val x‖ ≤ 1
        rw [norm_smul, Real.norm_of_nonneg hr]
        exact (mul_le_mul_of_nonneg_left (ω.val.norm_coe_le_norm x) hr).trans_eq (inv_mul_cancel₀ hω.ne')
      have hScale (x : Torus basis) : exteriorDerivativeCoefficient η.val x =
          r * exteriorDerivativeCoefficient ω.val x := by
        simp only [η, exteriorDerivativeCoefficient, ContinuousMap.coe_smul,
          testDerivative_smul ω.property, smul_apply, smul_eq_mul, mul_sub]
      have hScaleBd : areaDensityBoundary η.val η.property u = r * areaDensityBoundary ω.val ω.property u := by
        rw [areaDensityBoundary_apply, areaDensityBoundary_apply, ← integral_const_mul]
        simp_rw [hScale, mul_left_comm (u _)]
      have hBound := hUnit η hη
      rw [hScaleBd, abs_mul, abs_of_nonneg hr] at hBound
      change ‖ω.val‖⁻¹ * |areaDensityBoundary ω.val ω.property u| ≤ B at hBound
      exact (inv_mul_le_iff₀ hω).mp hBound |>.trans_eq (mul_comm _ _)
    obtain ⟨U, hUfin, hU, _⟩ := exists_torusAreaDensityBoundary_of_test_bound u ENNReal.toReal_nonneg hNorm
    exact ⟨U, hUfin, hU⟩
  · rintro ⟨U, hUfin, hU⟩
    let := hUfin
    rw [torusAreaDensityPerimeter_eq_variation_univ u U hU]
    exact measure_ne_top _ _

end MinMax.FlatTorus
