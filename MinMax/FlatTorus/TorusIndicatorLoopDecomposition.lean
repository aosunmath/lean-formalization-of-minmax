import MinMax.FlatTorus.RegularFourierBoundaryLoops
import MinMax.FlatTorus.TorusIndicatorFourierApproximation

/-!
# Simple-loop decomposition of finite-boundary indicators

Strict Fourier level approximation and the finite loop representation
of each regular boundary give a mass-additive simple-loop representation
of the limiting indicator boundary in the flat area normalization.
-/

namespace MinMax.FlatTorus

open Filter MeasureTheory Set Topology
open scoped ENNReal NNReal

variable {basis : LatticeBasis}

private theorem isRegularFourierLevel_fourierThreshold {P : LatticePolygon basis}
    (f : P.continuousRealFourierSpace) {t : ℝ} (h : IsRegularFourierLevel f t) :
    IsRegularFourierLevel (P.fourierThreshold f t) 0 := by
  intro x hx
  have hLevel : f.val x = t := (sub_eq_zero.mp (show t - f.val x = 0 from hx)).symm
  obtain ⟨p, rfl⟩ := QuotientAddGroup.mk_surjective x
  have he : testDerivative (P.fourierThreshold f t).val (p : Torus basis) =
      -testDerivative f.val (p : Torus basis) := by
    rw [testDerivative_coe]
    exact ((hasFDerivAt_testDerivative (P.contDiff_continuousRealFourierSpace f) p).const_sub t).fderiv
  rw [he, neg_ne_zero]
  exact h _ hLevel

private theorem mass_smul_nonneg {a : ℝ} (ha : 0 ≤ a) (U : VectorMeasure (Torus basis) Plane) :
    (a • U).variation.real univ = a * U.variation.real univ := by
  rw [VectorMeasure.variation_smul, Measure.real_def, Measure.smul_apply]
  change ((↑‖a‖₊ : ℝ≥0∞) * U.variation univ).toReal = a * (U.variation univ).toReal
  rw [ENNReal.toReal_mul, ENNReal.coe_toReal, coe_nnnorm, Real.norm_eq_abs, abs_of_nonneg ha]

set_option maxHeartbeats 1100000 in
/-- A finite distributional boundary of a normalized indicator has a mass-additive
simple-loop representation after converting to flat area. -/
theorem exists_mass_additive_simpleLoopFamily_of_indicatorBoundary
    (u : IndicatorFilling (latticeProbability basis)) (U : VectorMeasure (Torus basis) Plane)
    [IsFiniteMeasure U.variation]
    (hU : ∀ ω : SmoothTorusOneForm basis, densityBoundaryTrace basis u.val ω =
      vectorMeasureOneFormEval U ω.val) :
    let V := |signedLatticeArea basis| • U
    ∃ D : SupportedLoopFamily (univ : Set (Torus basis)), D.Represents V ∧
      D.totalLength = V.variation.real univ := by
  obtain ⟨P, f, t, hReg, hStrong, hMass⟩ := exists_seq_strict_regularFourierThresholdApproximation u U hU
  let a := |signedLatticeArea basis|
  have ha : 0 < a := abs_pos.mpr (signedLatticeArea_ne_zero basis)
  let g (n : ℕ) := (P n).fourierThreshold (f n) (t n)
  let W (n : ℕ) := (P n).fourierThresholdBoundary (f n) (t n)
  let V (n : ℕ) := (P n).fourierBoundaryVectorMeasure (g n)
  let Z := a • U
  let H (n : ℕ) := {x : Torus basis | (g n).val x = 0}
  have hRegG (n : ℕ) : IsRegularFourierLevel (g n) 0 :=
    isRegularFourierLevel_fourierThreshold (f n) (hReg n)
  have hScale (n : ℕ) : a • W n = V n := by
    change a • (a⁻¹ • V n) = V n
    rw [smul_smul, mul_inv_cancel₀ ha.ne', one_smul]
  have hF (n : ℕ) : ∃ D : SupportedLoopFamily (H n), Finite D.Index ∧ D.Represents (V n) ∧
      D.totalLength = (V n).variation.real univ := exists_finite_simpleLoopFamily_fourierBoundary (g n) (hRegG n)
  choose D _ hRep hLen using hF
  let _ : IsFiniteMeasure Z.variation := by
    change IsFiniteMeasure (a • U).variation
    rw [VectorMeasure.variation_smul]
    infer_instance
  have hLength : Tendsto (fun n => (D n).totalLength) atTop (𝓝 (Z.variation.real univ)) := by
    have hTarget : Z.variation.real univ = a * U.variation.real univ := mass_smul_nonneg ha.le U
    have hEq (n : ℕ) : (D n).totalLength = a * (W n).variation.real univ := by
      rw [hLen n, ← hScale n, mass_smul_nonneg ha.le]
    simpa only [hTarget, hEq] using hMass.const_mul a
  obtain ⟨R, hR⟩ := hLength.bddAbove_range
  have hB (n : ℕ) : (D n).totalLength ≤ (R.toNNReal : ℝ) :=
    (hR (mem_range_self n)).trans (Real.le_coe_toNNReal R)
  have hELength : Tendsto (fun n => ENNReal.ofReal (D n).totalLength) atTop (𝓝 (Z.variation univ)) := by
    have h := ENNReal.continuous_ofReal.continuousAt.tendsto.comp hLength
    simpa only [Function.comp_def, Measure.real_def, ENNReal.ofReal_toReal (measure_ne_top Z.variation univ)] using h
  have hWeak (ω : ContinuousOneForm basis) (hω : ContDiff ℝ 1 (fun p : Plane => ω (p : Torus basis))) :
      Tendsto (fun n => vectorMeasureOneFormEval (V n) ω) atTop (𝓝 (vectorMeasureOneFormEval Z ω)) := by
    let o : SmoothTorusOneForm basis := ⟨ω, hω⟩
    let uₙ (n : ℕ) := negativeFilling (latticeProbability basis) (g n).val
    have hCont : Continuous (fun z => densityBoundaryTrace basis z o) :=
      (continuous_apply o).comp (densityBoundaryTrace basis).continuous
    have h := (hCont.tendsto u.val).comp hStrong
    change Tendsto (fun n => densityBoundaryTrace basis (uₙ n) o) atTop
      (𝓝 (densityBoundaryTrace basis u.val o)) at h
    have hEval (n : ℕ) : densityBoundaryTrace basis (uₙ n) o = vectorMeasureOneFormEval (W n) ω :=
      (P n).densityBoundaryTrace_fourierThreshold (f n) (t n) o
    have hFix (n : ℕ) : vectorMeasureOneFormEval (V n) ω = a * vectorMeasureOneFormEval (W n) ω :=
      (congrArg (fun V => vectorMeasureOneFormEval V ω) (hScale n)).symm.trans
        (vectorMeasureOneFormEval_smul a _ _)
    rw [hU o] at h
    simp only [hEval] at h
    change Tendsto (fun n => vectorMeasureOneFormEval (W n) ω) atTop
      (𝓝 (vectorMeasureOneFormEval U ω)) at h
    simpa only [hFix, Z, vectorMeasureOneFormEval_smul] using h.const_mul a
  exact exists_mass_additive_simpleTorusLoopFamily_of_weak D hRep Z hB hELength hWeak

/-- Every finite distributional boundary of an indicator in flat area is a
mass-additive countable sum of simple torus loops. -/
theorem exists_mass_additive_simpleLoopFamily_of_areaIndicatorBoundary
    (u : IndicatorFilling (latticeArea basis)) (U : VectorMeasure (Torus basis) Plane)
    [IsFiniteMeasure U.variation]
    (hU : ∀ ω : SmoothTorusOneForm basis, areaDensityBoundary ω.val ω.property u.val =
      vectorMeasureOneFormEval U ω.val) :
    ∃ D : SupportedLoopFamily (univ : Set (Torus basis)), D.Represents U ∧
      D.totalLength = U.variation.real univ := by
  let a := |signedLatticeArea basis|
  have ha : a ≠ 0 := abs_ne_zero.mpr (signedLatticeArea_ne_zero basis)
  let v : IndicatorFilling (latticeProbability basis) := ⟨areaProbabilityDensity basis u.val, by
    filter_upwards [coeFn_areaProbabilityDensity u.val,
      u.property.filter_mono (ae_latticeArea_eq_probability basis).ge] with x he hx
    simpa only [he] using hx⟩
  let V := a⁻¹ • U
  let _ : IsFiniteMeasure V.variation := by
    change IsFiniteMeasure (a⁻¹ • U).variation
    rw [VectorMeasure.variation_smul]
    infer_instance
  have h := exists_mass_additive_simpleLoopFamily_of_indicatorBoundary v V (densityBoundaryTrace_of_flatArea _ U hU)
  change ∃ (D : SupportedLoopFamily (univ : Set (Torus basis))), D.Represents (a • V) ∧
    D.totalLength = (a • V).variation.real univ at h
  have he : a • V = U := by dsimp [V]; rw [smul_smul, mul_inv_cancel₀ ha, one_smul]
  rwa [he] at h

end MinMax.FlatTorus
