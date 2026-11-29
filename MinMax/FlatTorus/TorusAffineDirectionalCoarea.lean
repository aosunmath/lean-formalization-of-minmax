import MinMax.FlatTorus.TorusAffineThreshold
import MinMax.FlatTorus.TorusAreaNormalization
import MinMax.FlatTorus.TorusThresholdCoarea

/-!
# Coarea for affine thresholds with prescribed lattice winding

The phase-averaged corrected increments agree with the increments of
the unrounded density. Their limit gives the directional coarea bound,
which integrates over directions to bound total variation.
-/

namespace MinMax.FlatTorus

open Filter MeasureTheory Set Topology
open scoped ENNReal InnerProductSpace

variable {basis : LatticeBasis}

local instance (basis : LatticeBasis) : (latticeArea basis).IsAddRightInvariant := by
  unfold latticeArea
  infer_instance

/-- With physical flat area, the correction in the translation quotient is
exactly the affine height of the translation. -/
theorem tendsto_areaAffineDirectionalIncrement_projectionMass (z : lattice basis)
    (u : Lp ℝ 1 (latticeArea basis)) (U : VectorMeasure (Torus basis) Plane) [IsFiniteMeasure U.variation]
    (hU : ∀ ω : SmoothTorusOneForm basis, areaDensityBoundary ω.val ω.property u +
      (∫ q, ω.val q (z : Plane) ∂latticeProbability basis) = vectorMeasureOneFormEval U ω.val)
    (a : Plane) :
    let v := clockwiseQuarterTurn a
    Tendsto (fun t : ℝ => (∫ x, ‖u (x - ((t • v : Plane) : Torus basis)) - u x - latticeHeight z (t • v)‖
      ∂latticeArea basis) / ‖t‖) (𝓝[>] 0) (𝓝 ((vectorMeasureProjection a U).variation.real univ)) := by
  let d := |signedLatticeArea basis|
  let v := clockwiseQuarterTurn a
  let μ := latticeProbability basis
  let w := d • areaProbabilityDensity basis u
  have hd : 0 ≤ d := abs_nonneg _
  have hW (ω : SmoothTorusOneForm basis) : densityBoundaryTrace basis w ω +
      (∫ q, ω.val q (z : Plane) ∂μ) = vectorMeasureOneFormEval U ω.val := by
    simpa only [w, densityBoundaryTrace_smul, areaDensityBoundary_eq_normalized] using hU ω
  have hValues : (⇑w : Torus basis → ℝ) =ᵐ[μ] fun q => d * u q := by
    filter_upwards [Lp.coeFn_smul d (areaProbabilityDensity basis u), coeFn_areaProbabilityDensity u] with q hq hq'
    rw [hq, Pi.smul_apply, smul_eq_mul, hq']
  have h := tendsto_torusAffineDirectionalIncrement_projectionMass w U (z : Plane) hW a
  refine h.congr fun t => ?_
  congr 1
  let y := ((t • v : Plane) : Torus basis)
  have hShift : ∀ᵐ q ∂μ, w (q - y) = d * u (q - y) :=
    (measurePreserving_sub_right μ y).quasiMeasurePreserving.tendsto_ae hValues
  have hHeight : d * latticeHeight z (t • v) = -(t * ⟪a, (z : Plane)⟫_ℝ) := by
    rw [map_smul, smul_eq_mul, mul_left_comm, absArea_mul_latticeHeight_clockwiseQuarterTurn]
    ring
  change (∫ q, ‖w (q - y) - w q + t * ⟪a, (z : Plane)⟫_ℝ‖ ∂μ) =
    ∫ q, ‖u (q - y) - u q - latticeHeight z (t • v)‖ ∂(ENNReal.ofReal d • μ)
  rw [integral_smul_measure, ENNReal.toReal_ofReal hd, smul_eq_mul, ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [hShift, hValues] with q hq hq'
  change ‖w (q - y) - w q + t * ⟪a, (z : Plane)⟫_ℝ‖ =
    d * ‖u (q - y) - u q - latticeHeight z (t • v)‖
  have hNorm : ‖d * (u (q - y) - u q - latticeHeight z (t • v))‖ =
      d * ‖u (q - y) - u q - latticeHeight z (t • v)‖ := by
    rw [norm_mul, Real.norm_of_nonneg hd]
  rw [hq, show w q = d * u q from hq', ← hNorm]
  congr 1
  linear_combination hHeight

private theorem ofReal_affineTranslateQuotient_eq_lintegral (z : lattice basis)
    {u : Lp ℝ 1 (latticeArea basis)} {g : Torus basis → ℝ}
    (hg : (⇑u : Torus basis → ℝ) =ᵐ[latticeArea basis] g) (w : Plane) (t : ℝ) :
    ENNReal.ofReal ((∫ x, ‖u (x - (w : Torus basis)) - u x - latticeHeight z w‖ ∂latticeArea basis) / ‖t‖) =
      ENNReal.ofReal ‖t‖⁻¹ * ∫⁻ x, ENNReal.ofReal |g (x - (w : Torus basis)) - g x - latticeHeight z w|
        ∂latticeArea basis := by
  let μ := latticeArea basis
  let y := (w : Torus basis)
  have hu := L1.integrable_coeFn u
  have hSub : Integrable (fun x => u (x - y) - u x - latticeHeight z w) μ :=
    ((hu.comp_sub_right y).sub hu).sub (integrable_const _)
  have hShift : ∀ᵐ x ∂μ, u (x - y) = g (x - y) :=
    (measurePreserving_sub_right μ y).quasiMeasurePreserving.tendsto_ae hg
  have hPoint : (fun x => ‖u (x - y) - u x - latticeHeight z w‖ₑ) =ᵐ[μ]
      (fun x => ENNReal.ofReal |g (x - y) - g x - latticeHeight z w|) := by
    filter_upwards [hShift, hg] with x hx hX
    rw [hx, show u x = g x from hX, ← Real.norm_eq_abs, ofReal_norm]
  change ENNReal.ofReal ((∫ x, ‖u (x - y) - u x - latticeHeight z w‖ ∂μ) / ‖t‖) = _
  rw [div_eq_inv_mul, ENNReal.ofReal_mul (inv_nonneg.mpr (norm_nonneg _)),
    ofReal_integral_norm_eq_lintegral_enorm hSub, lintegral_congr_ae hPoint]

private noncomputable def affineThresholdIncrement (z : lattice basis) (f : C(Torus basis, ℝ))
    (t : ℝ) (a : Plane) (s : ℝ) : ℝ≥0∞ :=
  let w := t • clockwiseQuarterTurn a
  ENNReal.ofReal ‖t‖⁻¹ * ∫⁻ q, ENNReal.ofReal |affineThresholdValue z f s (q - (w : Torus basis)) -
    affineThresholdValue z f s q - latticeHeight z w| ∂latticeArea basis

private theorem measurable_affineThresholdIncrement (z : lattice basis) (f : C(Torus basis, ℝ)) (t : ℝ) :
    Measurable (fun p : Plane × ℝ => affineThresholdIncrement z f t p.1 p.2) := by
  let w (p : (Plane × ℝ) × Torus basis) : Plane := t • clockwiseQuarterTurn p.1.1
  have hW : Continuous w := (continuous_const (y := t)).smul
    (continuous_clockwiseQuarterTurn.comp (continuous_fst.comp continuous_fst))
  let shift (p : (Plane × ℝ) × Torus basis) : Torus basis := p.2 - (w p : Torus basis)
  have hShift : Continuous shift := continuous_snd.sub (QuotientAddGroup.continuous_mk.comp hW)
  let phase (p : (Plane × ℝ) × Torus basis) := p.1.2
  have hPhase : Measurable phase := measurable_snd.comp measurable_fst
  have hAff := measurable_affineThresholdValue_uncurry z f
  have hHeight : Measurable (fun p => latticeHeight z (w p)) :=
    ((latticeHeight z).continuous_of_finiteDimensional.comp hW).measurable
  have hIntegrand : Measurable (fun p : (Plane × ℝ) × Torus basis =>
      ENNReal.ofReal |affineThresholdValue z f (phase p) (shift p) -
        affineThresholdValue z f (phase p) p.2 - latticeHeight z (w p)|) := by
    simpa only [Function.uncurry, Function.comp_apply, Pi.sub_apply, Real.norm_eq_abs] using
      (((hAff.comp (hPhase.prodMk hShift.measurable)).sub (hAff.comp (hPhase.prodMk measurable_snd))).sub
        hHeight).norm.ennreal_ofReal
  exact measurable_const.mul hIntegrand.lintegral_prod_right'

private noncomputable def affineCoareaStep (n : ℕ) : ℝ := 1 / ((n : ℝ) + 1)

private theorem tendsto_affineCoareaStep : Tendsto affineCoareaStep atTop (𝓝[>] (0 : ℝ)) := by
  apply tendsto_nhdsWithin_iff.mpr
  exact ⟨tendsto_one_div_add_atTop_nhds_zero_nat, Eventually.of_forall fun n => by
    change 0 < affineCoareaStep n
    dsimp [affineCoareaStep]
    positivity⟩

private theorem tendsto_affineThresholdIncrement (z : lattice basis) (f : C(Torus basis, ℝ)) (s : ℝ)
    (W : VectorMeasure (Torus basis) Plane) [IsFiniteMeasure W.variation]
    (hW : ∀ ω : SmoothTorusOneForm basis, areaDensityBoundary ω.val ω.property (affineThresholdDensity z f s) +
      (∫ q, ω.val q (z : Plane) ∂latticeProbability basis) = vectorMeasureOneFormEval W ω.val)
    (a : Plane) : Tendsto (fun n => affineThresholdIncrement z f (affineCoareaStep n) a s) atTop
      (𝓝 (ENNReal.ofReal ((vectorMeasureProjection a W).variation.real univ))) := by
  have h := (tendsto_areaAffineDirectionalIncrement_projectionMass z (affineThresholdDensity z f s) W hW a).comp
    tendsto_affineCoareaStep
  have hN := (ENNReal.continuous_ofReal.tendsto _).comp h
  refine hN.congr fun n => ?_
  exact ofReal_affineTranslateQuotient_eq_lintegral z (ae_affineThresholdDensity z f s) _ _

private theorem lintegral_affineThresholdIncrement_eq (z : lattice basis) (f : C(Torus basis, ℝ))
    (t : ℝ) (a : Plane) :
    let μ := latticeArea basis
    let u := ContinuousMap.toLp 1 μ ℝ f
    let w := t • clockwiseQuarterTurn a
    (∫⁻ s, affineThresholdIncrement z f t a s ∂(volume.restrict (Ioc 0 1))) =
      ENNReal.ofReal ((∫ x, ‖u (x - (w : Torus basis)) - u x - latticeHeight z w‖ ∂μ) / ‖t‖) := by
  intro μ u w
  rw [ofReal_affineTranslateQuotient_eq_lintegral z (ContinuousMap.coeFn_toLp (p := 1) (𝕜 := ℝ) μ f)]
  change (∫⁻ s, ENNReal.ofReal ‖t‖⁻¹ * ∫⁻ q, ENNReal.ofReal |affineThresholdValue z f s (q - (w : Torus basis)) -
    affineThresholdValue z f s q - latticeHeight z w| ∂μ ∂(volume.restrict (Ioc 0 1))) = _
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_affineThresholdValue_translate]

set_option maxHeartbeats 1300000 in
/-- Affine coarea bounds the average mass of the rounded boundary measures
by the unrounded mass whenever the boundary identity is available off a
countable exceptional set. Set the boundary measure to zero on that set. -/
theorem torusAffineCoarea_of_thresholdBoundaries (z : lattice basis) (f : C(Torus basis, ℝ))
    (U : VectorMeasure (Torus basis) Plane) [IsFiniteMeasure U.variation]
    (hU : ∀ ω : SmoothTorusOneForm basis,
      areaDensityBoundary ω.val ω.property (ContinuousMap.toLp 1 (latticeArea basis) ℝ f) +
        (∫ q, ω.val q (z : Plane) ∂latticeProbability basis) = vectorMeasureOneFormEval U ω.val)
    (W : ℝ → VectorMeasure (Torus basis) Plane) [hFinite : ∀ s, IsFiniteMeasure (W s).variation]
    {bad : Set ℝ} (hBad : bad.Countable) (hZero : ∀ s ∈ bad, W s = 0)
    (hW : ∀ s ∉ bad, ∀ ω : SmoothTorusOneForm basis,
      areaDensityBoundary ω.val ω.property (affineThresholdDensity z f s) +
        (∫ q, ω.val q (z : Plane) ∂latticeProbability basis) = vectorMeasureOneFormEval (W s) ω.val) :
    Measurable (fun s => (W s).variation univ) ∧
      (∫⁻ s, (W s).variation univ ∂(volume.restrict (Ioc 0 1))) ≤ U.variation univ := by
  classical
  let ν := (volume : Measure ℝ).restrict (Ioc 0 1)
  let D (n : ℕ) (p : Plane × ℝ) :=
    if p.2 ∈ bad then 0 else affineThresholdIncrement z f (affineCoareaStep n) p.1 p.2
  let A (p : Plane × ℝ) := ENNReal.ofReal ((vectorMeasureProjection p.1 (W p.2)).variation.real univ)
  have hD (n : ℕ) : Measurable (D n) := Measurable.ite (hBad.measurableSet.preimage measurable_snd)
    measurable_const (measurable_affineThresholdIncrement z f (affineCoareaStep n))
  have hLim (p : Plane × ℝ) : Tendsto (fun n => D n p) atTop (𝓝 (A p)) := by
    by_cases hs : p.2 ∈ bad
    · simpa only [D, A, ite_eq_left hs, hZero p.2 hs, map_zero, VectorMeasure.variation_zero,
        measureReal_def, Measure.coe_zero, Pi.zero_apply, ENNReal.toReal_zero, ENNReal.ofReal_zero] using
        (tendsto_const_nhds : Tendsto (fun _ : ℕ => (0 : ℝ≥0∞)) atTop (𝓝 0))
    · simpa only [D, A, ite_eq_right hs] using
        @tendsto_affineThresholdIncrement basis z f p.2 (W p.2) (hFinite p.2) (hW p.2 hs) p.1
  have hMeas : Measurable A := measurable_of_tendsto_metrizable hD (tendsto_pi_nhds.mpr hLim)
  apply torusCoarea_of_projected_boundaryMass ν U W hMeas
  intro a
  let F (n : ℕ) := fun s => D n (a, s)
  have hF (n : ℕ) : Measurable (F n) := (hD n).comp (measurable_prodMk_left (x := a) (β := ℝ))
  have hBadNull : ∀ᵐ s ∂ν, s ∉ bad := ae_restrict_of_ae
    (ae_iff.mpr (by simpa using hBad.measure_zero (volume : Measure ℝ)))
  let M := ENNReal.ofReal ((vectorMeasureProjection a U).variation.real univ)
  have hTotal : Tendsto (fun n => ∫⁻ s, F n s ∂ν) atTop (𝓝 M) := by
    have h := (tendsto_areaAffineDirectionalIncrement_projectionMass z
      (ContinuousMap.toLp 1 (latticeArea basis) ℝ f) U hU a).comp tendsto_affineCoareaStep
    refine ((ENNReal.continuous_ofReal.tendsto _).comp h).congr fun n => ?_
    refine (lintegral_affineThresholdIncrement_eq z f (affineCoareaStep n) a).symm.trans ?_
    exact lintegral_congr_ae (hBadNull.mono fun s hs => by simp only [F, D, ite_eq_right hs])
  change (∫⁻ s, A (a, s) ∂ν) ≤ M
  calc
    _ = ∫⁻ s, liminf (fun n => F n s) atTop ∂ν := lintegral_congr fun s => (hLim (a, s)).liminf_eq.symm
    _ ≤ liminf (fun n => ∫⁻ s, F n s ∂ν) atTop := lintegral_liminf_le hF
    _ = _ := hTotal.liminf_eq

/-- An affine rounding phase can be chosen off a countable exceptional set
with the sum of its boundary mass and weighted approximation error bounded
by the corresponding averaged quantities, up to any positive error. -/
theorem exists_affineThreshold_penalizedMass_lt (z : lattice basis) (f : C(Torus basis, ℝ))
    (u : Lp ℝ 1 (latticeArea basis))
    (hu : ∀ᵐ q ∂latticeArea basis, ∃ k : ℤ, u q - latticeSawtoothFunction basis (z : Plane) q = k)
    (W : ℝ → VectorMeasure (Torus basis) Plane) (hMeas : Measurable (fun s => (W s).variation univ))
    {bad : Set ℝ} (hBad : bad.Countable) {mass weight : ℝ≥0∞} (hMassFin : mass ≠ ⊤)
    (hWeight : weight ≠ ⊤) (hMass : (∫⁻ s, (W s).variation univ ∂(volume.restrict (Ioc 0 1))) ≤ mass)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ s ∈ Ioc (0 : ℝ) 1, s ∉ bad ∧ (W s).variation univ +
      weight * ENNReal.ofReal ‖affineThresholdDensity z f s - u‖ <
        mass + weight * ENNReal.ofReal ‖ContinuousMap.toLp 1 (latticeArea basis) ℝ f - u‖ + ENNReal.ofReal ε := by
  let ν := (volume : Measure ℝ).restrict (Ioc 0 1)
  let E (s : ℝ) := ENNReal.ofReal ‖affineThresholdDensity z f s - u‖
  let B := mass + weight * ENNReal.ofReal ‖ContinuousMap.toLp 1 (latticeArea basis) ℝ f - u‖
  have hFin : B ≠ ⊤ := ENNReal.add_ne_top.mpr ⟨hMassFin, ENNReal.mul_ne_top hWeight ENNReal.ofReal_ne_top⟩
  have hMean : (∫⁻ s, (W s).variation univ + weight * E s ∂ν) ≤ B := by
    rw [lintegral_add_left hMeas, lintegral_const_mul' _ _ hWeight]
    dsimp only [E, ν]
    rw [lintegral_affineThresholdDensity_dist z f u hu]
    exact add_le_add hMass le_rfl
  by_contra! hNo
  have hGood : ∀ᵐ s ∂ν, s ∉ bad := ae_restrict_of_ae
    (ae_iff.mpr (by simpa using hBad.measure_zero (volume : Measure ℝ)))
  have hLower : (∫⁻ _s, B + ENNReal.ofReal ε ∂ν) ≤ ∫⁻ s, (W s).variation univ + weight * E s ∂ν := by
    apply lintegral_mono_ae
    filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Ioc, hGood] with s hs hGoodS
    exact hNo s hs hGoodS
  rw [lintegral_const] at hLower
  have hProb : ν univ = 1 := by simp [ν, Measure.restrict_apply, Real.volume_Ioc]
  rw [hProb, mul_one] at hLower
  have h := ENNReal.toReal_mono hFin (hLower.trans hMean)
  rw [ENNReal.toReal_add hFin ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal hε.le] at h
  linarith

end MinMax.FlatTorus
