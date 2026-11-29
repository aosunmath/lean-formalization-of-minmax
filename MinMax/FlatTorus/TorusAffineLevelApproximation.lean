import MinMax.FlatTorus.RegularAffineLoopMeasures
import MinMax.FlatTorus.TorusAffineDirectionalCoarea
import MinMax.FlatTorus.TorusWindingFourierApproximation

/-!
# Strict approximation by regular affine levels

Selection by a penalty controls the rounded density error and the boundary
mass at the same phase. Weak convergence then gives the matching lower
mass bound needed to pass to a mass-additive simple-loop family.
-/

namespace MinMax.FlatTorus

open Filter MeasureTheory Set Topology
open scoped ENNReal

variable {basis : LatticeBasis} {P : LatticePolygon basis}

theorem latticeHeight_isLatticeIntegral (z : lattice basis) :
    IsLatticeIntegral basis (latticeHeight z).toContinuousLinearMap := by
  intro w
  obtain ⟨k, hk⟩ := latticeHeight_apply_lattice z w
  exact ⟨k, hk.symm⟩

set_option maxHeartbeats 1400000 in
/-- A sufficiently close smooth density has a regular rounding phase with
controlled density error and mass, given the signed boundary identity. -/
theorem exists_regularAffineThreshold_of_close (z : lattice basis) (f : P.continuousRealFourierSpace)
    (u : Lp ℝ 1 (latticeArea basis))
    (hu : ∀ᵐ q ∂latticeArea basis, ∃ k : ℤ, u q - latticeSawtoothFunction basis (z : Plane) q = k)
    (U : VectorMeasure (Torus basis) Plane) [IsFiniteMeasure U.variation]
    (hU : ∀ ω : SmoothTorusOneForm basis,
      areaDensityBoundary ω.val ω.property (ContinuousMap.toLp 1 (latticeArea basis) ℝ f.val) +
        (∫ q, ω.val q (z : Plane) ∂latticeProbability basis) = vectorMeasureOneFormEval U ω.val)
    {mass ε : ℝ} (hMass : U.variation.real univ ≤ mass) (hε : 0 < ε)
    (hClose : ‖ContinuousMap.toLp 1 (latticeArea basis) ℝ f.val - u‖ < ε / (2 * ((mass + ε) / ε)))
    (hBoundary : ∀ s : ℝ, IsRegularAffineFourierPhase f (latticeHeight z).toContinuousLinearMap s →
      ∀ ω : SmoothTorusOneForm basis,
        areaDensityBoundary ω.val ω.property (affineThresholdDensity z f.val s) +
          (∫ q, ω.val q (z : Plane) ∂latticeProbability basis) =
          vectorMeasureOneFormEval (affineLevelVectorMeasure f (latticeHeight z).toContinuousLinearMap
            (latticeHeight_isLatticeIntegral z) s) ω.val) :
    ∃ s : ℝ, IsRegularAffineFourierPhase f (latticeHeight z).toContinuousLinearMap s ∧
      ‖affineThresholdDensity z f.val s - u‖ < ε ∧
      (affineLevelVectorMeasure f (latticeHeight z).toContinuousLinearMap
        (latticeHeight_isLatticeIntegral z) s).variation.real univ < mass + ε := by
  classical
  let ℓ := (latticeHeight z).toContinuousLinearMap
  let hℓ := latticeHeight_isLatticeIntegral z
  obtain ⟨bad, hBad, hReg⟩ := P.exists_countable_avoiding_regularAffineFourierPhases f ℓ
  let W (s : ℝ) := if s ∈ bad then 0 else affineLevelVectorMeasure f ℓ hℓ s
  have hZero (s : ℝ) (hs : s ∈ bad) : W s = 0 := ite_eq_left hs
  have hEq (s : ℝ) (hs : s ∉ bad) : W s = affineLevelVectorMeasure f ℓ hℓ s := ite_eq_right hs
  let hFin (s : ℝ) : IsFiniteMeasure (W s).variation := by
    by_cases hs : s ∈ bad
    · rw [hZero s hs, VectorMeasure.variation_zero]
      infer_instance
    · rw [hEq s hs, variation_affineLevelVectorMeasure f ℓ hℓ (hReg s hs)]
      refine ⟨?_⟩
      rw [Measure.restrict_apply MeasurableSet.univ, univ_inter]
      exact measure_hausdorff_regularAffineFourierLevel_lt_top f ℓ hℓ (hReg s hs)
  have hW (s : ℝ) (hs : s ∉ bad) (ω : SmoothTorusOneForm basis) :
      areaDensityBoundary ω.val ω.property (affineThresholdDensity z f.val s) +
        (∫ q, ω.val q (z : Plane) ∂latticeProbability basis) = vectorMeasureOneFormEval (W s) ω.val := by
    rw [hEq s hs]
    exact hBoundary s (hReg s hs) ω
  obtain ⟨hMeas, hAvg⟩ := torusAffineCoarea_of_thresholdBoundaries z f.val U hU W hBad hZero hW
  have hM : 0 ≤ mass := measureReal_nonneg.trans hMass
  let r := (mass + ε) / ε
  have hr : 0 < r := div_pos (add_pos_of_nonneg_of_pos hM hε) hε
  have hAvg' : (∫⁻ s, (W s).variation univ ∂(volume.restrict (Ioc 0 1))) ≤ ENNReal.ofReal mass := by
    apply hAvg.trans
    have h := ENNReal.ofReal_le_ofReal hMass
    rwa [Measure.real_def, ENNReal.ofReal_toReal (measure_ne_top U.variation univ)] at h
  obtain ⟨s, _, hs, hSel⟩ := exists_affineThreshold_penalizedMass_lt z f.val u hu W hMeas hBad
    (mass := ENNReal.ofReal mass) (weight := ENNReal.ofReal r) ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top
    hAvg' (show 0 < ε / 2 by positivity)
  let e := ‖ContinuousMap.toLp 1 (latticeArea basis) ℝ f.val - u‖
  have hClose' : r * e < ε / 2 := by
    have he : e < ε / (2 * r) := hClose
    have h := (lt_div_iff₀ (by positivity : 0 < 2 * r)).mp he
    linarith
  have hBudget : ENNReal.ofReal mass + ENNReal.ofReal r * ENNReal.ofReal e + ENNReal.ofReal (ε / 2) ≤
      ENNReal.ofReal (mass + ε) := by
    rw [← ENNReal.ofReal_mul hr.le, ← ENNReal.ofReal_add hM (mul_nonneg hr.le (norm_nonneg _)),
      ← ENNReal.ofReal_add (add_nonneg hM (mul_nonneg hr.le (norm_nonneg _))) (by positivity)]
    exact ENNReal.ofReal_le_ofReal (by linarith)
  have hPen := hSel.trans_le hBudget
  have hMassTop := measure_ne_top (W s).variation univ
  have hErrTop : ENNReal.ofReal r * ENNReal.ofReal ‖affineThresholdDensity z f.val s - u‖ ≠ ⊤ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top
  have hReal := (ENNReal.toReal_lt_toReal (ENNReal.add_ne_top.mpr ⟨hMassTop, hErrTop⟩) ENNReal.ofReal_ne_top).mpr hPen
  rw [ENNReal.toReal_add hMassTop hErrTop, ENNReal.toReal_mul, ENNReal.toReal_ofReal hr.le,
    ENNReal.toReal_ofReal (norm_nonneg _), ENNReal.toReal_ofReal (add_nonneg hM hε.le), ← Measure.real_def] at hReal
  refine ⟨s, hReg s hs, ?_, ?_⟩
  · by_contra! hNo
    have hMul := mul_le_mul_of_nonneg_left hNo hr.le
    have hR : r * ε = mass + ε := div_mul_cancel₀ _ hε.ne'
    linarith [measureReal_nonneg (μ := (W s).variation) (s := univ)]
  · rw [← hEq s hs]
    linarith [mul_nonneg hr.le (norm_nonneg (affineThresholdDensity z f.val s - u))]

set_option maxHeartbeats 1600000 in
/-- The regular affine boundary identity supplies a mass-additive countable
simple-loop representation for a finite boundary with integral winding. -/
theorem exists_mass_additive_simpleLoopFamily_of_windingDensityBoundary_of_affineIdentity
    (z : lattice basis) (u : Lp ℝ 1 (latticeArea basis))
    (hu : ∀ᵐ q ∂latticeArea basis, ∃ k : ℤ, u q = k)
    (U : VectorMeasure (Torus basis) Plane) [IsFiniteMeasure U.variation]
    (hU : ∀ ω : SmoothTorusOneForm basis,
      areaDensityBoundary ω.val ω.property u + latticeReferenceEval (z : Plane) ω.val =
        vectorMeasureOneFormEval U ω.val)
    (hIdentity : ∀ (Q : LatticePolygon basis) (f : Q.continuousRealFourierSpace) (s : ℝ),
      IsRegularAffineFourierPhase f (latticeHeight z).toContinuousLinearMap s →
      ∀ ω : SmoothTorusOneForm basis,
        areaDensityBoundary ω.val ω.property (affineThresholdDensity z f.val s) +
          (∫ q, ω.val q (z : Plane) ∂latticeProbability basis) =
          vectorMeasureOneFormEval (affineLevelVectorMeasure f (latticeHeight z).toContinuousLinearMap
            (latticeHeight_isLatticeIntegral z) s) ω.val) :
    ∃ D : SupportedLoopFamily (univ : Set (Torus basis)), D.Represents U ∧
      D.totalLength = U.variation.real univ := by
  let ℓ := (latticeHeight z).toContinuousLinearMap
  let hℓ := latticeHeight_isLatticeIntegral z
  let v := u + latticeSawtoothDensity basis (z : Plane)
  let M := U.variation.real univ
  have hM : 0 ≤ M := measureReal_nonneg
  have hInt : ∀ᵐ q ∂latticeArea basis, ∃ k : ℤ, v q - latticeSawtoothFunction basis (z : Plane) q = k := by
    filter_upwards [hu, Lp.coeFn_add u (latticeSawtoothDensity basis (z : Plane)),
      ae_latticeSawtoothDensity basis (z : Plane)] with q hq hSum hSaw
    obtain ⟨k, hk⟩ := hq
    refine ⟨k, ?_⟩
    change (u + latticeSawtoothDensity basis (z : Plane)) q - latticeSawtoothFunction basis (z : Plane) q = (k : ℝ)
    rw [hSum, Pi.add_apply, hSaw, add_sub_cancel_right]
    exact hk
  obtain ⟨Q, g, V, hV, hApprox, hTrace, _, hUpper, _⟩ := exists_seq_strict_fourierDensityApproximation_winding z u U hU
  let _ : ∀ n, IsFiniteMeasure (V n).variation := hV
  let ε (n : ℕ) : ℝ := 1 / ((n : ℝ) + 1)
  have hε (n : ℕ) : 0 < ε n := by dsimp [ε]; positivity
  have hεLim : Tendsto ε atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hClose (n : ℕ) : ∃ j : ℕ,
      ‖ContinuousMap.toLp 1 (latticeArea basis) ℝ (g j).val - v‖ < ε n / (2 * ((M + ε n) / ε n)) := by
    have hPos : 0 < ε n / (2 * ((M + ε n) / ε n)) := by positivity
    simpa only [dist_eq_norm] using ((Metric.tendsto_nhds.mp hApprox) _ hPos).exists
  choose j hj using hClose
  have hSelect (n : ℕ) := exists_regularAffineThreshold_of_close z (g (j n)) v hInt (V (j n))
    (hTrace (j n)) (hUpper (j n)) (hε n) (hj n) (hIdentity _ (g (j n)))
  choose s hs hErr hMass using hSelect
  let W (n : ℕ) := affineLevelVectorMeasure (g (j n)) ℓ hℓ (s n)
  let H (n : ℕ) := affineFourierLevel (g (j n)) ℓ hℓ (s n)
  let _ (n : ℕ) : IsFiniteMeasure (W n).variation := by
    change IsFiniteMeasure (affineLevelVectorMeasure (g (j n)) ℓ hℓ (s n)).variation
    rw [variation_affineLevelVectorMeasure _ ℓ hℓ (hs n)]
    refine ⟨?_⟩
    rw [Measure.restrict_apply MeasurableSet.univ, univ_inter]
    exact measure_hausdorff_regularAffineFourierLevel_lt_top _ ℓ hℓ (hs n)
  have hSelected : Tendsto (fun n => affineThresholdDensity z (g (j n)).val (s n)) atTop (𝓝 v) := by
    apply tendsto_iff_dist_tendsto_zero.mpr
    simp only [dist_eq_norm]
    exact squeeze_zero (fun _ => norm_nonneg _) (fun n => (hErr n).le) hεLim
  have hWeak (ω : ContinuousOneForm basis) (hω : ContDiff ℝ 1 (fun p : Plane => ω (p : Torus basis))) :
      Tendsto (fun n => vectorMeasureOneFormEval (W n) ω) atTop (𝓝 (vectorMeasureOneFormEval U ω)) := by
    have hTarget : areaDensityBoundary ω hω v + (∫ q, ω q (z : Plane) ∂latticeProbability basis) =
        vectorMeasureOneFormEval U ω := by
      have he := hU ⟨ω, hω⟩
      change areaDensityBoundary ω hω u + latticeReferenceEval (z : Plane) ω = _ at he
      rw [latticeReferenceEval_eq_mean_add_areaDensityBoundary (z : Plane) ω hω] at he
      dsimp only [v]
      rw [map_add]
      linarith only [he]
    have hTerm (n : ℕ) : areaDensityBoundary ω hω (affineThresholdDensity z (g (j n)).val (s n)) +
        (∫ q, ω q (z : Plane) ∂latticeProbability basis) = vectorMeasureOneFormEval (W n) ω :=
      hIdentity _ (g (j n)) (s n) (hs n) ⟨ω, hω⟩
    have hTest := ((areaDensityBoundary ω hω).continuous.tendsto v).comp hSelected
    simpa only [Function.comp_apply, hTarget, hTerm] using
      hTest.add_const (∫ q, ω q (z : Plane) ∂latticeProbability basis)
  have hMassLimit : Tendsto (fun n => (W n).variation.real univ) atTop (𝓝 M) :=
    tendsto_torusVectorMeasure_mass_of_weak_of_upper W U (fun n => (hMass n).le)
      (by simpa only [add_zero] using hεLim.const_add M) hWeak
  have hFamily (n : ℕ) : ∃ D : SupportedLoopFamily (H n),
      D.Represents (W n) ∧ D.totalLength = (W n).variation.real univ := by
    obtain ⟨D, _, hRep, hLen⟩ := exists_finite_simpleLoopFamily_affineLevel (g (j n)) ℓ hℓ (hs n)
    exact ⟨D, hRep, hLen⟩
  choose D hRep hLen using hFamily
  have hLenLimit : Tendsto (fun n => (D n).totalLength) atTop (𝓝 M) := by
    simpa only [hLen] using hMassLimit
  obtain ⟨R, hR⟩ := hLenLimit.bddAbove_range
  have hBound (n : ℕ) : (D n).totalLength ≤ (R.toNNReal : ℝ) :=
    (hR (mem_range_self n)).trans (Real.le_coe_toNNReal R)
  have hLenENN : Tendsto (fun n => ENNReal.ofReal (D n).totalLength) atTop (𝓝 (U.variation univ)) := by
    have h := ENNReal.continuous_ofReal.continuousAt.tendsto.comp hLenLimit
    simpa only [Function.comp_def, M, Measure.real_def, ENNReal.ofReal_toReal (measure_ne_top U.variation univ)] using h
  exact exists_mass_additive_simpleTorusLoopFamily_of_weak D hRep U hBound hLenENN hWeak

end MinMax.FlatTorus
