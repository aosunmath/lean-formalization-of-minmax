import MinMax.FlatTorus.TorusVectorMeasureCompactness
import Mathlib.MeasureTheory.Function.ContinuousMapDense
import Mathlib.MeasureTheory.Integral.Regular
import Mathlib.MeasureTheory.Measure.Prokhorov
import Mathlib.MeasureTheory.Measure.LevyProkhorovMetric

/-!
# Weak limits of torus variation measures

Uniformly bounded finite families of variation measures admit one common weakly
convergent subsequence.  The limiting variation of a weak vector-measure limit
is then dominated by the weak limit of the variations.
-/

namespace MinMax.FlatTorus

open Filter Function MeasureTheory Set Topology
open scoped ENNReal NNReal

variable {basis : LatticeBasis}

/-- Regard the finite variation of a torus vector measure as a `FiniteMeasure`. -/
noncomputable def torusVariationFiniteMeasure (U : VectorMeasure (Torus basis) Plane)
    [IsFiniteMeasure U.variation] : FiniteMeasure (Torus basis) :=
  ⟨U.variation, inferInstance⟩

@[simp]
theorem coe_torusVariationFiniteMeasure (U : VectorMeasure (Torus basis) Plane)
    [IsFiniteMeasure U.variation] :
    (torusVariationFiniteMeasure U : Measure (Torus basis)) = U.variation :=
  rfl

/-- A uniformly bounded finite family of finite torus measures has a single
subsequence along which every member of the family converges weakly. -/
theorem exists_subseq_finiteMeasure_weak_finite {ι : Type*} [Finite ι]
    (μ : ι → ℕ → FiniteMeasure (Torus basis)) (C : ℝ≥0)
    (hμ : ∀ i n, (μ i n).mass ≤ C) :
    ∃ (ν : ι → FiniteMeasure (Torus basis)) (k : ℕ → ℕ), StrictMono k ∧
      ∀ i, Tendsto (fun n => μ i (k n)) atTop (𝓝 (ν i)) := by
  let K : Set ℝ≥0 := Icc 0 C
  let _ : CompactSpace K := isCompact_iff_compactSpace.mp isCompact_Icc
  let x : ℕ → ι → K × ProbabilityMeasure (Torus basis) := fun n i =>
    (⟨(μ i n).mass, ⟨by positivity, hμ i n⟩⟩, (μ i n).normalize)
  obtain ⟨a, k, hk, ha⟩ := CompactSpace.tendsto_subseq x
  let ν : ι → FiniteMeasure (Torus basis) := fun i =>
    (a i).1.1 • (a i).2.toFiniteMeasure
  refine ⟨ν, k, hk, fun i => ?_⟩
  have hi : Tendsto (fun n => x (k n) i) atTop (𝓝 (a i)) :=
    tendsto_pi_nhds.mp ha i
  have hfst : Tendsto (fun n => (x (k n) i).1) atTop (𝓝 (a i).1) :=
    (continuous_fst.tendsto (a i)).comp hi
  have hm : Tendsto (fun n => (x (k n) i).1.1) atTop (𝓝 (a i).1.1) :=
    (continuous_subtype_val.tendsto (a i).1).comp hfst
  have hsnd : Tendsto (fun n => (x (k n) i).2) atTop (𝓝 (a i).2) :=
    (continuous_snd.tendsto (a i)).comp hi
  have hp : Tendsto (fun n => (x (k n) i).2.toFiniteMeasure) atTop
      (𝓝 (a i).2.toFiniteMeasure) :=
    (ProbabilityMeasure.toFiniteMeasure_continuous.tendsto (a i).2).comp hsnd
  have hprod := hm.smul hp
  change Tendsto
    (fun n => (μ i (k n)).mass • (μ i (k n)).normalize.toFiniteMeasure) atTop
    (𝓝 ((a i).1.1 • (a i).2.toFiniteMeasure)) at hprod
  change Tendsto (fun n => μ i (k n)) atTop
    (𝓝 ((a i).1.1 • (a i).2.toFiniteMeasure))
  convert hprod using 1
  funext n
  exact (μ i (k n)).self_eq_mass_smul_normalize

/-- Simultaneous weak extraction for the variations of a finite family of
torus vector-measure sequences. -/
theorem exists_subseq_torusVectorMeasure_variations_weak_finite {ι : Type*} [Finite ι]
    (U : ι → ℕ → VectorMeasure (Torus basis) Plane)
    [∀ i n, IsFiniteMeasure (U i n).variation] {C : ℝ≥0}
    (hU : ∀ i n, (U i n).variation univ ≤ (C : ℝ≥0∞)) :
    ∃ (ν : ι → FiniteMeasure (Torus basis)) (k : ℕ → ℕ), StrictMono k ∧
      ∀ i, Tendsto (fun n => torusVariationFiniteMeasure (U i (k n))) atTop (𝓝 (ν i)) := by
  refine exists_subseq_finiteMeasure_weak_finite
    (fun i n => torusVariationFiniteMeasure (U i n)) C ?_
  intro i n
  rw [← ENNReal.coe_le_coe, FiniteMeasure.ennreal_mass]
  simpa only [coe_torusVariationFiniteMeasure] using hU i n

/-- A bounded sequence of torus vector measures has a subsequence whose
variation measures converge in the genuine weak topology of `FiniteMeasure`. -/
theorem exists_subseq_torusVectorMeasure_variation_weak
    (U : ℕ → VectorMeasure (Torus basis) Plane)
    [∀ n, IsFiniteMeasure (U n).variation] {C : ℝ≥0}
    (hU : ∀ n, (U n).variation univ ≤ (C : ℝ≥0∞)) :
    ∃ (ν : FiniteMeasure (Torus basis)) (k : ℕ → ℕ), StrictMono k ∧
      Tendsto (fun n => torusVariationFiniteMeasure (U (k n))) atTop (𝓝 ν) := by
  obtain ⟨ν, k, hk, hν⟩ :=
    exists_subseq_torusVectorMeasure_variations_weak_finite
      (ι := Fin 1) (fun _ => U) (fun _ n => hU n)
  exact ⟨ν 0, k, hk, hν 0⟩

/-- Comparison against all nonnegative continuous weights determines the
order of finite Borel measures on the torus. -/
theorem measure_le_of_integral_continuous_nonneg_le
    (μ ν : Measure (Torus basis)) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (h : ∀ η : C(Torus basis, ℝ), (∀ q, 0 ≤ η q) →
      ∫ q, η q ∂μ ≤ ∫ q, η q ∂ν) :
    μ ≤ ν := by
  have hOpen (G : Set (Torus basis)) (hG : IsOpen G) : μ G ≤ ν G := by
    rw [hG.measure_eq_biSup_integral_continuous μ]
    simp only [iSup_le_iff]
    intro f hf hZero hNonneg hOne
    exact (ENNReal.ofReal_le_ofReal (h ⟨f, hf⟩ hNonneg)).trans
      (integral_le_measure (fun q _ => hOne q) (fun q hq => (hZero hq).le))
  rw [Measure.le_iff]
  intro s hs
  apply le_of_forall_gt
  intro r hr
  obtain ⟨G, hsG, hG, hνG⟩ := s.exists_isOpen_lt_of_lt r hr
  exact (measure_mono hsG).trans_lt ((hOpen G hG).trans_lt hνG)

/-- A pointwise continuous weight gives the corresponding sharp variation
bound for one-form evaluation. -/
theorem abs_vectorMeasureOneFormEval_le_integral
    (U : VectorMeasure (Torus basis) Plane) [IsFiniteMeasure U.variation]
    (η : C(Torus basis, ℝ)) (hη : ∀ q, 0 ≤ η q)
    (ω : ContinuousOneForm basis) (hω : ∀ q, ‖ω q‖ ≤ η q) :
    |vectorMeasureOneFormEval U ω| ≤ ∫ q, η q ∂U.variation := by
  obtain ⟨g, hg, hgI, hDensity, hgn⟩ := exists_planeVectorMeasure_polar U
  have hηI : Integrable (η : Torus basis → ℝ) U.variation :=
    η.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hA (q : Torus basis) : ‖ω q‖ ≤ ‖η‖ :=
    (hω q).trans (by
      simpa only [Real.norm_eq_abs, abs_of_nonneg (hη q)] using η.norm_coe_le_norm q)
  have hMeas : AEStronglyMeasurable (fun q => ω q (g q)) U.variation :=
    (continuous_fst.clm_apply continuous_snd).comp_aestronglyMeasurable
      (ω.continuous.aestronglyMeasurable.prodMk hg.aestronglyMeasurable)
  have hBound : ∀ᵐ q ∂U.variation, ‖ω q (g q)‖ ≤ η q := by
    filter_upwards [hgn] with q hq
    exact ((ω q).le_opNorm (g q)).trans (by rw [hq, mul_one]; exact hω q)
  have hEvalI : Integrable (fun q => ω q (g q)) U.variation := hηI.mono' hMeas hBound
  rw [vectorMeasureOneFormEval_eq_integral_of_density hg hgI hDensity
    ω.continuous.measurable hA, ← Real.norm_eq_abs]
  refine (norm_integral_le_integral_norm _).trans ?_
  apply integral_mono_ae
  · exact hEvalI.norm
  · exact hηI
  · exact hBound

private theorem exists_seq_torusContinuous_tendsto_ae
    {μ : Measure (Torus basis)} [IsFiniteMeasure μ]
    {g : Torus basis → Plane} (hg : Integrable g μ) :
    ∃ f : ℕ → C(Torus basis, Plane),
      ∀ᵐ q ∂μ, Tendsto (fun n => f n q) atTop (𝓝 (g q)) := by
  let G := (memLp_one_iff_integrable.mpr hg).toLp g
  have hG : (⇑G : Torus basis → Plane) =ᵐ[μ] g := MemLp.coeFn_toLp _
  let T := ContinuousMap.toLp (E := Plane) 1 μ ℝ
  have hDense : Dense (Set.range T) :=
    ContinuousMap.toLp_denseRange Plane μ ℝ (by simp : (1 : ℝ≥0∞) ≠ ∞)
  obtain ⟨u, hu, hU⟩ := mem_closure_iff_seq_limit.mp (hDense G)
  choose f hf using hu
  obtain ⟨k, _, hk⟩ := (tendstoInMeasure_of_tendsto_Lp hU).exists_seq_tendsto_ae
  let ψ (n : ℕ) := f (k n)
  have hEq : ∀ᵐ q ∂μ, ∀ n, u (k n) q = ψ n q := ae_all_iff.mpr fun n => by
    rw [← hf (k n)]
    exact ContinuousMap.coeFn_toLp μ (ψ n)
  refine ⟨ψ, ?_⟩
  filter_upwards [hEq, hG, hk] with q hq hGq hkq
  rwa [funext hq, hGq] at hkq

set_option maxHeartbeats 700000 in
/-- If every continuous covector field bounded pointwise by a nonnegative
weight has evaluation at most `B`, then the weighted variation is at most
`B`. -/
theorem integral_torusVectorMeasure_variation_le_of_continuous_tests
    (U : VectorMeasure (Torus basis) Plane) [IsFiniteMeasure U.variation]
    (η : C(Torus basis, ℝ)) (hη : ∀ q, 0 ≤ η q) {B : ℝ}
    (hB : ∀ ω : ContinuousOneForm basis, (∀ q, ‖ω q‖ ≤ η q) →
      |vectorMeasureOneFormEval U ω| ≤ B) :
    ∫ q, η q ∂U.variation ≤ B := by
  obtain ⟨g, hg, hgI, hDensity, hgn⟩ := exists_planeVectorMeasure_polar U
  obtain ⟨f, hF⟩ := exists_seq_torusContinuous_tendsto_ae hgI
  let ε (n : ℕ) : ℝ := 1 / ((n : ℝ) + 1)
  have hε (n : ℕ) : 0 < ε n := by dsimp [ε]; positivity
  have hεlim : Tendsto ε atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  let ω (n : ℕ) : ContinuousOneForm basis :=
    ⟨fun q => η q • regularizedPlaneCovector (ε n) (f n q),
      η.continuous.smul
        ((contDiff_regularizedPlaneCovector (hε n)).continuous.comp (f n).continuous)⟩
  have hωNorm (n : ℕ) (q : Torus basis) : ‖ω n q‖ ≤ η q := by
    change ‖η q • regularizedPlaneCovector (ε n) (f n q)‖ ≤ η q
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (hη q)]
    exact mul_le_of_le_one_right (hη q) (norm_regularizedPlaneCovector_le_one (hε n) _)
  have hPoint : ∀ᵐ q ∂U.variation,
      Tendsto (fun n => ω n q (g q)) atTop (𝓝 (η q)) := by
    filter_upwards [hF, hgn] with q hq hqn
    have hNorm : Tendsto (fun n => ‖f n q‖ ^ 2) atTop (𝓝 1) := by
      simpa only [hqn, one_pow] using hq.norm.pow 2
    have hAdd : Tendsto (fun n => ε n + ‖f n q‖ ^ 2) atTop (𝓝 1) := by
      simpa only [zero_add] using hεlim.add hNorm
    have hDen : Tendsto (fun n => Real.sqrt (ε n + ‖f n q‖ ^ 2)) atTop (𝓝 1) := by
      simpa only [Function.comp_def, Real.sqrt_one] using
        (Real.continuous_sqrt.tendsto (1 : ℝ)).comp hAdd
    have hInner : Tendsto (fun n => inner ℝ (f n q) (g q)) atTop (𝓝 1) := by
      have hc : Tendsto (fun _ : ℕ => g q) atTop (𝓝 (g q)) := tendsto_const_nhds
      simpa only [real_inner_self_eq_norm_sq, hqn, one_pow] using hq.inner (𝕜 := ℝ) hc
    have hBase : Tendsto
        (fun n => regularizedPlaneCovector (ε n) (f n q) (g q)) atTop (𝓝 1) := by
      change Tendsto
        (fun n => (Real.sqrt (ε n + ‖f n q‖ ^ 2))⁻¹ * inner ℝ (f n q) (g q))
        atTop (𝓝 1)
      simpa only [inv_one, one_mul] using (hDen.inv₀ one_ne_zero).mul hInner
    change Tendsto (fun n => η q * regularizedPlaneCovector (ε n) (f n q) (g q))
      atTop (𝓝 (η q))
    simpa only [mul_one] using (tendsto_const_nhds.mul hBase)
  have hηI : Integrable (η : Torus basis → ℝ) U.variation :=
    η.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hMeas (n : ℕ) : AEStronglyMeasurable (fun q => ω n q (g q)) U.variation :=
    (continuous_fst.clm_apply continuous_snd).comp_aestronglyMeasurable
      ((ω n).continuous.aestronglyMeasurable.prodMk hg.aestronglyMeasurable)
  have hDom (n : ℕ) : ∀ᵐ q ∂U.variation, ‖ω n q (g q)‖ ≤ η q := by
    filter_upwards [hgn] with q hq
    exact ((ω n q).le_opNorm (g q)).trans (by rw [hq, mul_one]; exact hωNorm n q)
  have hlim := tendsto_integral_of_dominated_convergence (fun q => η q)
    hMeas hηI hDom hPoint
  have hA (n : ℕ) (q : Torus basis) : ‖ω n q‖ ≤ ‖η‖ :=
    (hωNorm n q).trans (by
      simpa only [Real.norm_eq_abs, abs_of_nonneg (hη q)] using η.norm_coe_le_norm q)
  have hValue (n : ℕ) : vectorMeasureOneFormEval U (ω n) =
      ∫ q, ω n q (g q) ∂U.variation :=
    vectorMeasureOneFormEval_eq_integral_of_density hg hgI hDensity
      (ω n).continuous.measurable (hA n)
  have hEvalLim : Tendsto (fun n => vectorMeasureOneFormEval U (ω n)) atTop
      (𝓝 (∫ q, η q ∂U.variation)) := by
    simpa only [hValue] using hlim
  exact le_of_tendsto hEvalLim
    (Eventually.of_forall fun n => (le_abs_self _).trans (hB (ω n) (hωNorm n)))

/-- If torus vector measures converge on all continuous one-forms while their
variations converge weakly as finite measures, then the limiting variation is
dominated by the weak measure limit. -/
theorem torusVectorMeasure_variation_le_weak_limit
    (U : ℕ → VectorMeasure (Torus basis) Plane)
    (V : VectorMeasure (Torus basis) Plane)
    [∀ n, IsFiniteMeasure (U n).variation] [IsFiniteMeasure V.variation]
    (ν : FiniteMeasure (Torus basis))
    (hVariation : Tendsto (fun n => torusVariationFiniteMeasure (U n)) atTop (𝓝 ν))
    (hWeak : ∀ ω : ContinuousOneForm basis,
      Tendsto (fun n => vectorMeasureOneFormEval (U n) ω) atTop
        (𝓝 (vectorMeasureOneFormEval V ω))) :
    V.variation ≤ (ν : Measure (Torus basis)) := by
  apply measure_le_of_integral_continuous_nonneg_le
  intro η hη
  apply integral_torusVectorMeasure_variation_le_of_continuous_tests V η hη
  intro ω hω
  have hIntegral : Tendsto (fun n => ∫ q, η q ∂(U n).variation) atTop
      (𝓝 (∫ q, η q ∂(ν : Measure (Torus basis)))) := by
    have hRaw :=
      ((FiniteMeasure.continuous_integral_continuousMap η).tendsto ν).comp hVariation
    change Tendsto
      (fun n => ∫ q, η q ∂(torusVariationFiniteMeasure (U n) : Measure (Torus basis)))
      atTop (𝓝 (∫ q, η q ∂(ν : Measure (Torus basis)))) at hRaw
    exact hRaw
  apply le_of_tendsto_of_tendsto' (hWeak ω).abs hIntegral
  intro n
  exact abs_vectorMeasureOneFormEval_le_integral (U n) η hη ω hω

/-- The same domination conclusion follows from convergence on smooth
periodic one-forms, provided the approximating variations have a uniform mass
bound. -/
theorem torusVectorMeasure_variation_le_weak_limit_of_smooth_tests
    (U : ℕ → VectorMeasure (Torus basis) Plane)
    (V : VectorMeasure (Torus basis) Plane)
    [∀ n, IsFiniteMeasure (U n).variation] [IsFiniteMeasure V.variation]
    (ν : FiniteMeasure (Torus basis)) {B : ℝ}
    (hMass : ∀ n, (U n).variation.real univ ≤ B)
    (hVariation : Tendsto (fun n => torusVariationFiniteMeasure (U n)) atTop (𝓝 ν))
    (hWeak : ∀ ω : ContinuousOneForm basis,
      ContDiff ℝ 1 (fun p : Plane => ω (p : Torus basis)) →
      Tendsto (fun n => vectorMeasureOneFormEval (U n) ω) atTop
        (𝓝 (vectorMeasureOneFormEval V ω))) :
    V.variation ≤ (ν : Measure (Torus basis)) := by
  apply torusVectorMeasure_variation_le_weak_limit U V ν hVariation
  exact fun ω => tendsto_torusVectorMeasure_eval_of_smooth_tests U V hMass hWeak ω

/-- Weak convergence on differentiable one-forms together with convergence
of the masses gives weak convergence of the entire variation measures. -/
theorem tendsto_torusVectorMeasure_variation_of_strict_convergence
    (U : ℕ → VectorMeasure (Torus basis) Plane) (V : VectorMeasure (Torus basis) Plane)
    [∀ n, IsFiniteMeasure (U n).variation] [IsFiniteMeasure V.variation]
    {C : ℝ≥0} (hBound : ∀ n, (U n).variation univ ≤ (C : ℝ≥0∞))
    (hMass : Tendsto (fun n => (U n).variation.real univ) atTop (𝓝 (V.variation.real univ)))
    (hWeak : ∀ ω : ContinuousOneForm basis,
      ContDiff ℝ 1 (fun p : Plane => ω (p : Torus basis)) →
      Tendsto (fun n => vectorMeasureOneFormEval (U n) ω) atTop (𝓝 (vectorMeasureOneFormEval V ω))) :
    Tendsto (fun n => torusVariationFiniteMeasure (U n)) atTop (𝓝 (torusVariationFiniteMeasure V)) := by
  have hENN : Tendsto (fun n => (U n).variation univ) atTop (𝓝 (V.variation univ)) := by
    have hOf := (ENNReal.continuous_ofReal.tendsto (V.variation.real univ)).comp hMass
    change Tendsto (fun n => ENNReal.ofReal ((U n).variation.real univ)) atTop
      (𝓝 (ENNReal.ofReal (V.variation.real univ))) at hOf
    simpa only [measureReal_def, ENNReal.ofReal_toReal (measure_ne_top _ _), Function.comp_apply] using
      hOf
  apply tendsto_of_subseq_tendsto
  intro r hr
  obtain ⟨ν, k, hk, hν⟩ := exists_subseq_torusVectorMeasure_variation_weak (fun n => U (r n))
    (fun n => hBound (r n))
  have hSeq := hr.comp hk.tendsto_atTop
  have hLe : V.variation ≤ (ν : Measure (Torus basis)) :=
    torusVectorMeasure_variation_le_weak_limit_of_smooth_tests (fun n => U (r (k n))) V ν
      (fun n => by exact ENNReal.toReal_mono ENNReal.coe_ne_top (hBound (r (k n))))
      hν (fun ω hω => (hWeak ω hω).comp hSeq)
  have hνMass : Tendsto (fun n => (U (r (k n))).variation univ) atTop (𝓝 ((ν : Measure (Torus basis)) univ)) := by
    have hCast := (ENNReal.continuous_coe.tendsto ν.mass).comp hν.mass
    change Tendsto (fun n => ((torusVariationFiniteMeasure (U (r (k n)))).mass : ℝ≥0∞)) atTop
      (𝓝 (ν.mass : ℝ≥0∞)) at hCast
    simpa only [Function.comp_apply, FiniteMeasure.ennreal_mass, coe_torusVariationFiniteMeasure] using
      hCast
  have hEqM : V.variation = (ν : Measure (Torus basis)) :=
    Measure.eq_of_le_of_measure_univ_eq hLe (tendsto_nhds_unique (hENN.comp hSeq) hνMass)
  have hEq : torusVariationFiniteMeasure V = ν := Subtype.ext hEqM
  exact ⟨k, hEq.symm ▸ hν⟩

end MinMax.FlatTorus
