import MinMax.FlatTorus.TorusParityRepresentatives

/-!
# Strict limits of half-differences on a common variation measure

Unit covectors whose evaluations nearly attain mass identify the polar
vectors in weighted `L¹`. This controls the mass of a half-difference
under weak convergence when the two representatives share variation.
-/

namespace MinMax.FlatTorus

open Filter Function MeasureTheory Set Topology
open scoped ENNReal InnerProductSpace

variable {basis : LatticeBasis}

private theorem exists_unitForm_eval_gt (U : VectorMeasure (Torus basis) Plane)
    [IsFiniteMeasure U.variation] {a : ℝ} (ha : a < U.variation.real univ) :
    ∃ ω : ContinuousOneForm basis, (∀ q, ‖ω q‖ ≤ 1) ∧ a < vectorMeasureOneFormEval U ω := by
  by_contra! h
  apply (not_lt_of_ge (torusVectorMeasure_variation_le_of_smooth_tests U ?_)) ha
  intro ω _ hω
  have hNeg (q : Torus basis) : ‖(-ω) q‖ ≤ 1 := by simpa only [ContinuousMap.neg_apply, norm_neg] using hω q
  have h₁ := h ω hω
  have h₂ := h (-ω) hNeg
  rw [show (⇑(-ω) : Torus basis → Plane →L[ℝ] ℝ) = -⇑ω from rfl,
    show vectorMeasureOneFormEval U (-⇑ω) = -vectorMeasureOneFormEval U ω from by
      simp only [vectorMeasureOneFormEval, Pi.neg_apply, neg_apply, VectorMeasure.integral_fun_neg, neg_add]] at h₂
  exact abs_le.mpr ⟨by linarith only [h₂], h₁⟩

private noncomputable def formVector (ω : ContinuousOneForm basis) (q : Torus basis) : Plane :=
  (InnerProductSpace.toDual ℝ Plane).symm (ω q)

private theorem continuous_formVector (ω : ContinuousOneForm basis) : Continuous (formVector ω) :=
  (InnerProductSpace.toDual ℝ Plane).symm.continuous.comp ω.continuous

private theorem norm_formVector (ω : ContinuousOneForm basis) (q : Torus basis) :
    ‖formVector ω q‖ = ‖ω q‖ :=
  (InnerProductSpace.toDual ℝ Plane).symm.norm_map _

private theorem inner_formVector (ω : ContinuousOneForm basis) (q : Torus basis) (u : Plane) :
    ⟪formVector ω q, u⟫_ℝ = ω q u :=
  InnerProductSpace.toDual_symm_apply

private theorem integrable_eval_unitForm {μ : Measure (Torus basis)} {u : Torus basis → Plane}
    (hu : Measurable u) (huI : Integrable u μ) (ω : ContinuousOneForm basis) (hω : ∀ q, ‖ω q‖ ≤ 1) :
    Integrable (fun q => ω q (u q)) μ := by
  have hMeas : Measurable (fun q => ω q (u q)) := by
    simp_rw [← inner_formVector]
    exact continuous_inner.measurable.comp ((continuous_formVector ω).measurable.prodMk hu)
  refine huI.norm.mono' hMeas.aestronglyMeasurable (Eventually.of_forall fun q => ?_)
  exact ((ω q).le_opNorm (u q)).trans
    ((mul_le_mul_of_nonneg_right (hω q) (norm_nonneg (u q))).trans_eq (one_mul _))

private theorem norm_sub_formVector_le_gap (ω : ContinuousOneForm basis) {q : Torus basis} {u : Plane}
    (hω : ‖ω q‖ ≤ 1) (hu : ‖u‖ = 1) {η : ℝ} (hη : 0 < η) :
    ‖u - formVector ω q‖ ≤ η + (1 - ω q u) / η := by
  let z := formVector ω q
  let D := ‖u - z‖
  have hz : ‖z‖ ≤ 1 := (norm_formVector ω q).trans_le hω
  have hSq : D ^ 2 ≤ 2 * (1 - ω q u) := by
    change ‖u - z‖ ^ 2 ≤ _
    rw [norm_sub_rev, norm_sub_sq_real, hu, one_pow, show ⟪z, u⟫_ℝ = ω q u from inner_formVector ω q u]
    nlinarith only [pow_le_pow_left₀ (norm_nonneg z) hz 2]
  have hAux : η * D ≤ η * η + (1 - ω q u) := by
    nlinarith only [hSq, sq_nonneg (D - η), sq_nonneg η]
  have h : η + (1 - ω q u) / η = (η * η + (1 - ω q u)) / η := by
    rw [add_div, mul_div_cancel_right₀ _ hη.ne']
  rw [h]
  exact (le_div_iff₀ hη).mpr (by rw [mul_comm D η]; exact hAux)

private theorem integral_norm_sub_formVector_le_gap {μ : Measure (Torus basis)} [IsFiniteMeasure μ]
    {U : VectorMeasure (Torus basis) Plane} {u : Torus basis → Plane}
    (hu : Measurable u) (huI : Integrable u μ) (hD : μ.withDensityᵥ u = U)
    (huN : ∀ᵐ q ∂μ, ‖u q‖ = 1)
    (ω : ContinuousOneForm basis) (hω : ∀ q, ‖ω q‖ ≤ 1) {η : ℝ} (hη : 0 < η) :
    (∫ q, ‖u q - formVector ω q‖ ∂μ) ≤
      η * μ.real univ + (μ.real univ - vectorMeasureOneFormEval U ω) / η := by
  have hf : Integrable (formVector ω) μ :=
    (continuous_formVector ω).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hI := integrable_eval_unitForm hu huI ω hω
  have hI' : Integrable (fun q => (1 - ω q (u q)) / η) μ := ((integrable_const 1).sub hI).div_const η
  calc
    _ ≤ ∫ q, η + (1 - ω q (u q)) / η ∂μ := by
      apply integral_mono_ae (huI.sub hf).norm ((integrable_const η).add hI')
      filter_upwards [huN] with q hq
      exact norm_sub_formVector_le_gap ω (hω q) hq hη
    _ = _ := by
      rw [integral_add (integrable_const η) hI',
        integral_div, integral_sub (integrable_const 1) hI,
        vectorMeasureOneFormEval_eq_integral_of_density hu huI hD ω.continuous.measurable hω]
      simp [mul_comm]

private noncomputable def halfDifferenceWeight (ω ψ : ContinuousOneForm basis) : C(Torus basis, ℝ) :=
  ⟨fun q => ‖formVector ω q - formVector ψ q‖ / 2,
    (((continuous_formVector ω).sub (continuous_formVector ψ)).norm).div_const 2⟩

private theorem halfDifferenceWeight_bounds (ω ψ : ContinuousOneForm basis)
    (hω : ∀ q, ‖ω q‖ ≤ 1) (hψ : ∀ q, ‖ψ q‖ ≤ 1) (q : Torus basis) :
    0 ≤ halfDifferenceWeight ω ψ q ∧ halfDifferenceWeight ω ψ q ≤ 1 := by
  change 0 ≤ ‖formVector ω q - formVector ψ q‖ / 2 ∧ ‖formVector ω q - formVector ψ q‖ / 2 ≤ 1
  refine ⟨by positivity, (div_le_iff₀ (by norm_num : (0 : ℝ) < 2)).mpr ?_⟩
  have h := norm_sub_le (formVector ω q) (formVector ψ q)
  rw [norm_formVector, norm_formVector] at h
  linarith only [h, hω q, hψ q]

private noncomputable def halfDifferenceTest (ω ψ : ContinuousOneForm basis) : ContinuousOneForm basis :=
  ⟨fun q => halfDifferenceWeight ω ψ q • ω q,
    (halfDifferenceWeight ω ψ).continuous.smul ω.continuous⟩

private theorem halfDifferenceMass_eq_integral
    (U V : VectorMeasure (Torus basis) Plane) {μ : Measure (Torus basis)} {u v : Torus basis → Plane}
    (huI : Integrable u μ) (hvI : Integrable v μ)
    (huD : μ.withDensityᵥ u = U) (hvD : μ.withDensityᵥ v = V) :
    ((1 / 2 : ℝ) • (U - V)).variation.real univ =
      ∫ q, ‖(1 / 2 : ℝ) • (u q - v q)‖ ∂μ := by
  let f (q : Torus basis) := (1 / 2 : ℝ) • (u q - v q)
  have hfI : Integrable f μ := (huI.sub hvI).smul (1 / 2 : ℝ)
  have h : μ.withDensityᵥ f = (1 / 2 : ℝ) • (U - V) := by
    change (μ.withDensityᵥ fun q => (1 / 2 : ℝ) • (u q - v q)) = _
    rw [withDensityᵥ_smul', withDensityᵥ_sub' huI hvI, huD, hvD]
  calc
    _ = (μ.withDensityᵥ f).variation.real univ := congrArg (fun T : VectorMeasure (Torus basis) Plane =>
      T.variation.real univ) h.symm
    _ = _ := by
      rw [Measure.variation_withDensityᵥ hfI, measureReal_def, withDensity_apply _ MeasurableSet.univ,
        Measure.restrict_univ, integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun _ => norm_nonneg _)
          hfI.norm.aestronglyMeasurable]
      simp only [ofReal_norm]

set_option maxHeartbeats 2800000 in
private theorem abs_halfDifferenceMass_sub_testEval_le
    (U V : VectorMeasure (Torus basis) Plane) [IsFiniteMeasure U.variation] [IsFiniteMeasure V.variation]
    (hUV : U.variation = V.variation) (ω ψ : ContinuousOneForm basis)
    (hω : ∀ q, ‖ω q‖ ≤ 1) (hψ : ∀ q, ‖ψ q‖ ≤ 1) {η : ℝ} (hη : 0 < η) :
    |((1 / 2 : ℝ) • (U - V)).variation.real univ - vectorMeasureOneFormEval U (halfDifferenceTest ω ψ)| ≤
      η * U.variation.real univ +
        ((U.variation.real univ - vectorMeasureOneFormEval U ω) +
          (U.variation.real univ - vectorMeasureOneFormEval V ψ)) / (2 * η) +
        (U.variation.real univ - vectorMeasureOneFormEval U ω) := by
  obtain ⟨u, hu, huI, huD, huN⟩ := exists_planeVectorMeasure_polar U
  obtain ⟨v, hv, hvI, hvD, hvN⟩ := exists_planeVectorMeasure_polar V
  rw [← hUV] at hvI hvD hvN
  let μ := U.variation
  let B := halfDifferenceWeight ω ψ
  let T := halfDifferenceTest ω ψ
  let f (q : Torus basis) := (1 / 2 : ℝ) • (u q - v q)
  have hfI : Integrable f μ := (huI.sub hvI).smul (1 / 2 : ℝ)
  have hB (q : Torus basis) : 0 ≤ B q ∧ B q ≤ 1 := halfDifferenceWeight_bounds ω ψ hω hψ q
  have hBI : Integrable B μ := B.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hL : Integrable (formVector ω) μ :=
    (continuous_formVector ω).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hR : Integrable (formVector ψ) μ :=
    (continuous_formVector ψ).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hEvalMass := halfDifferenceMass_eq_integral U V huI hvI huD hvD
  have hFirst : |((1 / 2 : ℝ) • (U - V)).variation.real univ - ∫ q, B q ∂μ| ≤
      η * μ.real univ + ((μ.real univ - vectorMeasureOneFormEval U ω) +
        (μ.real univ - vectorMeasureOneFormEval V ψ)) / (2 * η) := by
    have hPoint (q : Torus basis) :
        |‖f q‖ - B q| ≤ (‖u q - formVector ω q‖ + ‖v q - formVector ψ q‖) / 2 := by
      change |‖(1 / 2 : ℝ) • (u q - v q)‖ - ‖formVector ω q - formVector ψ q‖ / 2| ≤ _
      rw [norm_smul, Real.norm_of_nonneg (by norm_num : 0 ≤ (1 / 2 : ℝ)),
        show (1 / 2 : ℝ) * ‖u q - v q‖ - ‖formVector ω q - formVector ψ q‖ / 2 =
          (‖u q - v q‖ - ‖formVector ω q - formVector ψ q‖) / 2 by ring, abs_div, abs_two]
      apply div_le_div_of_nonneg_right _ (by norm_num)
      refine (abs_norm_sub_norm_le _ _).trans ?_
      rw [show (u q - v q) - (formVector ω q - formVector ψ q) =
        (u q - formVector ω q) - (v q - formVector ψ q) by abel]
      exact norm_sub_le _ _
    rw [hEvalMass, ← integral_sub hfI.norm hBI, ← Real.norm_eq_abs]
    calc
      _ ≤ ∫ q, ‖‖f q‖ - B q‖ ∂μ := norm_integral_le_integral_norm _
      _ ≤ ∫ q, (‖u q - formVector ω q‖ + ‖v q - formVector ψ q‖) / 2 ∂μ := by
        exact integral_mono (hfI.norm.sub hBI).norm
          ((((huI.sub hL).norm).add (hvI.sub hR).norm).div_const 2) fun q => by
            simpa only [Real.norm_eq_abs] using hPoint q
      _ = ((∫ q, ‖u q - formVector ω q‖ ∂μ) + (∫ q, ‖v q - formVector ψ q‖ ∂μ)) / 2 := by
        have hLu : Integrable (fun q => ‖u q - formVector ω q‖) μ := (huI.sub hL).norm
        have hRv : Integrable (fun q => ‖v q - formVector ψ q‖) μ := (hvI.sub hR).norm
        rw [integral_div, integral_add hLu hRv]
      _ ≤ _ := by
        have huGap := integral_norm_sub_formVector_le_gap hu huI huD huN ω hω hη
        have hvGap := integral_norm_sub_formVector_le_gap hv hvI hvD hvN ψ hψ hη
        refine (div_le_div_of_nonneg_right (add_le_add huGap hvGap) (by norm_num)).trans_eq ?_
        change (η * μ.real univ + (μ.real univ - vectorMeasureOneFormEval U ω) / η +
          (η * μ.real univ + (μ.real univ - vectorMeasureOneFormEval V ψ) / η)) / 2 = _
        field_simp [hη.ne']
        ring
  have hSecond : |(∫ q, B q ∂μ) - vectorMeasureOneFormEval U T| ≤
      μ.real univ - vectorMeasureOneFormEval U ω := by
    have hT (q : Torus basis) : ‖T q‖ ≤ 1 := by
      change ‖B q • ω q‖ ≤ 1
      rw [norm_smul, Real.norm_of_nonneg (hB q).1]
      exact (mul_le_mul (hB q).2 (hω q) (norm_nonneg _) zero_le_one).trans_eq (one_mul _)
    have htI := integrable_eval_unitForm hu huI T hT
    have hwI := integrable_eval_unitForm hu huI ω hω
    rw [vectorMeasureOneFormEval_eq_integral_of_density hu huI huD T.continuous.measurable hT,
      vectorMeasureOneFormEval_eq_integral_of_density hu huI huD ω.continuous.measurable hω,
      show μ.real univ = ∫ _ : Torus basis, (1 : ℝ) ∂μ by simp]
    rw [← integral_sub hBI htI, ← integral_sub (integrable_const 1) hwI]
    have hPoint : ∀ᵐ q ∂μ, 0 ≤ B q - T q (u q) ∧ B q - T q (u q) ≤ 1 - ω q (u q) := by
      filter_upwards [huN] with q hq
      have hDot : ω q (u q) ≤ 1 := (le_abs_self _).trans
        (by rw [← Real.norm_eq_abs]; exact ((ω q).le_opNorm _).trans (by rw [hq, mul_one]; exact hω q))
      change 0 ≤ B q - B q * ω q (u q) ∧ B q - B q * ω q (u q) ≤ 1 - ω q (u q)
      rw [← mul_one_sub]
      exact ⟨mul_nonneg (hB q).1 (sub_nonneg.mpr hDot),
        mul_le_of_le_one_left (sub_nonneg.mpr hDot) (hB q).2⟩
    rw [abs_of_nonneg (integral_nonneg_of_ae (hPoint.mono fun _ h => h.1))]
    exact integral_mono_ae (hBI.sub htI) ((integrable_const 1).sub hwI) (hPoint.mono fun _ h => h.2)
  calc
    _ ≤ _ := by
      rw [show ((1 / 2 : ℝ) • (U - V)).variation.real univ - vectorMeasureOneFormEval U T =
        (((1 / 2 : ℝ) • (U - V)).variation.real univ - ∫ q, B q ∂μ) +
          ((∫ q, B q ∂μ) - vectorMeasureOneFormEval U T) by ring]
      exact abs_add_le _ _
    _ ≤ _ := add_le_add hFirst hSecond

set_option maxHeartbeats 1100000 in
/-- If pairs of vector measures have a common variation measure, weak
convergence of both representatives and convergence of total variation
imply convergence of the half-difference masses. -/
theorem tendsto_halfDifference_mass_of_shared_variations {ι : Type*} {l : Filter ι}
    (U V : ι → VectorMeasure (Torus basis) Plane) (A B : VectorMeasure (Torus basis) Plane)
    [∀ n, IsFiniteMeasure (U n).variation] [∀ n, IsFiniteMeasure (V n).variation]
    [IsFiniteMeasure A.variation] [IsFiniteMeasure B.variation]
    (hPair : ∀ n, (U n).variation = (V n).variation) (hAB : A.variation = B.variation)
    (hMass : Tendsto (fun n => (U n).variation.real univ) l (𝓝 (A.variation.real univ)))
    (hU : ∀ ω : ContinuousOneForm basis,
      Tendsto (fun n => vectorMeasureOneFormEval (U n) ω) l (𝓝 (vectorMeasureOneFormEval A ω)))
    (hV : ∀ ω : ContinuousOneForm basis,
      Tendsto (fun n => vectorMeasureOneFormEval (V n) ω) l (𝓝 (vectorMeasureOneFormEval B ω))) :
    Tendsto (fun n => ((1 / 2 : ℝ) • (U n - V n)).variation.real univ) l
      (𝓝 (((1 / 2 : ℝ) • (A - B)).variation.real univ)) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  let M := A.variation.real univ
  let C := M + 1
  have hC : 0 < C := by dsimp [C, M]; positivity
  let η := min 1 (ε / 8 / C)
  have hη : 0 < η := lt_min zero_lt_one (div_pos (by positivity) hC)
  have hη₁ : η ≤ 1 := min_le_left _ _
  have hηC : η * C ≤ ε / 8 := (le_div_iff₀ hC).mp (min_le_right _ _)
  let δ := η * (ε / 8)
  have hδ : 0 < δ := mul_pos hη (by positivity)
  obtain ⟨ω, hω, hAω⟩ := exists_unitForm_eval_gt A (a := M - δ / 2) (by linarith)
  obtain ⟨ψ, hψ, hBψ⟩ := exists_unitForm_eval_gt B (a := M - δ / 2) (by rw [← hAB]; linarith)
  have hSmallA : M - vectorMeasureOneFormEval A ω < δ := by linarith only [hAω, hδ]
  have hSmallB : M - vectorMeasureOneFormEval B ψ < δ := by linarith only [hBψ, hδ]
  let T := halfDifferenceTest ω ψ
  have hApprox (P Q : VectorMeasure (Torus basis) Plane)
      [IsFiniteMeasure P.variation] [IsFiniteMeasure Q.variation]
      (hPQ : P.variation = Q.variation) (hP : P.variation.real univ ≤ C)
      (hPω : P.variation.real univ - vectorMeasureOneFormEval P ω ≤ δ)
      (hQψ : P.variation.real univ - vectorMeasureOneFormEval Q ψ ≤ δ) :
      |((1 / 2 : ℝ) • (P - Q)).variation.real univ - vectorMeasureOneFormEval P T| ≤ 3 * (ε / 8) := by
    refine (abs_halfDifferenceMass_sub_testEval_le P Q hPQ ω ψ hω hψ hη).trans ?_
    have hFirst : η * P.variation.real univ ≤ ε / 8 :=
      (mul_le_mul_of_nonneg_left hP hη.le).trans hηC
    have hSecond : ((P.variation.real univ - vectorMeasureOneFormEval P ω) +
        (P.variation.real univ - vectorMeasureOneFormEval Q ψ)) / (2 * η) ≤ ε / 8 := by
      apply (div_le_iff₀ (by positivity : 0 < 2 * η)).mpr
      change _ ≤ (ε / 8) * (2 * η)
      have h := add_le_add hPω hQψ
      dsimp [δ] at h
      linarith only [h]
    have hThird : P.variation.real univ - vectorMeasureOneFormEval P ω ≤ ε / 8 :=
      hPω.trans ((mul_le_mul_of_nonneg_right hη₁ (by positivity)).trans_eq (one_mul _))
    linarith only [hFirst, hSecond, hThird]
  have hApproxAB := hApprox A B hAB (by dsimp [C, M]; linarith) hSmallA.le hSmallB.le
  have hUgap := (hMass.sub (hU ω)).eventually_lt_const hSmallA
  have hVgap := (hMass.sub (hV ψ)).eventually_lt_const hSmallB
  have hMassBound := hMass.eventually_lt_const (show M < C by dsimp [C]; linarith)
  have hTE := Metric.tendsto_nhds.mp (hU T) (ε / 8) (by positivity)
  filter_upwards [hUgap, hVgap, hMassBound, hTE] with n hnU hnV hnM hnT
  have hApproxUV := hApprox (U n) (V n) (hPair n) hnM.le hnU.le hnV.le
  let X := ((1 / 2 : ℝ) • (U n - V n)).variation.real univ
  let Y := ((1 / 2 : ℝ) • (A - B)).variation.real univ
  rw [Real.dist_eq] at hnT ⊢
  change |X - Y| < ε
  calc
    _ ≤ |X - vectorMeasureOneFormEval (U n) T| +
        |vectorMeasureOneFormEval (U n) T - vectorMeasureOneFormEval A T| +
        |vectorMeasureOneFormEval A T - Y| := by
      have h : X - Y = (X - vectorMeasureOneFormEval (U n) T) +
        (vectorMeasureOneFormEval (U n) T - vectorMeasureOneFormEval A T) +
        (vectorMeasureOneFormEval A T - Y) := by ring
      rw [h]
      exact (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
    _ < ε := by
      rw [abs_sub_comm (vectorMeasureOneFormEval A T) Y]
      change |X - vectorMeasureOneFormEval (U n) T| ≤ _ at hApproxUV
      change |Y - vectorMeasureOneFormEval A T| ≤ _ at hApproxAB
      linarith only [hApproxUV, hnT, hApproxAB, hε]

end MinMax.FlatTorus
