import MinMax.FlatTorus.TorusParityRepresentatives
import MinMax.FlatTorus.TorusVariationWeakLimits

/-!
# Strict limits of half-differences on a common variation measure

Unit covectors whose evaluations nearly attain mass identify the polar
vectors in weighted `L¹`. This controls the mass of a half-difference
under weak convergence when the two representatives share variation.
-/

namespace MinMax.FlatTorus

open Filter Function MeasureTheory Set Topology
open scoped BoundedContinuousFunction ENNReal InnerProductSpace NNReal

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

private theorem dist_polar_test_integral_le_gap
    (U : VectorMeasure (Torus basis) Plane) [IsFiniteMeasure U.variation]
    {g : Torus basis → Plane} (hg : Measurable g) (hgi : Integrable g U.variation)
    (hD : U.variation.withDensityᵥ g = U) (hUnit : ∀ᵐ q ∂U.variation, ‖g q‖ = 1)
    (φ : Torus basis × Plane →ᵇ ℝ) {A L : ℝ} (hL : 0 ≤ L)
    (hDiff : ∀ q v w, ‖v‖ ≤ 1 → ‖w‖ ≤ 1 → ‖φ (q, v) - φ (q, w)‖ ≤ A + L * ‖v - w‖)
    (ω : ContinuousOneForm basis) (hω : ∀ q, ‖ω q‖ ≤ 1) {η : ℝ} (hη : 0 < η) :
    dist (∫ q, φ (q, g q) ∂U.variation) (∫ q, φ (q, formVector ω q) ∂U.variation) ≤
      A * U.variation.real univ + L *
        (η * U.variation.real univ + (U.variation.real univ - vectorMeasureOneFormEval U ω) / η) := by
  let μ := U.variation
  have hInt (a : Torus basis → Plane) (ha : Measurable a) : Integrable (fun q => φ (q, a q)) μ :=
    Integrable.of_bound (φ.continuous.measurable.comp (measurable_id.prodMk ha)).aestronglyMeasurable
      ‖φ‖ (Eventually.of_forall fun q => φ.norm_coe_le_norm (q, a q))
  have hForm : Integrable (formVector ω) μ :=
    (continuous_formVector ω).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hNorm : Integrable (fun q => ‖g q - formVector ω q‖) μ := by
    simpa only [Pi.sub_apply] using (hgi.sub hForm).norm
  rw [dist_eq_norm, ← integral_sub (hInt g hg) (hInt (formVector ω) (continuous_formVector ω).measurable)]
  calc
    _ ≤ ∫ q, A + L * ‖g q - formVector ω q‖ ∂μ := by
      apply norm_integral_le_of_norm_le ((integrable_const A).add (hNorm.const_mul L))
      filter_upwards [hUnit] with q hq
      exact hDiff q (g q) (formVector ω q) hq.le ((norm_formVector ω q).trans_le (hω q))
    _ ≤ _ := by
      rw [integral_add (integrable_const A) (hNorm.const_mul L), integral_const_mul,
        integral_const, smul_eq_mul, mul_comm (μ.real univ) A]
      exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (integral_norm_sub_formVector_le_gap hg hgi hD hUnit ω hω hη) hL)

/-- Under strict convergence, all bounded continuous tests of position
and unit orientation converge.
In particular, even tests give the corresponding unoriented direction tests. -/
theorem tendsto_torusPolar_test_of_strict_convergence
    (U : ℕ → VectorMeasure (Torus basis) Plane) (V : VectorMeasure (Torus basis) Plane)
    [∀ n, IsFiniteMeasure (U n).variation] [IsFiniteMeasure V.variation]
    {C : ℝ≥0} (hBound : ∀ n, (U n).variation univ ≤ (C : ℝ≥0∞))
    (hMass : Tendsto (fun n => (U n).variation.real univ) atTop (𝓝 (V.variation.real univ)))
    (hWeak : ∀ ω : ContinuousOneForm basis, ContDiff ℝ 1 (fun p : Plane => ω (p : Torus basis)) →
      Tendsto (fun n => vectorMeasureOneFormEval (U n) ω) atTop (𝓝 (vectorMeasureOneFormEval V ω)))
    (g : ℕ → Torus basis → Plane) (v : Torus basis → Plane)
    (hg : ∀ n, Measurable (g n)) (hgi : ∀ n, Integrable (g n) (U n).variation)
    (hD : ∀ n, (U n).variation.withDensityᵥ (g n) = U n) (hUnit : ∀ n, ∀ᵐ q ∂(U n).variation, ‖g n q‖ = 1)
    (hv : Measurable v) (hvi : Integrable v V.variation) (hvD : V.variation.withDensityᵥ v = V)
    (hvUnit : ∀ᵐ q ∂V.variation, ‖v q‖ = 1)
    (φ : Torus basis × Plane →ᵇ ℝ) :
    Tendsto (fun n => ∫ q, φ (q, g n q) ∂(U n).variation) atTop (𝓝 (∫ q, φ (q, v q) ∂V.variation)) := by
  have hBoundReal (n : ℕ) : (U n).variation.real univ ≤ (C : ℝ) :=
    ENNReal.toReal_mono ENNReal.coe_ne_top (hBound n)
  have hVar := tendsto_torusVectorMeasure_variation_of_strict_convergence U V hBound hMass hWeak
  have hAll := tendsto_torusVectorMeasure_eval_of_smooth_tests U V hBoundReal hWeak
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  let M := V.variation.real univ + 1
  have hM : 0 < M := add_pos_of_nonneg_of_pos measureReal_nonneg zero_lt_one
  let p := ε / (8 * M)
  have hp : 0 < p := div_pos hε (mul_pos (by norm_num) hM)
  let S := (univ : Set (Torus basis)) ×ˢ Metric.closedBall (0 : Plane) 1
  have hS : IsCompact S := isCompact_univ.prod (isCompact_closedBall _ _)
  obtain ⟨δ, hδ, hUniform⟩ := (Metric.uniformContinuousOn_iff.mp
    (hS.uniformContinuousOn_of_continuous φ.continuous.continuousOn)) p hp
  let L := 2 * ‖φ‖ / δ
  have hL : 0 ≤ L := div_nonneg (by positivity) hδ.le
  have hDiff (q : Torus basis) (v w : Plane) (hv : ‖v‖ ≤ 1) (hw : ‖w‖ ≤ 1) :
      ‖φ (q, v) - φ (q, w)‖ ≤ p + L * ‖v - w‖ := by
    by_cases h : ‖v - w‖ < δ
    · have hV : (q, v) ∈ S := ⟨mem_univ _, by simpa only [Metric.mem_closedBall, dist_zero_right] using hv⟩
      have hW : (q, w) ∈ S := ⟨mem_univ _, by simpa only [Metric.mem_closedBall, dist_zero_right] using hw⟩
      have hDist : dist (q, v) (q, w) < δ := by
        rw [Prod.dist_eq, dist_self, max_eq_right dist_nonneg, dist_eq_norm]
        exact h
      have hSmall := hUniform (q, v) hV (q, w) hW hDist
      rw [dist_eq_norm] at hSmall
      exact hSmall.le.trans (le_add_of_nonneg_right (mul_nonneg hL (norm_nonneg _)))
    · have hBig : 2 * ‖φ‖ ≤ L * ‖v - w‖ := by
        calc
          2 * ‖φ‖ = L * δ := by dsimp [L]; field_simp
          _ ≤ L * ‖v - w‖ := mul_le_mul_of_nonneg_left (le_of_not_gt h) hL
      have hNorm := (norm_sub_le (φ (q, v)) (φ (q, w))).trans
        (add_le_add (φ.norm_coe_le_norm _) (φ.norm_coe_le_norm _))
      exact hNorm.trans (by linarith only [hBig, hp])
  let a := ε / (8 * (L + 1))
  let η := a / (2 * M)
  have ha : 0 < a := div_pos hε (by positivity)
  have hη : 0 < η := div_pos ha (mul_pos (by norm_num) hM)
  have hScale : η * M = a / 2 := by dsimp only [η]; field_simp
  have hBudget : L * a ≤ ε / 8 := by
    calc
      L * a ≤ (L + 1) * a := mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) ha.le
      _ = ε / 8 := by dsimp only [a]; field_simp
  obtain ⟨ω, hω, hEval⟩ := exists_unitForm_eval_gt V
    (show V.variation.real univ - (a / 2) * η < V.variation.real univ from
      sub_lt_self _ (mul_pos (half_pos ha) hη))
  have hGap : V.variation.real univ - vectorMeasureOneFormEval V ω < (a / 2) * η := by linarith
  have hNear (m s : ℝ) (hm : m ≤ M) (hs : s ≤ (a / 2) * η) : p * m + L * (η * m + s / η) ≤ ε / 4 := by
    have hηm := (mul_le_mul_of_nonneg_left hm hη.le).trans_eq hScale
    have hηs := (div_le_iff₀ hη).mpr hs
    have hPolar := (mul_le_mul_of_nonneg_left (show η * m + s / η ≤ a by linarith only [hηm, hηs]) hL).trans hBudget
    have hPosition := mul_le_mul_of_nonneg_left hm hp.le
    have hpM : p * M = ε / 8 := by dsimp only [p]; field_simp
    linarith only [hPolar, hPosition, hpM]
  let ψ : C(Torus basis, ℝ) := ⟨fun q => φ (q, formVector ω q),
    φ.continuous.comp (continuous_id.prodMk (continuous_formVector ω))⟩
  have hMid : Tendsto (fun n => ∫ q, ψ q ∂(U n).variation) atTop (𝓝 (∫ q, ψ q ∂V.variation)) :=
    ((FiniteMeasure.continuous_integral_continuousMap ψ).tendsto (torusVariationFiniteMeasure V)).comp hVar
  have hLimit := (hMass.sub (hAll ω)).eventually_lt_const hGap
  have hMEventually := hMass.eventually_lt_const (show V.variation.real univ < M from lt_add_one _)
  filter_upwards [hLimit, hMEventually, (Metric.tendsto_nhds.mp hMid) (ε / 4) (by positivity)] with n hgn hmn hMidn
  have hN := (dist_polar_test_integral_le_gap (U n) (hg n) (hgi n) (hD n) (hUnit n) φ hL hDiff ω hω hη).trans
    (hNear _ _ hmn.le hgn.le)
  have hV := (dist_polar_test_integral_le_gap V hv hvi hvD hvUnit φ hL hDiff ω hω hη).trans
    (hNear _ _ (le_add_of_nonneg_right zero_le_one) hGap.le)
  let a₁ := ∫ q, φ (q, g n q) ∂(U n).variation
  let a₂ := ∫ q, ψ q ∂(U n).variation
  let a₃ := ∫ q, ψ q ∂V.variation
  let a₄ := ∫ q, φ (q, v q) ∂V.variation
  have ht := (dist_triangle a₁ a₂ a₄).trans (add_le_add le_rfl (dist_triangle a₂ a₃ a₄))
  change dist a₁ a₄ < ε
  rw [dist_comm a₃ a₄] at ht
  change dist a₁ a₂ ≤ ε / 4 at hN
  change dist a₂ a₃ < ε / 4 at hMidn
  change dist a₄ a₃ ≤ ε / 4 at hV
  exact ht.trans_lt (by linarith only [hN, hMidn, hV, hε])

end MinMax.FlatTorus
