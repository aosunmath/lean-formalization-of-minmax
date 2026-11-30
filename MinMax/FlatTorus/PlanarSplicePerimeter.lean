import MinMax.FlatTorus.PlanarBoundaryLocalization

/-!
# Perimeter of spliced planar densities

A smooth transition between two densities splits the boundary evaluations
and introduces an error supported in the transition region.
-/

namespace MinMax.FlatTorus

open Filter MeasureTheory Set
open scoped ENNReal Topology

private theorem planarSplice_curl_term_bound (χ : Plane → ℝ)
    (ω : Plane → Plane →L[ℝ] ℝ) (hUnit : ∀ x, ‖ω x‖ ≤ 1) (x : Plane) :
    ‖fderiv ℝ χ x (coordinateVector 0) * ω x (coordinateVector 1) -
      fderiv ℝ χ x (coordinateVector 1) * ω x (coordinateVector 0)‖ ≤
      2 * ‖fderiv ℝ χ x‖ := by
  have hVec (i : Fin 2) : ‖coordinateVector i‖ = 1 := by simp [coordinateVector, PiLp.norm_single]
  have hTerm (i j : Fin 2) :
      ‖fderiv ℝ χ x (coordinateVector i) * ω x (coordinateVector j)‖ ≤ ‖fderiv ℝ χ x‖ := by
    rw [norm_mul]
    have hD := (fderiv ℝ χ x).le_opNorm (coordinateVector i)
    have hω := (ω x).le_opNorm (coordinateVector j)
    rw [hVec, mul_one] at hD hω
    exact (mul_le_mul hD (hω.trans (hUnit x)) (norm_nonneg _) (norm_nonneg _)).trans_eq (mul_one _)
  exact (norm_sub_le _ _).trans ((add_le_add (hTerm 0 1) (hTerm 1 0)).trans_eq (two_mul _).symm)

private theorem exists_limit_vectorMeasureOneFormEval_smul
    (U : VectorMeasure Plane Plane) [IsFiniteMeasure U.variation]
    (ω : Plane → Plane →L[ℝ] ℝ) (hω : Measurable ω) (hUnit : ∀ x, ‖ω x‖ ≤ 1)
    (S : Set Plane) (hS : MeasurableSet S)
    (χ : ℕ → Plane → ℝ) (hχ : ∀ n, Measurable (χ n))
    (hRange : ∀ n x, χ n x ∈ Icc (0 : ℝ) 1)
    (hLim : ∀ x, Tendsto (fun n => χ n x) atTop
      (𝓝 ((S.indicator fun _ => (1 : ℝ)) x))) :
    ∃ a : ℝ, ‖a‖ ≤ U.variation.real S ∧
      Tendsto (fun n => vectorMeasureOneFormEval U (fun x => χ n x • ω x)) atTop (𝓝 a) := by
  obtain ⟨p, hp, hpI, hU, hpNorm⟩ := exists_planeVectorMeasure_polar U
  let k (x : Plane) := ω x (p x)
  have hk : Measurable k := by
    exact (isBoundedBilinearMap_apply (𝕜 := ℝ) (E := Plane) (F := ℝ)).continuous.measurable.comp
      (hω.prodMk hp)
  have hkUnit : ∀ᵐ x ∂U.variation, ‖k x‖ ≤ 1 := hpNorm.mono fun x hx => by
    simpa only [k, hx, mul_one] using ((ω x).le_opNorm (p x)).trans
      (mul_le_mul_of_nonneg_right (hUnit x) (norm_nonneg _))
  let a := ∫ x in S, k x ∂U.variation
  refine ⟨a, ?_, ?_⟩
  · have ha := norm_integral_le_of_norm_le (μ := U.variation.restrict S) (integrable_const 1)
      (hkUnit.filter_mono (ae_mono Measure.restrict_le_self))
    simpa only [a, integral_const, smul_eq_mul, mul_one, Measure.real_def,
      Measure.restrict_apply_univ] using ha
  · have hEval (n : ℕ) :
        vectorMeasureOneFormEval U (fun x => χ n x • ω x) = ∫ x, χ n x * k x ∂U.variation := by
      apply vectorMeasureOneFormEval_eq_integral_of_density hp hpI hU ((hχ n).smul hω) (A := 1)
      intro x
      change ‖χ n x • ω x‖ ≤ 1
      rw [norm_smul, Real.norm_of_nonneg (hRange n x).1]
      exact (mul_le_of_le_one_left (norm_nonneg _) (hRange n x).2).trans (hUnit x)
    simp_rw [hEval]
    have hI : Tendsto (fun n => ∫ x, χ n x * k x ∂U.variation) atTop
        (𝓝 (∫ x, (S.indicator fun _ => (1 : ℝ)) x * k x ∂U.variation)) := by
      refine tendsto_integral_of_dominated_convergence (fun _ => (1 : ℝ))
        (fun n => ((hχ n).mul hk).aestronglyMeasurable) (integrable_const 1) ?_ ?_
      · intro n
        filter_upwards [hkUnit] with x hx
        rw [norm_mul, Real.norm_of_nonneg (hRange n x).1]
        exact (mul_le_of_le_one_left (norm_nonneg _) (hRange n x).2).trans hx
      · exact Eventually.of_forall fun x => (hLim x).mul_const (k x)
    have hTarget : (fun x => (S.indicator fun _ => (1 : ℝ)) x * k x) = S.indicator k := by
      funext x
      by_cases hx : x ∈ S <;> simp [hx]
    rwa [hTarget, integral_indicator hS] at hI

/-- A hard splice takes the second density on the chosen region and the
first density on its complement. -/
noncomputable def planarDensitySplice
    (S : Set Plane) (hS : MeasurableSet S) (u v : Lp ℝ 1 (volume : Measure Plane)) :
    Lp ℝ 1 (volume : Measure Plane) :=
  ((memLp_one_iff_integrable.mpr
    (((L1.integrable_coeFn u).indicator hS.compl).add ((L1.integrable_coeFn v).indicator hS)))).toLp
      (Sᶜ.indicator u + S.indicator v)

private theorem coeFn_planarDensitySplice
    (S : Set Plane) (hS : MeasurableSet S) (u v : Lp ℝ 1 (volume : Measure Plane)) :
    planarDensitySplice S hS u v =ᵐ[volume] Sᶜ.indicator u + S.indicator v :=
  MemLp.coeFn_toLp _

/-- The hard splice of two indicator densities is an indicator. -/
theorem ae_planarDensitySplice_eq_zero_or_one
    (S : Set Plane) (hS : MeasurableSet S) (u v : Lp ℝ 1 (volume : Measure Plane))
    (hu : ∀ᵐ x ∂(volume : Measure Plane), u x = 0 ∨ u x = 1)
    (hv : ∀ᵐ x ∂(volume : Measure Plane), v x = 0 ∨ v x = 1) :
    ∀ᵐ x ∂(volume : Measure Plane),
      planarDensitySplice S hS u v x = 0 ∨ planarDensitySplice S hS u v x = 1 := by
  filter_upwards [coeFn_planarDensitySplice S hS u v, hu, hv] with x hx hU hV
  rw [hx, Pi.add_apply]
  by_cases h : x ∈ S
  · rwa [indicator_of_mem h, indicator_of_notMem (show x ∉ Sᶜ from fun hc => hc h), zero_add]
  · rwa [indicator_of_notMem h, indicator_of_mem (show x ∈ Sᶜ from h), add_zero]

private theorem integrable_mul_planarCurl (u : Plane → ℝ) (hu : Integrable u volume)
    (ω : Plane → Plane →L[ℝ] ℝ) (hω : ContDiff ℝ 1 ω) (hωC : HasCompactSupport ω) :
    Integrable (fun x => u x * planarExteriorDerivativeCoefficient ω x) volume := by
  have hc := continuous_planarExteriorDerivativeCoefficient hω
  obtain ⟨M, hM⟩ := (hasCompactSupport_planarExteriorDerivativeCoefficient hωC).exists_bound_of_continuous hc
  exact hu.mul_bdd hc.aestronglyMeasurable (Eventually.of_forall hM)

/-- Smooth approximations to the cut control the boundary of a hard splice
by the variation on the two chosen regions and the transition error. -/
theorem abs_planarDensitySplice_test_le
    (u v : Lp ℝ 1 (volume : Measure Plane)) (U V : VectorMeasure Plane Plane)
    [IsFiniteMeasure U.variation] [IsFiniteMeasure V.variation]
    (hU : HasPlanarDensityBoundary u U) (hV : HasPlanarDensityBoundary v V)
    (S : Set Plane) (hS : MeasurableSet S)
    (χ : ℕ → Plane → ℝ) (hχ : ∀ n, ContDiff ℝ 1 (χ n))
    (hRange : ∀ n x, χ n x ∈ Icc (0 : ℝ) 1)
    (hDeriv : ∀ n, ∃ C : ℝ, ∀ x, ‖fderiv ℝ (χ n) x‖ ≤ C)
    (hLim : ∀ x, Tendsto (fun n => χ n x) atTop
      (𝓝 ((S.indicator fun _ => (1 : ℝ)) x)))
    {J : ℝ} (hErr : ∃ᶠ n in atTop,
      (∫ x, |v x - u x| * ‖fderiv ℝ (χ n) x‖) ≤ J)
    (ω : Plane → Plane →L[ℝ] ℝ) (hω : ContDiff ℝ 1 ω) (hωC : HasCompactSupport ω)
    (hUnit : ∀ x, ‖ω x‖ ≤ 1) :
    |∫ x, planarDensitySplice S hS u v x * planarExteriorDerivativeCoefficient ω x| ≤
      U.variation.real Sᶜ + V.variation.real S + 2 * J := by
  let φ (n : ℕ) (x : Plane) := 1 - χ n x
  let P (n : ℕ) (x : Plane) := φ n x • ω x
  let Q (n : ℕ) (x : Plane) := χ n x • ω x
  let D := planarExteriorDerivativeCoefficient ω
  let D₁ (n : ℕ) (x : Plane) :=
    fderiv ℝ (χ n) x (coordinateVector 0) * ω x (coordinateVector 1) -
      fderiv ℝ (χ n) x (coordinateVector 1) * ω x (coordinateVector 0)
  let z (n : ℕ) (x : Plane) := φ n x * (u x * D x) + χ n x * (v x * D x)
  let y (x : Plane) := planarDensitySplice S hS u v x * D x
  let j (n : ℕ) := ∫ x, (v x - u x) * D₁ n x
  have hφ (n : ℕ) : ContDiff ℝ 1 (φ n) := contDiff_const.sub (hχ n)
  have hRangeφ (n : ℕ) (x : Plane) : φ n x ∈ Icc (0 : ℝ) 1 :=
    ⟨sub_nonneg.mpr (hRange n x).2, sub_le_self _ (hRange n x).1⟩
  have hLimφ (x : Plane) : Tendsto (fun n => φ n x) atTop
      (𝓝 ((Sᶜ.indicator fun _ => (1 : ℝ)) x)) := by
    have h := (tendsto_const_nhds (x := (1 : ℝ))).sub (hLim x)
    by_cases hx : x ∈ S <;> simpa [φ, hx] using h
  obtain ⟨a, ha, hLa⟩ := exists_limit_vectorMeasureOneFormEval_smul U ω hω.continuous.measurable
    hUnit Sᶜ hS.compl φ (fun n => (hφ n).continuous.measurable) hRangeφ hLimφ
  obtain ⟨b, hb, hLb⟩ := exists_limit_vectorMeasureOneFormEval_smul V ω hω.continuous.measurable
    hUnit S hS χ (fun n => (hχ n).continuous.measurable) hRange hLim
  have hUI := integrable_mul_planarCurl u (L1.integrable_coeFn u) ω hω hωC
  have hVI := integrable_mul_planarCurl v (L1.integrable_coeFn v) ω hω hωC
  have hZLim : Tendsto (fun n => ∫ x, z n x) atTop (𝓝 (∫ x, y x)) := by
    apply tendsto_integral_of_dominated_convergence (fun x => ‖u x * D x‖ + ‖v x * D x‖)
    · intro n
      exact ((hφ n).continuous.aestronglyMeasurable.mul hUI.aestronglyMeasurable).add
        ((hχ n).continuous.aestronglyMeasurable.mul hVI.aestronglyMeasurable)
    · exact hUI.norm.add hVI.norm
    · intro n
      filter_upwards with x
      change ‖φ n x * (u x * D x) + χ n x * (v x * D x)‖ ≤ _
      refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
      · rw [norm_mul, Real.norm_of_nonneg (hRangeφ n x).1]
        exact mul_le_of_le_one_left (norm_nonneg _) (hRangeφ n x).2
      · rw [norm_mul, Real.norm_of_nonneg (hRange n x).1]
        exact mul_le_of_le_one_left (norm_nonneg _) (hRange n x).2
    · filter_upwards [coeFn_planarDensitySplice S hS u v] with x hx
      have h := ((hLimφ x).mul_const (u x * D x)).add ((hLim x).mul_const (v x * D x))
      change Tendsto (fun n => z n x) atTop (𝓝 (planarDensitySplice S hS u v x * D x))
      rw [hx, Pi.add_apply]
      by_cases hm : x ∈ S <;> simpa [z, hm] using h
  have hId (n : ℕ) :
      (∫ x, z n x) = vectorMeasureOneFormEval U (P n) + vectorMeasureOneFormEval V (Q n) - j n := by
    have hP : ContDiff ℝ 1 (P n) := (hφ n).smul hω
    have hQ : ContDiff ℝ 1 (Q n) := (hχ n).smul hω
    have hPC : HasCompactSupport (P n) := hωC.smul_left (f := φ n)
    have hQC : HasCompactSupport (Q n) := hωC.smul_left (f := χ n)
    have hC : Continuous (D₁ n) := by
      dsimp [D₁]
      fun_prop (disch := exact (hχ n).continuous_fderiv one_ne_zero)
    obtain ⟨C, hC'⟩ := hDeriv n
    have hJI : Integrable (fun x => (v x - u x) * D₁ n x) volume :=
      ((L1.integrable_coeFn v).sub (L1.integrable_coeFn u)).mul_bdd hC.aestronglyMeasurable
        (c := 2 * C) (Eventually.of_forall fun x =>
          (planarSplice_curl_term_bound (χ n) ω hUnit x).trans
            (mul_le_mul_of_nonneg_left (hC' x) two_pos.le))
    have hPI := integrable_mul_planarCurl u (L1.integrable_coeFn u) (P n) hP hPC
    have hQI := integrable_mul_planarCurl v (L1.integrable_coeFn v) (Q n) hQ hQC
    have hSum : Integrable (fun x => u x * planarExteriorDerivativeCoefficient (P n) x +
        v x * planarExteriorDerivativeCoefficient (Q n) x) volume := hPI.add hQI
    change (∫ x, z n x) = _ + _ - ∫ x, (v x - u x) * D₁ n x
    rw [← hU (P n) hP hPC, ← hV (Q n) hQ hQC, ← integral_add hPI hQI, ← integral_sub hSum hJI]
    apply integral_congr_ae
    filter_upwards with x
    have hF : fderiv ℝ (φ n) x = -fderiv ℝ (χ n) x := by
      change fderiv ℝ (fun y => 1 - χ n y) x = _
      rw [show (fun y => 1 - χ n y) = (fun _ : Plane => (1 : ℝ)) - χ n from rfl,
        fderiv_sub (differentiableAt_const _) ((hχ n).differentiable one_ne_zero x),
        fderiv_const_apply, zero_sub]
    simp only [z, P, Q,
      planarExteriorDerivativeCoefficient_smul _ (hφ n) _ hω,
      planarExteriorDerivativeCoefficient_smul _ (hχ n) _ hω, hF, neg_apply]
    dsimp [D, D₁]
    ring
  have hJ (n : ℕ) : |j n| ≤ 2 * ∫ x, |v x - u x| * ‖fderiv ℝ (χ n) x‖ := by
    have hC : Continuous (D₁ n) := by
      dsimp [D₁]
      fun_prop (disch := exact (hχ n).continuous_fderiv one_ne_zero)
    obtain ⟨C, hC'⟩ := hDeriv n
    have hDiff := (L1.integrable_coeFn v).sub (L1.integrable_coeFn u)
    have hGrad := (hχ n).continuous_fderiv one_ne_zero
    have hJI : Integrable (fun x => (v x - u x) * D₁ n x) volume :=
      hDiff.mul_bdd hC.aestronglyMeasurable (c := 2 * C) (Eventually.of_forall fun x =>
        (planarSplice_curl_term_bound (χ n) ω hUnit x).trans
          (mul_le_mul_of_nonneg_left (hC' x) two_pos.le))
    change |∫ x, (v x - u x) * D₁ n x| ≤ _
    refine abs_integral_le_integral_abs.trans ?_
    rw [← integral_const_mul]
    apply integral_mono_ae hJI.abs (by
      apply Integrable.const_mul
      exact hDiff.abs.mul_bdd hGrad.norm.aestronglyMeasurable
        (Eventually.of_forall fun x => by simpa using hC' x))
    filter_upwards with x
    rw [abs_mul, ← Real.norm_eq_abs (D₁ n x),
      show 2 * (|v x - u x| * ‖fderiv ℝ (χ n) x‖) =
        |v x - u x| * (2 * ‖fderiv ℝ (χ n) x‖) from mul_left_comm _ _ _]
    exact mul_le_mul_of_nonneg_left (planarSplice_curl_term_bound (χ n) ω hUnit x) (abs_nonneg _)
  have hDiffLim : Tendsto (fun n => |(∫ x, z n x) -
        (vectorMeasureOneFormEval U (P n) + vectorMeasureOneFormEval V (Q n))|) atTop
      (𝓝 (|(∫ x, y x) - (a + b)|)) :=
    (hZLim.sub (hLa.add hLb)).abs
  have hErrLim : |(∫ x, y x) - (a + b)| ≤ 2 * J := by
    apply le_of_tendsto_of_frequently hDiffLim
    refine hErr.mono fun n hn => ?_
    rw [hId n, sub_right_comm, sub_self, zero_sub, abs_neg]
    exact (hJ n).trans (mul_le_mul_of_nonneg_left hn two_pos.le)
  calc
    _ ≤ |(∫ x, y x) - (a + b)| + |a + b| := by
      change |∫ x, y x| ≤ _
      simpa only [sub_add_cancel] using abs_add_le ((∫ x, y x) - (a + b)) (a + b)
    _ ≤ U.variation.real Sᶜ + V.variation.real S + 2 * J := by
      have hab := (abs_add_le a b).trans (add_le_add ha hb)
      linarith only [hErrLim, hab]

/-- The hard splice has a finite boundary and its mass obeys the regional
test bound. -/
theorem exists_planarDensitySplice_boundary_mass_le
    (u v : Lp ℝ 1 (volume : Measure Plane)) (U V : VectorMeasure Plane Plane)
    [IsFiniteMeasure U.variation] [IsFiniteMeasure V.variation]
    (hU : HasPlanarDensityBoundary u U) (hV : HasPlanarDensityBoundary v V)
    (S : Set Plane) (hS : MeasurableSet S)
    (χ : ℕ → Plane → ℝ) (hχ : ∀ n, ContDiff ℝ 1 (χ n))
    (hRange : ∀ n x, χ n x ∈ Icc (0 : ℝ) 1)
    (hDeriv : ∀ n, ∃ C : ℝ, ∀ x, ‖fderiv ℝ (χ n) x‖ ≤ C)
    (hLim : ∀ x, Tendsto (fun n => χ n x) atTop
      (𝓝 ((S.indicator fun _ => (1 : ℝ)) x)))
    {J : ℝ} (hErr : ∃ᶠ n in atTop,
      (∫ x, |v x - u x| * ‖fderiv ℝ (χ n) x‖) ≤ J) :
    ∃ W : VectorMeasure Plane Plane, IsFiniteMeasure W.variation ∧
      HasPlanarDensityBoundary (planarDensitySplice S hS u v) W ∧
      W.variation.real univ ≤ U.variation.real Sᶜ + V.variation.real S + 2 * J := by
  have hTest := abs_planarDensitySplice_test_le u v U V hU hV S hS χ hχ hRange hDeriv hLim hErr
  obtain ⟨W, hFin, hW⟩ :=
    exists_planarDensityBoundary_of_boundary_test_bound (planarDensitySplice S hS u v) hTest
  let _ := hFin
  refine ⟨W, hFin, hW, planeVectorMeasure_variation_le_of_smooth_tests W fun ω hω hC hUnit => ?_⟩
  rw [← hW ω hω hC]
  exact hTest ω hω hC hUnit

end MinMax.FlatTorus
