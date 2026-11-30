import MinMax.FlatTorus.DensitySplice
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
  exact norm_covector_wedge_le_two_mul _ _ (hUnit x)

/-- A hard splice takes the second density on the chosen region and the
first density on its complement. -/
noncomputable abbrev planarDensitySplice
    (S : Set Plane) (hS : MeasurableSet S) (u v : Lp ℝ 1 (volume : Measure Plane)) :
    Lp ℝ 1 (volume : Measure Plane) :=
  densitySplice S hS u v

/-- The hard splice of two indicator densities is an indicator. -/
theorem ae_planarDensitySplice_eq_zero_or_one
    (S : Set Plane) (hS : MeasurableSet S) (u v : Lp ℝ 1 (volume : Measure Plane))
    (hu : ∀ᵐ x ∂(volume : Measure Plane), u x = 0 ∨ u x = 1)
    (hv : ∀ᵐ x ∂(volume : Measure Plane), v x = 0 ∨ v x = 1) :
    ∀ᵐ x ∂(volume : Measure Plane),
      planarDensitySplice S hS u v x = 0 ∨ planarDensitySplice S hS u v x = 1 :=
  ae_densitySplice_eq_zero_or_one S hS u v hu hv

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
  let j (n : ℕ) := ∫ x, (v x - u x) * D₁ n x
  have hφ (n : ℕ) : ContDiff ℝ 1 (φ n) := contDiff_const.sub (hχ n)
  have hUI := integrable_mul_planarCurl u (L1.integrable_coeFn u) ω hω hωC
  have hVI := integrable_mul_planarCurl v (L1.integrable_coeFn v) ω hω hωC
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
  apply abs_integral_densitySplice_le_of_approximation S hS u v U V ω hω.continuous.measurable
    hUnit D hUI hVI χ (fun n => (hχ n).continuous.measurable) hRange hLim
  refine hErr.mono fun n hn => ?_
  change |(∫ x, z n x) - (vectorMeasureOneFormEval U (P n) + vectorMeasureOneFormEval V (Q n))| ≤ 2 * J
  rw [hId n, sub_right_comm, sub_self, zero_sub, abs_neg]
  exact (hJ n).trans (mul_le_mul_of_nonneg_left hn two_pos.le)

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
