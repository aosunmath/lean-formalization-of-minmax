import MinMax.FlatTorus.PlanarRelativeBoundaryLift
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

/-!
# Removing one point from planar perimeter tests

For bounded densities, smooth unit tests avoiding a point give the same
boundary bound as unrestricted compact tests. Shrinking a cutoff in two
dimensions makes the integral of its derivative tend to zero.
-/

namespace MinMax.FlatTorus

open Filter MeasureTheory Metric Set Topology

private theorem integral_norm_fderiv_scaled_translate (ρ : Plane → ℝ) (hρ : ContDiff ℝ 1 ρ)
    (p : Plane) {r : ℝ} (hr : 0 < r) :
    (∫ x, ‖fderiv ℝ (fun y => ρ (r • (y - p))) x‖) =
      r⁻¹ * ∫ x, ‖fderiv ℝ ρ x‖ := by
  have hd (x : Plane) : fderiv ℝ (fun y => ρ (r • (y - p))) x = r • fderiv ℝ ρ (r • (x - p)) := by
    have hlin := ((hasFDerivAt_id (𝕜 := ℝ) x).sub_const p).const_smul r
    have h := (((hρ.differentiable one_ne_zero (r • (x - p))).hasFDerivAt).comp x hlin).fderiv
    have he : fderiv ℝ (fun y => ρ (r • (y - p))) x =
        (fderiv ℝ ρ (r • (x - p))).comp (r • ContinuousLinearMap.id ℝ Plane) := h
    rw [he, ContinuousLinearMap.comp_smul, ContinuousLinearMap.comp_id]
  simp_rw [hd, norm_smul, Real.norm_of_nonneg hr.le]
  rw [integral_const_mul, integral_sub_right_eq_self (f := fun x : Plane => ‖fderiv ℝ ρ (r • x)‖),
    Measure.integral_comp_smul_of_nonneg volume (fun x : Plane => ‖fderiv ℝ ρ x‖) r (hR := hr.le)]
  have hDim : Module.finrank ℝ Plane = 2 := by simp [Plane]
  rw [hDim, smul_eq_mul, ← mul_assoc]
  congr 1
  field_simp

set_option maxHeartbeats 1700000 in
/-- Deleting one point from the supports of the compact unit tests in a
prescribed region does not change the boundary bound of a bounded density. -/
theorem planarBoundary_test_bound_on_of_punctured_test_bound
    (S : Set Plane) (p : Plane) (u : Plane → ℝ) (hu : Integrable u volume)
    (hBound : ∀ᵐ x ∂(volume : Measure Plane), |u x| ≤ 1) (B : ℝ)
    (hPuncture : ∀ ω : Plane → Plane →L[ℝ] ℝ, ContDiff ℝ 1 ω → HasCompactSupport ω →
      tsupport ω ⊆ S → p ∉ tsupport ω → (∀ x, ‖ω x‖ ≤ 1) →
        |∫ x, u x * planarExteriorDerivativeCoefficient ω x| ≤ B) :
    ∀ ω : Plane → Plane →L[ℝ] ℝ, ContDiff ℝ 1 ω → HasCompactSupport ω →
      tsupport ω ⊆ S → (∀ x, ‖ω x‖ ≤ 1) → |∫ x, u x * planarExteriorDerivativeCoefficient ω x| ≤ B := by
  intro ω hω hωC hωSupport hωNorm
  let b : ContDiffBump (0 : Plane) := ⟨1, 2, one_pos, one_lt_two⟩
  let r (j : ℕ) : ℝ := (j : ℝ) + 1
  have hr (j : ℕ) : 0 < r j := by dsimp [r]; positivity
  let ρ (j : ℕ) (x : Plane) := b (r j • (x - p))
  let χ (j : ℕ) (x : Plane) := 1 - ρ j x
  let η (j : ℕ) (x : Plane) := χ j x • ω x
  have hρ (j : ℕ) : ContDiff ℝ 1 (ρ j) :=
    b.contDiff.comp ((contDiff_id.sub contDiff_const).const_smul (r j))
  have hρC (j : ℕ) : HasCompactSupport (ρ j) := by
    apply HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall p (2 / r j))
    intro x hx
    have hb : r j • (x - p) ∈ Function.support b := hx
    rw [b.support_eq] at hb
    have hn : ‖r j • (x - p)‖ < 2 := by simpa only [mem_ball, dist_zero_right] using hb
    rw [norm_smul, Real.norm_of_nonneg (hr j).le] at hn
    exact mem_closedBall.mpr (by rw [dist_eq_norm]; exact (le_div_iff₀ (hr j)).mpr (by linarith))
  have hχ (j : ℕ) : ContDiff ℝ 1 (χ j) := contDiff_const.sub (hρ j)
  have hη (j : ℕ) : ContDiff ℝ 1 (η j) := (hχ j).smul hω
  have hηC (j : ℕ) : HasCompactSupport (η j) := hωC.smul_left (f := χ j)
  have hηNorm (j : ℕ) (x : Plane) : ‖η j x‖ ≤ 1 := by
    change ‖χ j x • ω x‖ ≤ 1
    have hχ₀ : 0 ≤ χ j x := sub_nonneg.mpr b.le_one
    have hχ₁ : χ j x ≤ 1 := sub_le_self _ b.nonneg
    rw [norm_smul, Real.norm_of_nonneg hχ₀]
    exact (mul_le_mul_of_nonneg_right hχ₁ (norm_nonneg _)).trans (by simpa only [one_mul] using hωNorm x)
  have hP (j : ℕ) : p ∉ tsupport (η j) := by
    have he : Function.support (η j) ⊆ (ball p (1 / r j))ᶜ := by
      intro x hx
      by_contra! hh
      rw [mem_compl_iff, not_not] at hh
      have hIn : r j • (x - p) ∈ closedBall (0 : Plane) b.rIn := by
        rw [mem_closedBall, dist_zero_right, norm_smul, Real.norm_of_nonneg (hr j).le]
        change r j * ‖x - p‖ ≤ 1
        have hd : ‖x - p‖ < 1 / r j := by simpa only [mem_ball, dist_eq_norm] using hh
        exact le_of_lt (by simpa only [mul_comm] using (lt_div_iff₀ (hr j)).mp hd)
      apply hx
      change (1 - ρ j x) • ω x = 0
      rw [show ρ j x = 1 from b.one_of_mem_closedBall hIn, sub_self, zero_smul]
    have ht := closure_minimal he isOpen_ball.isClosed_compl
    exact fun hp => (ht hp) (mem_ball_self (div_pos one_pos (hr j)))
  let E (j : ℕ) (x : Plane) := fderiv ℝ (ρ j) x (coordinateVector 0) * ω x (coordinateVector 1) -
    fderiv ℝ (ρ j) x (coordinateVector 1) * ω x (coordinateVector 0)
  have hECont (j : ℕ) : Continuous (E j) := by
    dsimp only [E]
    fun_prop (disch := exact (hρ j).continuous_fderiv one_ne_zero)
  have hCurl (j : ℕ) (x : Plane) : planarExteriorDerivativeCoefficient (η j) x =
      χ j x * planarExteriorDerivativeCoefficient ω x - E j x := by
    have hD (v : Plane) : fderiv ℝ (η j) x v =
        χ j x • fderiv ℝ ω x v - fderiv ℝ (ρ j) x v • ω x := by
      have h := (((hχ j).differentiable one_ne_zero x).hasFDerivAt.smul
        (hω.differentiable one_ne_zero x).hasFDerivAt).fderiv
      have he : χ j • ω = η j := rfl
      rw [he] at h
      have hχD : fderiv ℝ (χ j) x = -fderiv ℝ (ρ j) x :=
        (((hasFDerivAt_const (c := (1 : ℝ)) (x := x)).sub
          ((hρ j).differentiable one_ne_zero x).hasFDerivAt).fderiv.trans (zero_sub _))
      simpa only [add_apply, ContinuousLinearMap.smulRight_apply, smul_apply, hχD, neg_apply, neg_smul, sub_eq_add_neg] using
        congrArg (fun L : Plane →L[ℝ] Plane →L[ℝ] ℝ => L v) h
    simp only [planarExteriorDerivativeCoefficient, hD, smul_apply, sub_apply, smul_eq_mul, E]
    ring
  have hENorm (j : ℕ) (x : Plane) : |E j x| ≤ 2 * ‖fderiv ℝ (ρ j) x‖ := by
    have h₁ (i : Fin 2) : ‖coordinateVector i‖ = 1 := by simp [coordinateVector, PiLp.norm_single]
    have hωEval (i : Fin 2) : |ω x (coordinateVector i)| ≤ 1 := by
      rw [← Real.norm_eq_abs]
      exact ((ω x).le_opNorm _).trans (by rw [h₁, mul_one]; exact hωNorm x)
    have hρEval (i : Fin 2) : |fderiv ℝ (ρ j) x (coordinateVector i)| ≤ ‖fderiv ℝ (ρ j) x‖ := by
      rw [← Real.norm_eq_abs]
      simpa only [h₁, mul_one] using (fderiv ℝ (ρ j) x).le_opNorm (coordinateVector i)
    have hPair (i k : Fin 2) : |fderiv ℝ (ρ j) x (coordinateVector i) * ω x (coordinateVector k)| ≤
        ‖fderiv ℝ (ρ j) x‖ := by
      rw [abs_mul]
      exact (mul_le_mul (hρEval i) (hωEval k) (abs_nonneg _) (norm_nonneg _)).trans_eq (mul_one _)
    rw [two_mul]
    have he : |E j x| ≤
        |fderiv ℝ (ρ j) x (coordinateVector 0) * ω x (coordinateVector 1)| +
          |fderiv ℝ (ρ j) x (coordinateVector 1) * ω x (coordinateVector 0)| := by
      simpa only [E, Real.norm_eq_abs] using norm_sub_le
        (fderiv ℝ (ρ j) x (coordinateVector 0) * ω x (coordinateVector 1))
        (fderiv ℝ (ρ j) x (coordinateVector 1) * ω x (coordinateVector 0))
    exact he.trans (add_le_add (hPair 0 1) (hPair 1 0))
  have hDerivI (j : ℕ) : Integrable (fun x => ‖fderiv ℝ (ρ j) x‖) (volume : Measure Plane) :=
    ((hρ j).continuous_fderiv one_ne_zero).norm.integrable_of_hasCompactSupport ((hρC j).fderiv ℝ).norm
  have hEI (j : ℕ) : Integrable (fun x => u x * E j x) (volume : Measure Plane) := by
    apply ((hDerivI j).const_mul 2).mono' (hu.aestronglyMeasurable.mul (hECont j).aestronglyMeasurable)
    filter_upwards [hBound] with x hx
    rw [Real.norm_eq_abs, Pi.mul_apply, abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) hx).trans (hENorm j x)
  have hELim : Tendsto (fun j => ∫ x, u x * E j x) atTop (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    let C := ∫ x, ‖fderiv ℝ (b : Plane → ℝ) x‖
    have hrAtTop : Tendsto r atTop atTop := tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
    have hLim : Tendsto (fun j => 2 * ((r j)⁻¹ * C)) atTop (𝓝 0) := by
      simpa only [Function.comp_apply, zero_mul, mul_zero] using ((tendsto_inv_atTop_zero.comp hrAtTop).mul_const C).const_mul 2
    refine squeeze_zero (fun _ => norm_nonneg _) (fun j => ?_) hLim
    rw [Real.norm_eq_abs]
    calc
      _ ≤ ∫ x, |u x * E j x| := abs_integral_le_integral_abs
      _ ≤ ∫ x, 2 * ‖fderiv ℝ (ρ j) x‖ := by
        apply integral_mono_ae (hEI j).abs ((hDerivI j).const_mul 2)
        filter_upwards [hBound] with x hx
        rw [abs_mul]
        exact (mul_le_of_le_one_left (abs_nonneg _) hx).trans (hENorm j x)
      _ = _ := by rw [integral_const_mul, integral_norm_fderiv_scaled_translate b b.contDiff p (hr j)]
  let curl := planarExteriorDerivativeCoefficient ω
  have hcurl : Continuous curl := continuous_planarExteriorDerivativeCoefficient hω
  obtain ⟨A, hA⟩ := (hasCompactSupport_planarExteriorDerivativeCoefficient hωC).exists_bound_of_continuous hcurl
  have hBase : Integrable (fun x => u x * curl x) (volume : Measure Plane) :=
    hu.mul_bdd hcurl.aestronglyMeasurable (Eventually.of_forall hA)
  have hBaseLim : Tendsto (fun j => ∫ x, χ j x * (u x * curl x)) atTop (𝓝 (∫ x, u x * curl x)) := by
    refine tendsto_integral_of_dominated_convergence (fun x => |u x * curl x|)
      (fun j => (hχ j).continuous.aestronglyMeasurable.mul hBase.aestronglyMeasurable) hBase.abs ?_ ?_
    · intro j
      filter_upwards with x
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (sub_nonneg.mpr b.le_one : 0 ≤ χ j x)]
      exact mul_le_of_le_one_left (abs_nonneg _) (sub_le_self _ b.nonneg)
    · filter_upwards [(countable_singleton p).ae_notMem volume] with x hx
      rw [mem_singleton_iff] at hx
      have hn : 0 < ‖x - p‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hx)
      have hLarge : ∀ᶠ j : ℕ in atTop, 2 / ‖x - p‖ < (j : ℝ) :=
        tendsto_natCast_atTop_atTop.eventually (eventually_gt_atTop _)
      apply tendsto_const_nhds.congr'
      filter_upwards [hLarge] with j hj
      have hh : 2 < r j * ‖x - p‖ := by
        have he := (div_lt_iff₀ hn).mp hj
        dsimp [r]
        linarith
      have hz : ρ j x = 0 := by
        have hNot : r j • (x - p) ∉ Function.support (b : Plane → ℝ) := by
          rw [b.support_eq, mem_ball, dist_zero_right, norm_smul, Real.norm_of_nonneg (hr j).le]
          exact not_lt_of_ge hh.le
        exact not_not.mp hNot
      change u x * curl x = (1 - ρ j x) * (u x * curl x)
      rw [hz, sub_zero, one_mul]
  have hCombined : Tendsto (fun j => ∫ x, u x * planarExteriorDerivativeCoefficient (η j) x) atTop
      (𝓝 (∫ x, u x * curl x)) := by
    have he (j : ℕ) : (∫ x, u x * planarExteriorDerivativeCoefficient (η j) x) =
        (∫ x, χ j x * (u x * curl x)) - ∫ x, u x * E j x := by
      have hχBase : Integrable (fun x => χ j x * (u x * curl x)) (volume : Measure Plane) :=
        hBase.bdd_mul (hχ j).continuous.aestronglyMeasurable (Eventually.of_forall fun x => by
          rw [Real.norm_of_nonneg (sub_nonneg.mpr b.le_one : 0 ≤ χ j x)]
          exact sub_le_self _ b.nonneg)
      rw [← integral_sub hχBase (hEI j)]
      apply integral_congr_ae
      filter_upwards with x
      rw [hCurl]
      dsimp only [curl]
      ring
    simp_rw [he]
    simpa only [sub_zero] using hBaseLim.sub hELim
  exact le_of_tendsto hCombined.abs (Eventually.of_forall fun j => hPuncture (η j) (hη j) (hηC j)
    ((tsupport_smul_subset_right (χ j) ω).trans hωSupport) (hP j) (hηNorm j))

/-- On a prescribed region, finitely many punctures leave the unit-test
bound unchanged for bounded planar densities. -/
theorem planarBoundary_test_bound_on_of_finset_punctured_test_bound
    (S : Set Plane) (T : Finset Plane) (u : Plane → ℝ) (hu : Integrable u volume)
    (hBound : ∀ᵐ x ∂(volume : Measure Plane), |u x| ≤ 1) (B : ℝ)
    (hPunctured : ∀ ω : Plane → Plane →L[ℝ] ℝ, ContDiff ℝ 1 ω → HasCompactSupport ω →
      tsupport ω ⊆ S \ (↑T : Set Plane) → (∀ x, ‖ω x‖ ≤ 1) →
        |∫ x, u x * planarExteriorDerivativeCoefficient ω x| ≤ B) :
    ∀ ω : Plane → Plane →L[ℝ] ℝ, ContDiff ℝ 1 ω → HasCompactSupport ω →
      tsupport ω ⊆ S → (∀ x, ‖ω x‖ ≤ 1) → |∫ x, u x * planarExteriorDerivativeCoefficient ω x| ≤ B := by
  classical
  induction T using Finset.induction_on with
  | empty => simpa only [Finset.coe_empty, sdiff_empty] using hPunctured
  | @insert p T hp ih =>
    refine ih (planarBoundary_test_bound_on_of_punctured_test_bound (S \ (↑T : Set Plane)) p u hu hBound B ?_)
    intro ω hω hωC hωS hωp hωNorm
    apply hPunctured ω hω hωC _ hωNorm
    intro x hx
    exact ⟨(hωS hx).1, by
      rw [Finset.coe_insert, Set.mem_insert_iff]
      rintro (hx' | hx')
      · exact hωp (hx' ▸ hx)
      · exact (hωS hx).2 hx'⟩

/-- On the whole plane, deleting a point from the test supports preserves the bound. -/
theorem planarBoundary_test_bound_of_punctured_test_bound
    (p : Plane) (u : Plane → ℝ) (hu : Integrable u volume)
    (hBound : ∀ᵐ x ∂(volume : Measure Plane), |u x| ≤ 1) (B : ℝ)
    (hPuncture : ∀ ω : Plane → Plane →L[ℝ] ℝ, ContDiff ℝ 1 ω → HasCompactSupport ω →
      p ∉ tsupport ω → (∀ x, ‖ω x‖ ≤ 1) → |∫ x, u x * planarExteriorDerivativeCoefficient ω x| ≤ B) :
    ∀ ω : Plane → Plane →L[ℝ] ℝ, ContDiff ℝ 1 ω → HasCompactSupport ω →
      (∀ x, ‖ω x‖ ≤ 1) → |∫ x, u x * planarExteriorDerivativeCoefficient ω x| ≤ B := by
  intro ω hω hωC hωNorm
  exact planarBoundary_test_bound_on_of_punctured_test_bound univ p u hu hBound B
    (fun η hη hηC _ hp hηNorm => hPuncture η hη hηC hp hηNorm)
    ω hω hωC (subset_univ _) hωNorm

/-- A bounded density with a finite boundary test bound away from a point
has a finite planar vector-measure boundary. -/
theorem exists_planarDensityBoundary_of_punctured_test_bound
    (p : Plane) (u : Lp ℝ 1 (volume : Measure Plane))
    (hBound : ∀ᵐ x ∂(volume : Measure Plane), |u x| ≤ 1) (B : ℝ)
    (hPuncture : ∀ ω : Plane → Plane →L[ℝ] ℝ, ContDiff ℝ 1 ω → HasCompactSupport ω →
      p ∉ tsupport ω → (∀ x, ‖ω x‖ ≤ 1) → |∫ x, u x * planarExteriorDerivativeCoefficient ω x| ≤ B) :
    ∃ U : VectorMeasure Plane Plane, IsFiniteMeasure U.variation ∧ HasPlanarDensityBoundary u U :=
  exists_planarDensityBoundary_of_boundary_test_bound u
    (planarBoundary_test_bound_of_punctured_test_bound p u (L1.integrable_coeFn u) hBound B hPuncture)

end MinMax.FlatTorus
