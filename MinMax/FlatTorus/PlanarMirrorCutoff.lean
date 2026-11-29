import MinMax.FlatTorus.PlanarRelativeBoundaryLift
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Approximating relative tests by interior tests

A smooth one-form with zero tangential trace on a line can be cut off near
that line. Its tangent component vanishes linearly toward the line, which
controls the cutoff derivative against every integrable density.
-/

namespace MinMax.FlatTorus

open Filter MeasureTheory Metric Set Topology

/-- The transition is locally constant outside its transition interval. -/
theorem smoothTransition_deriv_eq_zero_of_outside {t : ℝ} (ht : t ∉ Icc (0 : ℝ) 1) :
    deriv Real.smoothTransition t = 0 := by
  rcases lt_or_ge t 0 with h | h
  · have he : Real.smoothTransition =ᶠ[𝓝 t] fun _ => (0 : ℝ) := by
      filter_upwards [Iio_mem_nhds h] with y hy
      exact Real.smoothTransition.zero_of_nonpos hy.le
    rw [he.deriv_eq, deriv_const]
  · have h' : 1 < t := lt_of_not_ge fun hh => ht ⟨h, hh⟩
    have he : Real.smoothTransition =ᶠ[𝓝 t] fun _ => (1 : ℝ) := by
      filter_upwards [Ioi_mem_nhds h'] with y hy
      exact Real.smoothTransition.one_of_one_le hy.le
    rw [he.deriv_eq, deriv_const]

private theorem exists_abs_deriv_smoothTransition_le :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t, |deriv Real.smoothTransition t| ≤ C := by
  have hC : Continuous (deriv Real.smoothTransition) :=
    (Real.smoothTransition.contDiff (n := 1)).continuous_deriv le_rfl
  have hS : HasCompactSupport (deriv Real.smoothTransition) :=
    HasCompactSupport.of_support_subset_isCompact isCompact_Icc fun _ h =>
      not_not.mp fun hh => h (smoothTransition_deriv_eq_zero_of_outside hh)
  obtain ⟨C, hBound⟩ := hS.exists_bound_of_continuous hC
  exact ⟨max C 0, le_max_right _ _, fun t => (hBound t).trans (le_max_left _ _)⟩

set_option maxHeartbeats 1150000 in
/-- For the half-plane relative boundary bound, it suffices to test smooth
forms with compact support contained in its interior. -/
theorem planarBoundary_relative_bound_of_interior_test_bound
    (n : Plane →L[ℝ] ℝ) (hn : n ≠ 0) (u : Plane → ℝ) (hu : Integrable u volume) (B : ℝ)
    (hInterior : ∀ ω : Plane → Plane →L[ℝ] ℝ, ContDiff ℝ 1 ω → HasCompactSupport ω →
      tsupport ω ⊆ {x | 0 < n x} → (∀ x, ‖ω x‖ ≤ 1) →
      |∫ x in {x | 0 < n x}, u x * planarExteriorDerivativeCoefficient ω x| ≤ B) :
    ∀ ω : Plane → Plane →L[ℝ] ℝ, ContDiff ℝ 1 ω → HasCompactSupport ω →
      (∀ x, ‖ω x‖ ≤ 1) → (∀ x v, n x = 0 → n v = 0 → ω x v = 0) →
      |∫ x in {x | 0 < n x}, u x * planarExteriorDerivativeCoefficient ω x| ≤ B := by
  intro ω hω hωC hωNorm hTrace
  let S := {x : Plane | 0 < n x}
  let μ := (volume : Measure Plane).restrict S
  have hS : MeasurableSet S := measurableSet_lt measurable_const n.continuous.measurable
  let v := n (coordinateVector 0) • coordinateVector 1 - n (coordinateVector 1) • coordinateVector 0
  have hv : n v = 0 := by simp only [v, map_sub, map_smul, smul_eq_mul]; ring
  let g (x : Plane) := ω x v
  have hg : ContDiff ℝ 1 g := (ContinuousLinearMap.apply ℝ ℝ v).contDiff.comp hω
  have hgC : HasCompactSupport g := hωC.comp_left (g := fun l : Plane →L[ℝ] ℝ => l v) rfl
  obtain ⟨K, hLip⟩ := ContDiff.lipschitzWith_of_hasCompactSupport hgC hg one_ne_zero
  obtain ⟨w, hw⟩ : ∃ w : Plane, n w ≠ 0 := by
    by_contra! h
    apply hn
    exact ContinuousLinearMap.ext h
  let t := (n w)⁻¹ • w
  have ht : n t = 1 := by
    change n ((n w)⁻¹ • w) = 1
    rw [map_smul, smul_eq_mul, inv_mul_cancel₀ hw]
  let C := (K : ℝ) * ‖t‖
  have hC : 0 ≤ C := mul_nonneg K.coe_nonneg (norm_nonneg _)
  have hTang (x : Plane) : |g x| ≤ C * |n x| := by
    let y := x - n x • t
    have hy : n y = 0 := by
      change n (x - n x • t) = 0
      rw [map_sub, map_smul, smul_eq_mul, ht, mul_one, sub_self]
    have gy : g y = 0 := hTrace y v hy hv
    have he := hLip.dist_le_mul x y
    rw [Real.dist_eq, gy, sub_zero, dist_eq_norm] at he
    have hxy : x - y = n x • t := by dsimp [y]; abel
    rw [hxy, norm_smul, Real.norm_eq_abs] at he
    exact he.trans_eq (by dsimp [C]; ring)
  obtain ⟨M, hM, hTransDeriv⟩ := exists_abs_deriv_smoothTransition_le
  let k (j : ℕ) : ℝ := (j : ℝ) + 1
  have hk (j : ℕ) : 0 < k j := by dsimp [k]; positivity
  let y (j : ℕ) (x : Plane) := k j * n x - 1
  let χ (j : ℕ) (x : Plane) := Real.smoothTransition (y j x)
  let η (j : ℕ) (x : Plane) := χ j x • ω x
  have hχ (j : ℕ) : ContDiff ℝ 1 (χ j) := Real.smoothTransition.contDiff.comp
    ((contDiff_const.mul (n.contDiff : ContDiff ℝ 1 (⇑n))).sub contDiff_const)
  have hη (j : ℕ) : ContDiff ℝ 1 (η j) := (hχ j).smul hω
  have hηC (j : ℕ) : HasCompactSupport (η j) := hωC.smul_left (f := χ j)
  have hηNorm (j : ℕ) (x : Plane) : ‖η j x‖ ≤ 1 := by
    rw [show η j x = χ j x • ω x from rfl, norm_smul,
      Real.norm_of_nonneg (Real.smoothTransition.nonneg _)]
    exact (mul_le_mul_of_nonneg_right (Real.smoothTransition.le_one _) (norm_nonneg _)).trans
      (by simpa only [one_mul] using hωNorm x)
  have hSupport (j : ℕ) : tsupport (η j) ⊆ S := by
    have hClosed : IsClosed {x : Plane | (k j)⁻¹ ≤ n x} :=
      isClosed_le continuous_const n.continuous
    refine (closure_minimal ?_ hClosed).trans ?_
    · intro x hx
      by_contra! hb
      change ¬ (k j)⁻¹ ≤ n x at hb
      apply hx
      have hy : y j x ≤ 0 := by
        change k j * n x - 1 ≤ 0
        have hh := mul_le_mul_of_nonneg_left (lt_of_not_ge hb).le (hk j).le
        rw [mul_inv_cancel₀ (hk j).ne'] at hh
        linarith
      change χ j x • ω x = 0
      rw [show χ j x = 0 from Real.smoothTransition.zero_of_nonpos hy, zero_smul]
    · intro x hx
      exact (inv_pos.mpr (hk j)).trans_le hx
  have hDχ (j : ℕ) (x : Plane) : fderiv ℝ (χ j) x =
      (k j * deriv Real.smoothTransition (y j x)) • n := by
    have hY : HasFDerivAt (y j) (k j • n) x := (n.hasFDerivAt.const_smul (k j)).sub_const 1
    have hStep := ((Real.smoothTransition.contDiff (n := 1)).differentiable one_ne_zero (y j x)).hasDerivAt
    exact (hStep.comp_hasFDerivAt x hY).fderiv.trans (by rw [smul_smul, mul_comm])
  have hCurl (j : ℕ) (x : Plane) : planarExteriorDerivativeCoefficient (η j) x =
      χ j x * planarExteriorDerivativeCoefficient ω x +
        (k j * deriv Real.smoothTransition (y j x)) * g x := by
    have he (a : Plane) : fderiv ℝ (η j) x a =
        fderiv ℝ (χ j) x a • ω x + χ j x • fderiv ℝ ω x a := by
      have h := (((hχ j).differentiable one_ne_zero x).hasFDerivAt.smul
        (hω.differentiable one_ne_zero x).hasFDerivAt).fderiv
      have hForm : χ j • ω = η j := rfl
      rw [hForm] at h
      simpa only [add_apply, ContinuousLinearMap.smulRight_apply, smul_apply, add_comm] using
        congrArg (fun L : Plane →L[ℝ] Plane →L[ℝ] ℝ => L a) h
    have hG : g x = n (coordinateVector 0) * ω x (coordinateVector 1) -
        n (coordinateVector 1) * ω x (coordinateVector 0) := by
      simp only [g, v, map_sub, map_smul, smul_eq_mul]
    simp only [planarExteriorDerivativeCoefficient, he, hDχ, smul_apply, smul_eq_mul, hG, add_apply]
    ring
  let D := 2 * M * C
  have hError (j : ℕ) (x : Plane) :
      |(k j * deriv Real.smoothTransition (y j x)) * g x| ≤ D := by
    by_cases hY : y j x ∈ Icc (0 : ℝ) 1
    · have hX : 0 ≤ n x := by
        have h' : 0 ≤ k j * n x - 1 := hY.1
        exact nonneg_of_mul_nonneg_right (by linarith) (hk j)
      have hTwo : k j * |n x| ≤ 2 := by
        rw [abs_of_nonneg hX]
        have h' : k j * n x - 1 ≤ 1 := hY.2
        linarith
      rw [abs_mul, abs_mul, abs_of_pos (hk j)]
      calc
        _ ≤ (k j * M) * (C * |n x|) := by
          gcongr
          · exact hTransDeriv _
          · exact hTang x
        _ = k j * |n x| * (M * C) := by ring
        _ ≤ D := by
          simpa only [D, mul_assoc] using mul_le_mul_of_nonneg_right hTwo (mul_nonneg hM hC)
    · rw [smoothTransition_deriv_eq_zero_of_outside hY, mul_zero, zero_mul, abs_zero]
      exact mul_nonneg (mul_nonneg two_pos.le hM) hC
  have hBoundIntegrable : Integrable (fun x => |u x| * (|planarExteriorDerivativeCoefficient ω x| + D)) μ := by
    have hCurlContinuous := continuous_planarExteriorDerivativeCoefficient hω
    obtain ⟨R, hR⟩ := (hasCompactSupport_planarExteriorDerivativeCoefficient hωC).exists_bound_of_continuous
      hCurlContinuous
    have hBdd : ∀ x, ‖|planarExteriorDerivativeCoefficient ω x| + D‖ ≤ R + D := by
      intro x
      rw [Real.norm_of_nonneg (add_nonneg (abs_nonneg _) (mul_nonneg (mul_nonneg two_pos.le hM) hC))]
      change |planarExteriorDerivativeCoefficient ω x| + D ≤ R + D
      simpa only [Real.norm_eq_abs, add_comm] using add_le_add_right (hR x) D
    exact hu.abs.restrict.mul_bdd (hCurlContinuous.abs.add continuous_const).aestronglyMeasurable
      (Eventually.of_forall hBdd)
  have hLimPoint : ∀ᵐ x ∂μ, Tendsto (fun j => u x * planarExteriorDerivativeCoefficient (η j) x) atTop
      (𝓝 (u x * planarExteriorDerivativeCoefficient ω x)) := by
    filter_upwards [ae_restrict_mem hS] with x hx
    have hx' : 0 < n x := hx
    have hLarge : ∀ᶠ j : ℕ in atTop, 2 / n x < (j : ℝ) :=
      tendsto_natCast_atTop_atTop.eventually (eventually_gt_atTop _)
    apply tendsto_const_nhds.congr'
    filter_upwards [hLarge] with j hj
    have hy : 1 < y j x := by
      have hh := (div_lt_iff₀ hx').mp hj
      change 1 < ((j : ℝ) + 1) * n x - 1
      linarith
    have hOne : χ j x = 1 := Real.smoothTransition.one_of_one_le hy.le
    have hZero : deriv Real.smoothTransition (y j x) = 0 :=
      smoothTransition_deriv_eq_zero_of_outside fun h => hy.not_ge h.2
    rw [hCurl, hOne, hZero, one_mul, mul_zero, zero_mul, add_zero]
  have hIntLim := tendsto_integral_of_dominated_convergence
    (fun x => |u x| * (|planarExteriorDerivativeCoefficient ω x| + D))
    (fun j => hu.restrict.aestronglyMeasurable.mul (continuous_planarExteriorDerivativeCoefficient (hη j)).aestronglyMeasurable)
    hBoundIntegrable (fun j => Eventually.of_forall fun x => by
      rw [Real.norm_eq_abs, Pi.mul_apply, abs_mul, hCurl]
      apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
      refine (abs_add_le _ _).trans (add_le_add ?_ (hError j x))
      rw [abs_mul, abs_of_nonneg (Real.smoothTransition.nonneg _)]
      exact mul_le_of_le_one_left (abs_nonneg _) (Real.smoothTransition.le_one _)) hLimPoint
  exact le_of_tendsto hIntLim.abs (Eventually.of_forall fun j => hInterior (η j) (hη j) (hηC j) (hSupport j) (hηNorm j))

/-- Finite boundary tests supported inside a half-plane give a finite
boundary for its even extension across the mirror. -/
theorem exists_planarDensityBoundary_of_reflection_interior_bound
    (J : Plane ≃ₗᵢ[ℝ] Plane) (n : Plane →L[ℝ] ℝ) (hn : n ≠ 0)
    (hReverse : ∀ x, n (J x) = -n x)
    (hFix : ∀ x, n x = 0 → J x = x) (hDet : LinearMap.det J.toLinearEquiv.toLinearMap = -1)
    (u : Lp ℝ 1 (volume : Measure Plane)) (hEven : ∀ᵐ x ∂(volume : Measure Plane), u (J x) = u x)
    (B : ℝ)
    (hInterior : ∀ ω : Plane → Plane →L[ℝ] ℝ, ContDiff ℝ 1 ω → HasCompactSupport ω →
      tsupport ω ⊆ {x | 0 < n x} → (∀ x, ‖ω x‖ ≤ 1) →
      |∫ x in {x | 0 < n x}, u x * planarExteriorDerivativeCoefficient ω x| ≤ B) :
    ∃ U : VectorMeasure Plane Plane, IsFiniteMeasure U.variation ∧ HasPlanarDensityBoundary u U :=
  exists_planarDensityBoundary_of_reflection_relative_bound J n hn hReverse hFix hDet u hEven B
    (planarBoundary_relative_bound_of_interior_test_bound n hn u (L1.integrable_coeFn u) B hInterior)

end MinMax.FlatTorus
