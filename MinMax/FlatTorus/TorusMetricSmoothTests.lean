import MinMax.FlatTorus.TorusLipschitzTestApproximation
import MinMax.FlatTorus.QuotientRelativeMetricCurrentContinuity

/-! # Smooth approximation of torus metric-current tests -/

namespace MinMax.FlatTorus

open Filter MeasureTheory Metric Set Topology
open MinMax.MetricCurrent
open scoped ContDiff NNReal

variable {basis : LatticeBasis}

/-- The quotient metric preserves the Lipschitz bound of a periodic lift. -/
theorem lipschitzWith_of_torusLift (f : Torus basis → ℝ) {K : ℝ≥0}
    (h : LipschitzWith K (fun p : Plane => f (p : Torus basis))) : LipschitzWith K f := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  by_cases hK : K = 0
  · obtain ⟨p, rfl⟩ := QuotientAddGroup.mk_surjective x
    obtain ⟨q, rfl⟩ := QuotientAddGroup.mk_surjective y
    simpa only [hK, NNReal.coe_zero, zero_mul] using h.dist_le_mul p q
  have hK' : 0 < (K : ℝ) := by exact_mod_cast pos_of_ne_zero hK
  rw [show dist x y = ‖x - y‖ from dist_eq_norm _ _, ← div_le_iff₀' hK']
  apply (QuotientAddGroup.le_norm_iff (x := x - y)).mpr
  intro v hv
  obtain ⟨p, hp⟩ := QuotientAddGroup.mk_surjective y
  have hpx : ((v + p : Plane) : Torus basis) = x := by
    rw [QuotientAddGroup.mk_add, hv, hp, sub_add_cancel]
  have hlip := h.dist_le_mul (v + p) p
  rw [div_le_iff₀' hK']
  simpa only [hpx, hp, dist_eq_norm, add_sub_cancel_right] using hlip

/-- A Lipschitz test on the torus has uniformly convergent smooth
approximants with any given positive upper bound on its Lipschitz constant. -/
theorem exists_smoothTorusLipschitzTest_approximation_of_bound
    (f : LipschitzTest (Torus basis)) (K : ℝ≥0) (hK : 0 < (K : ℝ))
    (hF : f.lipschitzConstant ≤ K) :
    ∃ (g : ℕ → LipschitzTest (Torus basis)),
      (∀ n, ContDiff ℝ ∞ (fun p : Plane => g n (p : Torus basis))) ∧
      (∀ n, (g n).lipschitzConstant ≤ K) ∧
      ∃ ε : ℕ → ℝ, (∀ n, 0 ≤ ε n) ∧ Tendsto ε atTop (𝓝 0) ∧
        ∀ n q, dist (g n q) (f q) ≤ ε n := by
  have hLip : LipschitzWith K f := f.lipschitzWith.weaken hF
  let f₀ (q : Torus basis) := f q / (K : ℝ)
  have h₀ : LipschitzWith 1 f₀ := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    have hxy := hLip.dist_le_mul x y
    rw [Real.dist_eq] at hxy
    rw [NNReal.coe_one, one_mul, Real.dist_eq]
    dsimp [f₀]
    rw [← sub_div, abs_div, abs_of_pos hK, div_le_iff₀ hK, mul_comm]
    exact hxy
  let ε (n : ℕ) : ℝ := 1 / (n + 1 : ℝ)
  have hε (n : ℕ) : 0 < ε n := by dsimp [ε]; positivity
  choose g hg using fun n => exists_smoothTorusTest_approximation_of_lipschitzWith_one f₀ h₀ (hε n)
  have hgSmooth (n : ℕ) : ContDiff ℝ ∞ (fun p : Plane => g n (p : Torus basis)) := (hg n).1
  have hg₁ (n : ℕ) : LipschitzWith 1 (g n) := by
    apply lipschitzWith_of_torusLift
    refine lipschitzWith_of_nnnorm_fderiv_le ((hgSmooth n).differentiable (by simp)) fun p => ?_
    exact_mod_cast (show ‖fderiv ℝ (fun z : Plane => g n (z : Torus basis)) p‖ ≤ 1 by
      rw [← testDerivative_coe]
      exact (hg n).2.1 (p : Torus basis))
  let G (n : ℕ) : LipschitzTest (Torus basis) :=
    ⟨fun q => (K : ℝ) * g n q, K, by
      apply LipschitzWith.of_dist_le_mul
      intro x y
      have hxy := (hg₁ n).dist_le_mul x y
      rw [NNReal.coe_one, one_mul, Real.dist_eq] at hxy
      rw [Real.dist_eq, ← mul_sub, abs_mul, abs_of_pos hK]
      exact mul_le_mul_of_nonneg_left hxy hK.le⟩
  have hGSmooth (n : ℕ) : ContDiff ℝ ∞ (fun p : Plane => G n (p : Torus basis)) := by
    change ContDiff ℝ ∞ (fun p : Plane => (K : ℝ) * g n (p : Torus basis))
    exact contDiff_const.mul (hgSmooth n)
  refine ⟨G, hGSmooth, fun _ => le_rfl,
    fun n => (K : ℝ) * ε n, fun n => by positivity, ?_, ?_⟩
  · simpa only [mul_zero] using
      (tendsto_one_div_add_atTop_nhds_zero_nat.const_mul (K : ℝ))
  · intro n q
    have hMul : (K : ℝ) * f₀ q = f q := by
      dsimp [f₀]
      field_simp
    have hDist : dist (G n q) (f q) = (K : ℝ) * dist (g n q) (f₀ q) := by
      change dist ((K : ℝ) * g n q) (f q) = _
      rw [← hMul, Real.dist_eq, Real.dist_eq, ← mul_sub, abs_mul, abs_of_pos hK]
    rw [hDist]
    exact mul_le_mul_of_nonneg_left ((hg n).2.2 q).le hK.le

/-- Each bundled Lipschitz test on the torus has uniformly convergent
smooth approximants with a common Lipschitz bound. -/
theorem exists_smoothTorusLipschitzTest_approximation (f : LipschitzTest (Torus basis)) :
    ∃ (g : ℕ → LipschitzTest (Torus basis)) (K : ℝ≥0),
      (∀ n, ContDiff ℝ ∞ (fun p : Plane => g n (p : Torus basis))) ∧
      (∀ n, (g n).lipschitzConstant ≤ K) ∧
      ∃ ε : ℕ → ℝ, (∀ n, 0 ≤ ε n) ∧ Tendsto ε atTop (𝓝 0) ∧
        ∀ n q, dist (g n q) (f q) ≤ ε n := by
  let K : ℝ≥0 := f.lipschitzConstant + 1
  obtain ⟨g, hg⟩ := exists_smoothTorusLipschitzTest_approximation_of_bound f K
    (by dsimp [K]; positivity) (le_add_of_nonneg_right zero_le_one)
  exact ⟨g, K, hg⟩

private theorem metricOneCurrent_abs_sub_action_le
    (T : MetricOneCurrent (Torus basis)) (f g π : LipschitzTest (Torus basis))
    (ε : ℝ) (h : ∀ q, dist (g q) (f q) ≤ ε) :
    |T.action g π - T.action f π| ≤
      (π.lipschitzConstant : ℝ) * ((T.control : Measure (Torus basis)).real univ * ε) := by
  have hEval := T.mass_le (g.add (f.smul (-1))) π
  rw [T.add_left, T.smul_left, neg_one_mul, ← sub_eq_add_neg] at hEval
  refine hEval.trans (mul_le_mul_of_nonneg_left ?_ π.lipschitzConstant.coe_nonneg)
  change (∫ q, |g.add (f.smul (-1)) q| ∂(T.control : Measure (Torus basis))) ≤
    (T.control : Measure (Torus basis)).real univ • ε
  rw [← integral_const]
  apply integral_mono_of_nonneg (Eventually.of_forall fun _ => abs_nonneg _) (integrable_const ε)
  filter_upwards [] with q
  change |g q + -1 * f q| ≤ ε
  simpa only [Real.dist_eq, neg_one_mul, ← sub_eq_add_neg] using h q

private theorem metricOneCurrent_tendsto_action_of_uniform_coefficient
    (T : MetricOneCurrent (Torus basis)) (f π : LipschitzTest (Torus basis))
    (g : ℕ → LipschitzTest (Torus basis)) (ε : ℕ → ℝ)
    (hε : Tendsto ε atTop (𝓝 0)) (h : ∀ n q, dist (g n q) (f q) ≤ ε n) :
    Tendsto (fun n => T.action (g n) π) atTop (𝓝 (T.action f π)) := by
  apply tendsto_iff_dist_tendsto_zero.mpr
  apply squeeze_zero (fun _ => dist_nonneg)
    (g := fun n => (π.lipschitzConstant : ℝ) * ((T.control : Measure (Torus basis)).real univ * ε n))
  · intro n
    simpa only [Real.dist_eq] using metricOneCurrent_abs_sub_action_le T f (g n) π (ε n) (h n)
  · simpa only [mul_zero] using
      ((hε.const_mul ((T.control : Measure (Torus basis)).real univ)).const_mul (π.lipschitzConstant : ℝ))

/-- The action of a metric one-current on the torus is determined by its
action on pairs of smooth periodic scalar tests. -/
theorem metricOneCurrent_action_eq_of_smooth_torus_tests
    (T S : MetricOneCurrent (Torus basis))
    (h : ∀ f π : LipschitzTest (Torus basis),
      ContDiff ℝ ∞ (fun p : Plane => f (p : Torus basis)) →
      ContDiff ℝ ∞ (fun p : Plane => π (p : Torus basis)) →
      T.action f π = S.action f π) :
    T.action = S.action := by
  have hSmooth (f : LipschitzTest (Torus basis))
      (hf : ContDiff ℝ ∞ (fun p : Plane => f (p : Torus basis))) (π : LipschitzTest (Torus basis)) :
      T.action f π = S.action f π := by
    obtain ⟨g, K, hg, hK, ε, _, hε, hNear⟩ := exists_smoothTorusLipschitzTest_approximation π
    have hPoint (q : Torus basis) : Tendsto (fun n => g n q) atTop (𝓝 (π q)) :=
      tendsto_iff_dist_tendsto_zero.mpr (squeeze_zero (fun _ => dist_nonneg) (fun n => hNear n q) hε)
    exact tendsto_nhds_unique (T.coordinate_continuous f g π K hK hPoint)
      ((funext fun n => h f (g n) hf (hg n)) ▸ S.coordinate_continuous f g π K hK hPoint)
  funext f π
  obtain ⟨g, _, hg, _, ε, _, hε, hNear⟩ := exists_smoothTorusLipschitzTest_approximation f
  exact tendsto_nhds_unique (metricOneCurrent_tendsto_action_of_uniform_coefficient T f π g ε hε hNear)
    ((funext fun n => hSmooth (g n) (hg n) π) ▸
      metricOneCurrent_tendsto_action_of_uniform_coefficient S f π g ε hε hNear)

end MinMax.FlatTorus
