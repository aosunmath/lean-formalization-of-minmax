import MinMax.FlatTorus.PlanarMirrorCutoff
import Mathlib.Analysis.Calculus.ContDiff.Polynomial
import Mathlib.Topology.ContinuousMap.Weierstrass
import Mathlib.Analysis.Calculus.Deriv.Slope

/-!
# Boundary flux carried by a continuous planar graph

For a density taking values in `[0, 1]`, a test concentrated in a thin
vertical strip around a graph has at most one unit of directional boundary
flux per base point. Smooth center functions suffice to approximate a
continuous graph because the estimates use only the vertical derivative.
-/

namespace MinMax.FlatTorus

open Filter Function MeasureTheory Set Topology

private theorem continuous_transitionDeriv : Continuous (deriv Real.smoothTransition) :=
  (Real.smoothTransition.contDiff (n := 1)).continuous_deriv le_rfl

private theorem integral_transitionDeriv : (∫ t, deriv Real.smoothTransition t) = 1 := by
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (fun _ h => smoothTransition_deriv_eq_zero_of_outside h),
    integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one]
  rw [intervalIntegral.integral_deriv_eq_sub (fun t _ =>
    (Real.smoothTransition.contDiff (n := 1)).differentiable one_ne_zero t)
    (continuous_transitionDeriv.intervalIntegrable 0 1)]
  simp

private noncomputable def stripCutoff (t : ℝ) : ℝ :=
  Real.smoothTransition (t + 2) - Real.smoothTransition (t - 1)

private theorem contDiff_stripCutoff : ContDiff ℝ 1 stripCutoff := by
  unfold stripCutoff
  fun_prop

private theorem stripCutoff_mem_Icc (t : ℝ) : stripCutoff t ∈ Icc (0 : ℝ) 1 := by
  exact ⟨sub_nonneg.mpr (Real.smoothTransition.monotone (by linarith)),
    sub_le_iff_le_add.mpr ((Real.smoothTransition.le_one _).trans (le_add_of_nonneg_right
      (Real.smoothTransition.nonneg _)))⟩

private theorem stripCutoff_one {t : ℝ} (h : |t| ≤ 1) : stripCutoff t = 1 := by
  obtain ⟨hl, hu⟩ := abs_le.mp h
  rw [stripCutoff, Real.smoothTransition.one_of_one_le (by linarith),
    Real.smoothTransition.zero_of_nonpos (by linarith), sub_zero]

private theorem stripCutoff_zero {t : ℝ} (h : 2 ≤ |t|) : stripCutoff t = 0 := by
  rcases le_or_gt 0 t with ht | ht
  · rw [abs_of_nonneg ht] at h
    rw [stripCutoff, Real.smoothTransition.one_of_one_le (by linarith),
      Real.smoothTransition.one_of_one_le (by linarith), sub_self]
  · rw [abs_of_neg ht] at h
    rw [stripCutoff, Real.smoothTransition.zero_of_nonpos (by linarith),
      Real.smoothTransition.zero_of_nonpos (by linarith), sub_self]

private noncomputable def transitionKernel (r c t : ℝ) : ℝ :=
  r * deriv Real.smoothTransition (r * (t - c))

private theorem transitionKernel_nonneg (r c : ℝ) (hr : 0 < r) (t : ℝ) :
    0 ≤ transitionKernel r c t :=
  mul_nonneg hr.le (Real.smoothTransition.monotone.deriv_nonneg)

private theorem integrable_transitionKernel (r c : ℝ) (hr : 0 < r) :
    Integrable (transitionKernel r c) volume := by
  have hCont : Continuous (transitionKernel r c) :=
    continuous_const.mul (continuous_transitionDeriv.comp (continuous_const.mul (continuous_id.sub continuous_const)))
  refine hCont.integrable_of_hasCompactSupport
    (HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (α := ℝ) (a := c) (b := c + r⁻¹)) ?_)
  intro t ht
  have h : r * (t - c) ∈ Icc (0 : ℝ) 1 := by
    by_contra hf
    exact ht (by rw [transitionKernel, smoothTransition_deriv_eq_zero_of_outside hf, mul_zero])
  refine ⟨by linarith [nonneg_of_mul_nonneg_right h.1 hr], ?_⟩
  have he : t - c ≤ r⁻¹ := by
    apply (mul_le_mul_iff_right₀ hr).mp
    rw [mul_inv_cancel₀ hr.ne']
    exact h.2
  linarith

private theorem integral_transitionKernel (r c : ℝ) (hr : 0 < r) :
    (∫ t, transitionKernel r c t) = 1 := by
  unfold transitionKernel
  rw [integral_const_mul, integral_sub_right_eq_self (f := fun t => deriv Real.smoothTransition (r * t)),
    Measure.integral_comp_mul_left, integral_transitionDeriv, smul_eq_mul, abs_of_pos (inv_pos.mpr hr),
    mul_one, mul_inv_cancel₀ hr.ne']

private theorem hasDerivAt_stripCutoff_comp (r c t : ℝ) :
    HasDerivAt (fun y => stripCutoff (r * (y - c)))
      (transitionKernel r (c - 2 / r) t - transitionKernel r (c + 1 / r) t) t := by
  by_cases hr : r = 0
  · simp only [hr, zero_mul, transitionKernel, sub_self]
    exact hasDerivAt_const _ _
  have harg : HasDerivAt (fun y : ℝ => r * (y - c)) r t := by
    simpa only [mul_one, id_eq] using ((hasDerivAt_id t).sub_const c).const_mul r
  have h₁ := (Real.smoothTransition.contDiff (n := 1)).differentiable one_ne_zero (r * (t - c) + 2)
  have h₂ := (Real.smoothTransition.contDiff (n := 1)).differentiable one_ne_zero (r * (t - c) - 1)
  have hd₁ := h₁.hasDerivAt.comp t (harg.add_const 2)
  have hd₂ := h₂.hasDerivAt.comp t (harg.sub_const 1)
  have he₁ : r * (t - (c - 2 / r)) = r * (t - c) + 2 := by field_simp; ring
  have he₂ : r * (t - (c + 1 / r)) = r * (t - c) - 1 := by field_simp; ring
  have hK (a : ℝ) : transitionKernel r a t = deriv Real.smoothTransition (r * (t - a)) * r :=
    mul_comm _ _
  have hD := hd₁.sub hd₂
  change HasDerivAt (fun y => stripCutoff (r * (y - c))) _ t at hD
  simpa only [hK, he₁, he₂] using hD

private theorem abs_integral_mul_transitionKernel_sub_le_one (u : ℝ → ℝ) (hu : Measurable u)
    (hLo : ∀ t, 0 ≤ u t) (hHi : ∀ t, u t ≤ 1) (r c₁ c₂ : ℝ) (hr : 0 < r) :
    |∫ t, u t * (transitionKernel r c₁ t - transitionKernel r c₂ t)| ≤ 1 := by
  have hI (c : ℝ) : Integrable (fun t => u t * transitionKernel r c t) volume := by
    have h := (integrable_transitionKernel r c hr).mul_bdd hu.aestronglyMeasurable
      (Eventually.of_forall fun t => by rw [Real.norm_of_nonneg (hLo t)]; exact hHi t)
    simpa only [mul_comm] using h
  have hBound (c : ℝ) : (∫ t, u t * transitionKernel r c t) ∈ Icc (0 : ℝ) 1 := by
    refine ⟨integral_nonneg fun t => mul_nonneg (hLo t) (transitionKernel_nonneg r c hr t), ?_⟩
    rw [← integral_transitionKernel r c hr]
    exact integral_mono (hI c) (integrable_transitionKernel r c hr) fun t =>
      mul_le_of_le_one_left (transitionKernel_nonneg r c hr t) (hHi t)
  simp_rw [mul_sub]
  rw [integral_sub (hI c₁) (hI c₂), abs_le]
  exact ⟨by linarith [(hBound c₁).1, (hBound c₂).2], by linarith [(hBound c₁).2, (hBound c₂).1]⟩

set_option maxHeartbeats 1250000 in
private theorem graphStrip_test
    (u : ℝ × ℝ → ℝ) (hu : Measurable u) (hLo : ∀ p, 0 ≤ u p) (hHi : ∀ p, u p ≤ 1)
    (a g : ℝ → ℝ) (ha : ContDiff ℝ 1 a) (haC : HasCompactSupport a) (ha₀ : ∀ x, 0 ≤ a x)
    (hg : ContDiff ℝ 1 g) (r : ℝ) (hr : 0 < r) :
    let ψ (p : ℝ × ℝ) := a p.1 * stripCutoff (r * (p.2 - g p.1))
    ContDiff ℝ 1 ψ ∧ HasCompactSupport ψ ∧
      |∫ p, u p * fderiv ℝ ψ p (0, 1)| ≤ ∫ x, a x := by
  let ψ (p : ℝ × ℝ) := a p.1 * stripCutoff (r * (p.2 - g p.1))
  change ContDiff ℝ 1 ψ ∧ HasCompactSupport ψ ∧ _
  have hψ : ContDiff ℝ 1 ψ := by
    exact (ha.comp contDiff_fst).mul (contDiff_stripCutoff.comp
      ((contDiff_const (c := r)).mul (contDiff_snd.sub (hg.comp contDiff_fst))))
  have hψC : HasCompactSupport ψ := by
    let K := tsupport a
    have hK : IsCompact K := haC
    obtain ⟨M, hM⟩ := (hK.image (continuous_abs.comp hg.continuous)).bddAbove
    apply HasCompactSupport.of_support_subset_isCompact
      (hK.prod (isCompact_closedBall (0 : ℝ) (2 / r + M)))
    intro p hp
    have hBase : p.1 ∈ K := subset_tsupport a (by
      intro h
      exact hp (by simp [ψ, h]))
    have hClose : |p.2 - g p.1| ≤ 2 / r := by
      by_contra! h
      have h₂ : 2 ≤ |r * (p.2 - g p.1)| := by
        rw [abs_mul, abs_of_pos hr]
        have he := (div_lt_iff₀ hr).mp h
        linarith
      exact hp (by simp [ψ, stripCutoff_zero h₂])
    have hCenter : |g p.1| ≤ M := hM (mem_image_of_mem _ hBase)
    refine ⟨hBase, Metric.mem_closedBall.mpr ?_⟩
    rw [Real.dist_eq, sub_zero]
    refine (le_of_eq (congrArg abs (show p.2 = p.2 - g p.1 + g p.1 by ring))).trans ?_
    exact (abs_add_le _ _).trans (add_le_add hClose hCenter)
  refine ⟨hψ, hψC, ?_⟩
  let D (p : ℝ × ℝ) := u p * fderiv ℝ ψ p (0, 1)
  have hI : Integrable D ((volume : Measure ℝ).prod volume) := by
    have hD : Continuous (fun p : ℝ × ℝ => fderiv ℝ ψ p (0, 1)) :=
      (hψ.continuous_fderiv one_ne_zero).clm_apply continuous_const
    have hDi : Integrable (fun p : ℝ × ℝ => fderiv ℝ ψ p (0, 1))
        ((volume : Measure ℝ).prod volume) :=
      hD.integrable_of_hasCompactSupport (hψC.fderiv_apply (𝕜 := ℝ) (0, 1))
    simpa only [D, mul_comm] using hDi.mul_bdd hu.aestronglyMeasurable
      (Eventually.of_forall fun p => by rw [Real.norm_of_nonneg (hLo p)]; exact hHi p)
  change |∫ p, D p ∂((volume : Measure ℝ).prod volume)| ≤ _
  rw [integral_prod D hI]
  refine abs_integral_le_integral_abs.trans
    (integral_mono hI.integral_prod_left.abs (ha.continuous.integrable_of_hasCompactSupport haC) ?_)
  intro x
  have hDerivative (y : ℝ) : fderiv ℝ ψ (x, y) (0, 1) =
      a x * (transitionKernel r (g x - 2 / r) y - transitionKernel r (g x + 1 / r) y) := by
    have hLine : HasDerivAt (fun t : ℝ => (x, t)) (0, 1) y := (hasDerivAt_const y x).prodMk (hasDerivAt_id y)
    have h₁ := ((hψ.differentiable one_ne_zero (x, y)).hasFDerivAt.comp_hasDerivAt y hLine).deriv
    have h₂ := ((hasDerivAt_stripCutoff_comp r (g x) y).const_mul (a x)).deriv
    exact h₁.symm.trans h₂
  simp only [D, hDerivative, show ∀ y : ℝ, u (x, y) * (a x *
      (transitionKernel r (g x - 2 / r) y - transitionKernel r (g x + 1 / r) y)) =
      a x * (u (x, y) * (transitionKernel r (g x - 2 / r) y - transitionKernel r (g x + 1 / r) y))
    from fun y => by ring, integral_const_mul, abs_mul, abs_of_nonneg (ha₀ x)]
  exact mul_le_of_le_one_right (ha₀ x) (abs_integral_mul_transitionKernel_sub_le_one
    (fun y => u (x, y)) (hu.comp (measurable_const.prodMk measurable_id))
    (fun y => hLo (x, y)) (fun y => hHi (x, y)) r _ _ hr)

set_option maxHeartbeats 1500000 in
/-- A directional boundary of a density between zero and one carries at most
one unit of vertical flux per unit horizontal length on a continuous graph. -/
theorem abs_integral_continuousGraph_weight_le_of_verticalBoundary
    (u : ℝ × ℝ → ℝ) (hu : Measurable u) (hLo : ∀ p, 0 ≤ u p) (hHi : ∀ p, u p ≤ 1)
    (D : SignedMeasure (ℝ × ℝ))
    (hD : ∀ ψ : ℝ × ℝ → ℝ, ContDiff ℝ 1 ψ → HasCompactSupport ψ →
      (∫ᵛ p, ψ p ∂<•D) = ∫ p, u p * fderiv ℝ ψ p (0, 1))
    (g : ℝ → ℝ) (hg : Continuous g)
    (a : ℝ → ℝ) (ha : ContDiff ℝ 1 a) (haC : HasCompactSupport a) (ha₀ : ∀ x, 0 ≤ a x) :
    |∫ᵛ p, {p : ℝ × ℝ | p.2 = g p.1}.indicator (fun p => a p.1) p ∂<•D| ≤ ∫ x, a x := by
  obtain ⟨R, hR⟩ := haC.isBounded.subset_closedBall (0 : ℝ)
  have hSupport : tsupport a ⊆ Icc (-R) R := by
    intro x hx
    have he := Metric.mem_closedBall.mp (hR hx)
    rw [Real.dist_eq, sub_zero] at he
    exact abs_le.mp he
  let r (n : ℕ) : ℝ := (n : ℝ) + 1
  have hr (n : ℕ) : 0 < r n := by dsimp only [r]; positivity
  have hApprox (n : ℕ) := exists_polynomial_near_of_continuousOn (-R) R g hg.continuousOn
    (1 / r n) (one_div_pos.mpr (hr n))
  choose P hP using hApprox
  let ψ (n : ℕ) (p : ℝ × ℝ) := a p.1 * stripCutoff (r n * (p.2 - (P n).eval p.1))
  have hTest (n : ℕ) := graphStrip_test u hu hLo hHi a (P n).eval ha haC ha₀
    (by simpa only [Polynomial.coe_aeval_eq_eval] using
      (P n).contDiff_aeval (𝕜 := ℝ) (n := 1)) (r n) (hr n)
  have hBound (n : ℕ) : |∫ᵛ p, ψ n p ∂<•D| ≤ ∫ x, a x := by
    rw [hD (ψ n) (hTest n).1 (hTest n).2.1]
    exact (hTest n).2.2
  obtain ⟨M, hM⟩ := haC.exists_bound_of_continuous ha.continuous
  let A := {p : ℝ × ℝ | p.2 = g p.1}
  have hLim : Tendsto (fun n => ∫ᵛ p, ψ n p ∂<•D) atTop
      (𝓝 (∫ᵛ p, A.indicator (fun p => a p.1) p ∂<•D)) := by
    apply VectorMeasure.tendsto_integral_of_dominated_convergence (fun _ => M)
    · exact fun n => (hTest n).1.continuous.aestronglyMeasurable
    · rw [← D.totalVariation_eq_variation]
      exact integrable_const _
    · intro n
      filter_upwards with p
      change ‖a p.1 * stripCutoff (r n * (p.2 - (P n).eval p.1))‖ ≤ M
      rw [norm_mul, Real.norm_of_nonneg (stripCutoff_mem_Icc _).1]
      exact (mul_le_of_le_one_right (norm_nonneg _) (stripCutoff_mem_Icc _).2).trans (hM _)
    · filter_upwards with p
      by_cases hp : p.1 ∈ support a
      · have hpK := hSupport (subset_tsupport a hp)
        by_cases hEq : p.2 = g p.1
        · rw [indicator_of_mem (show p ∈ A from hEq)]
          apply tendsto_const_nhds.congr
          intro n
          have hClose : |r n * (p.2 - (P n).eval p.1)| ≤ 1 := by
            rw [abs_mul, abs_of_pos (hr n), hEq, abs_sub_comm]
            simpa only [mul_comm (r n)] using ((lt_div_iff₀ (hr n)).mp (hP n p.1 hpK)).le
          simp [ψ, stripCutoff_one hClose]
        · rw [indicator_of_notMem (show p ∉ A from hEq)]
          apply tendsto_const_nhds.congr'
          have hDist : 0 < |p.2 - g p.1| := abs_pos.mpr (sub_ne_zero.mpr hEq)
          have hRt : Tendsto r atTop atTop := tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
          filter_upwards [hRt.eventually_gt_atTop (3 / |p.2 - g p.1|)] with n hn
          have hDiff : 3 < r n * |p.2 - g p.1| := by
            simpa only [mul_comm (r n)] using (div_lt_iff₀ hDist).mp hn
          have hApprox : r n * |(P n).eval p.1 - g p.1| < 1 := by
            simpa only [mul_comm (r n)] using (lt_div_iff₀ (hr n)).mp (hP n p.1 hpK)
          have hTriangle : |p.2 - g p.1| ≤ |p.2 - (P n).eval p.1| + |(P n).eval p.1 - g p.1| :=
            abs_sub_le _ _ _
          have hScaled := mul_le_mul_of_nonneg_left hTriangle (hr n).le
          have hFar : 2 ≤ |r n * (p.2 - (P n).eval p.1)| := by
            rw [abs_mul, abs_of_pos (hr n)]
            rw [mul_add] at hScaled
            linarith
          simp [ψ, stripCutoff_zero hFar]
      · have haZero : a p.1 = 0 := not_not.mp hp
        by_cases h : p ∈ A
        · simp [ψ, haZero, indicator_of_mem h]
        · simp [ψ, haZero, indicator_of_notMem h]
  exact le_of_tendsto hLim.abs (Eventually.of_forall hBound)

end MinMax.FlatTorus
