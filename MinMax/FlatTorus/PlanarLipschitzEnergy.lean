import MinMax.FlatTorus.PlanarFourierSweep
import MinMax.VolumeSpectrum.LipschitzArcLength

/-!
# The sharp energy estimate for planar Lipschitz loops

Approximating the mean-zero velocity in the unit interval gives Fourier
loops with bounded energy. The integral of the velocity error controls
both the uniform path error and the error in evaluating smooth forms.
-/

namespace MinMax.FlatTorus

open Filter MeasureTheory Metric Real Set
open scoped ENNReal Interval NNReal

private theorem norm_fourierCurve_sub_lipschitz_le {f v : ℝ → Plane} {K : ℝ≥0}
    (hf : LipschitzWith K f) (hv : ∀ᵐ t ∂(volume : Measure ℝ), HasDerivAt f (v t) t)
    (hvi : IntervalIntegrable v volume 0 1) {s : Finset ℤ} {a : ℤ → ℂ}
    (hstart : unitFourierCurve s a 0 = f 0) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    ‖unitFourierCurve s a t - f t‖ ≤ ∫ r in (0 : ℝ)..1, ‖unitFourierVelocity s a r - v r‖ := by
  have hw : Continuous (unitFourierVelocity s a) := continuous_unitFourierVelocity s a
  have hvi' := hvi.mono_set (by
    rw [uIcc_of_le ht.1, uIcc_of_le (zero_le_one : (0 : ℝ) ≤ 1)]
    exact Icc_subset_Icc_right ht.2)
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun r _ => hasDerivAt_unitFourierCurve s a r) (hw.intervalIntegrable 0 t)
  calc
    _ = ‖∫ r in (0 : ℝ)..t, unitFourierVelocity s a r - v r‖ := by
      rw [intervalIntegral.integral_sub (hw.intervalIntegrable _ _) hvi', hFTC,
        integral_velocity_eq_endpoint_sub hf hv hvi', hstart, sub_sub_sub_cancel_right]
    _ ≤ ∫ r in (0 : ℝ)..t, ‖unitFourierVelocity s a r - v r‖ :=
      intervalIntegral.norm_integral_le_integral_norm ht.1
    _ ≤ _ := intervalIntegral.integral_mono_interval le_rfl ht.1 ht.2
      (Eventually.of_forall fun _ => norm_nonneg _) (((hw.intervalIntegrable 0 1).sub hvi).norm)

private theorem integrable_form_along_curve {f v : ℝ → Plane}
    {ω : Plane → Plane →L[ℝ] ℝ} {M : ℝ}
    (hf : Continuous f) (hω : Continuous ω)
    (hMv : ∀ t ∈ Icc (0 : ℝ) 1, ‖ω (f t)‖ ≤ M)
    (hv : IntervalIntegrable v volume 0 1) :
    IntervalIntegrable (fun r => ω (f r) (v r)) volume 0 1 := by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one]
  apply (hv.1.norm.const_mul M).mono'
  · exact (continuous_fst.clm_apply continuous_snd).comp_aestronglyMeasurable
      ((hω.comp hf).aestronglyMeasurable.prodMk hv.1.aestronglyMeasurable)
  · filter_upwards [ae_restrict_mem (measurableSet_Ioc : MeasurableSet (Ioc (0 : ℝ) 1))] with r hr
    exact ((ω (f r)).le_opNorm (v r)).trans
      (mul_le_mul_of_nonneg_right (hMv r (Ioc_subset_Icc_self hr)) (norm_nonneg _))

private theorem abs_curve_eval_sub_le {f g v w : ℝ → Plane} {S : Set Plane}
    {ω : Plane → Plane →L[ℝ] ℝ} {M ε : ℝ} {C : ℝ≥0}
    (hf : Continuous f) (hg : Continuous g) (hω : Continuous ω)
    (hv : IntervalIntegrable v volume 0 1) (hw : IntervalIntegrable w volume 0 1)
    (hfS : MapsTo f (Icc (0 : ℝ) 1) S) (hgS : MapsTo g (Icc (0 : ℝ) 1) S)
    (hM : ∀ x ∈ S, ‖ω x‖ ≤ M) (hC : LipschitzOnWith C ω S)
    (herr : ∀ t ∈ Icc (0 : ℝ) 1, ‖g t - f t‖ ≤ ε) :
    |(∫ t in (0 : ℝ)..1, ω (f t) (v t)) - ∫ t in (0 : ℝ)..1, ω (g t) (w t)| ≤
      (C : ℝ) * ε * (∫ t in (0 : ℝ)..1, ‖v t‖) + M * (∫ t in (0 : ℝ)..1, ‖w t - v t‖) := by
  have hfint := integrable_form_along_curve hf hω (fun _ ht => hM _ (hfS ht)) hv
  have hgint := integrable_form_along_curve hg hω (fun _ ht => hM _ (hgS ht)) hw
  rw [← intervalIntegral.integral_sub hfint hgint, ← Real.norm_eq_abs]
  calc
    _ ≤ ∫ t in (0 : ℝ)..1, ‖ω (f t) (v t) - ω (g t) (w t)‖ :=
      intervalIntegral.norm_integral_le_integral_norm zero_le_one
    _ ≤ ∫ t in (0 : ℝ)..1, (C : ℝ) * ε * ‖v t‖ + M * ‖w t - v t‖ := by
      apply intervalIntegral.integral_mono_on zero_le_one (hfint.sub hgint).norm
        ((hv.norm.const_mul _).add ((hw.sub hv).norm.const_mul _))
      intro t ht
      have hω' : ‖ω (f t) - ω (g t)‖ ≤ (C : ℝ) * ε := by
        calc
          _ ≤ (C : ℝ) * ‖f t - g t‖ := by
            simpa only [dist_eq_norm] using hC.dist_le_mul (f t) (hfS ht) (g t) (hgS ht)
          _ ≤ _ := mul_le_mul_of_nonneg_left (by rw [norm_sub_rev]; exact herr t ht) C.coe_nonneg
      have hsplit : ω (f t) (v t) - ω (g t) (w t) =
          (ω (f t) - ω (g t)) (v t) - ω (g t) (w t - v t) := by simp only [sub_apply, map_sub]; ring
      rw [hsplit]
      exact (norm_sub_le _ _).trans (add_le_add
        (((ω (f t) - ω (g t)).le_opNorm (v t)).trans (mul_le_mul_of_nonneg_right hω' (norm_nonneg _)))
        (((ω (g t)).le_opNorm (w t - v t)).trans (mul_le_mul_of_nonneg_right (hM _ (hgS ht)) (norm_nonneg _))))
    _ = _ := by
      rw [intervalIntegral.integral_add (hv.norm.const_mul _) ((hw.sub hv).norm.const_mul _),
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]

set_option maxHeartbeats 650000 in
/-- A closed Lipschitz planar path satisfies the sharp bound on its
line integral against a smooth one-form with bounded curl. -/
theorem abs_lipschitzLoop_eval_le_energy {f v : ℝ → Plane} {K : ℝ≥0}
    (hf : LipschitzWith K f) (hclosed : f 1 = f 0)
    (hvd : ∀ᵐ t ∂(volume : Measure ℝ), HasDerivAt f (v t) t)
    (hv : MemLp v 2 ((volume : Measure ℝ).restrict (Ioc 0 1)))
    {ω : Plane → Plane →L[ℝ] ℝ} (hω : ContDiff ℝ 1 ω) {A : ℝ}
    (hA : ∀ x, |planarExteriorDerivativeCoefficient ω x| ≤ A) :
    |∫ t in (0 : ℝ)..1, ω (f t) (v t)| ≤ A / (4 * π) * ∫ t in (0 : ℝ)..1, ‖v t‖ ^ 2 := by
  have hvI : IntervalIntegrable v volume 0 1 := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one]
    exact hv.integrable (by norm_num)
  have hmean : (∫ t in (0 : ℝ)..1, v t) = 0 := by
    rw [integral_velocity_eq_endpoint_sub hf hvd hvI, hclosed, sub_self]
  let S := closedBall (f 0) ((K : ℝ) + 1)
  have hS : IsCompact S := isCompact_closedBall _ _
  have hfDist (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : dist (f t) (f 0) ≤ K := by
    have ht' : dist t 0 ≤ 1 := by rw [Real.dist_eq, sub_zero, abs_of_nonneg ht.1]; exact ht.2
    exact (hf.dist_le_mul t 0).trans (by simpa only [mul_one] using mul_le_mul_of_nonneg_left ht' K.coe_nonneg)
  have hfS : MapsTo f (Icc (0 : ℝ) 1) S := fun t ht => mem_closedBall.mpr ((hfDist t ht).trans (by linarith))
  obtain ⟨M, hM⟩ := hS.exists_bound_of_continuousOn hω.continuous.continuousOn
  obtain ⟨C, hC⟩ := hω.contDiffOn.exists_lipschitzOnWith one_ne_zero (convex_closedBall _ _) hS
  have hM₀ : 0 ≤ M := (norm_nonneg _).trans (hM _ (hfS (left_mem_Icc.mpr zero_le_one)))
  let L := (C : ℝ) * (∫ t in (0 : ℝ)..1, ‖v t‖) + M
  have hL : 0 ≤ L := add_nonneg (mul_nonneg C.coe_nonneg
    (intervalIntegral.integral_nonneg zero_le_one fun _ _ => norm_nonneg _)) hM₀
  apply le_of_forall_pos_le_add
  intro δ hδ
  let ε := min 1 (δ / (L + 1))
  have hε : 0 < ε := lt_min zero_lt_one (div_pos hδ (by linarith))
  have hε₁ : ε ≤ 1 := min_le_left ..
  have hδε : ε * L ≤ δ := by
    have h := (le_div_iff₀ (by linarith : 0 < L + 1)).mp (min_le_right 1 (δ / (L + 1)))
    nlinarith [hε.le]
  obtain ⟨s, a, hstart, herror, henergy⟩ := exists_unitFourierCurve_approximation hv hmean (f 0) hε
  let g := unitFourierCurve s a
  let w := unitFourierVelocity s a
  have hg : Continuous g := continuous_iff_continuousAt.mpr fun t => (hasDerivAt_unitFourierCurve s a t).continuousAt
  have hw := (continuous_unitFourierVelocity s a).intervalIntegrable (μ := volume) 0 1
  have herr (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : ‖g t - f t‖ ≤ ε :=
    (norm_fourierCurve_sub_lipschitz_le hf hvd hvI hstart ht).trans herror.le
  have hgS : MapsTo g (Icc (0 : ℝ) 1) S := by
    intro t ht
    apply mem_closedBall.mpr
    exact (dist_triangle (g t) (f t) (f 0)).trans (by
      rw [dist_eq_norm (g t) (f t)]
      linarith [herr t ht, hfDist t ht])
  have hEval := abs_curve_eval_sub_le hf.continuous hg hω.continuous hvI hw hfS hgS hM hC herr
  have hE : 0 ≤ A / (4 * π) := div_nonneg ((abs_nonneg _).trans (hA 0)) (by positivity)
  calc
    _ ≤ |∫ t in (0 : ℝ)..1, ω (g t) (w t)| +
        |(∫ t in (0 : ℝ)..1, ω (f t) (v t)) - ∫ t in (0 : ℝ)..1, ω (g t) (w t)| := by
      have h := abs_add_le ((∫ t in (0 : ℝ)..1, ω (f t) (v t)) - ∫ t in (0 : ℝ)..1, ω (g t) (w t))
        (∫ t in (0 : ℝ)..1, ω (g t) (w t))
      rwa [sub_add_cancel, add_comm] at h
    _ ≤ A / (4 * π) * (∫ t in (0 : ℝ)..1, ‖v t‖ ^ 2) +
        ((C : ℝ) * ε * (∫ t in (0 : ℝ)..1, ‖v t‖) + M * ε) :=
      add_le_add ((abs_unitFourierCurve_eval_le_energy s a hω hA).trans (mul_le_mul_of_nonneg_left henergy hE))
        (hEval.trans (add_le_add_right (mul_le_mul_of_nonneg_left herror.le hM₀) _))
    _ ≤ _ := by
      apply add_le_add_right
      calc
        _ = ε * L := by dsimp [L]; ring
        _ ≤ δ := hδε

/-- On the unit interval the loop energy is bounded by the square of its
Lipschitz constant. -/
theorem abs_lipschitzLoop_eval_le_sq_lipschitz {f v : ℝ → Plane} {K : ℝ≥0}
    (hf : LipschitzWith K f) (hclosed : f 1 = f 0)
    (hvd : ∀ᵐ t ∂(volume : Measure ℝ), HasDerivAt f (v t) t)
    (hv : IntervalIntegrable v volume 0 1)
    {ω : Plane → Plane →L[ℝ] ℝ} (hω : ContDiff ℝ 1 ω) {A : ℝ}
    (hA : ∀ x, |planarExteriorDerivativeCoefficient ω x| ≤ A) :
    |∫ t in (0 : ℝ)..1, ω (f t) (v t)| ≤ A / (4 * π) * (K : ℝ)^2 := by
  let μ := (volume : Measure ℝ).restrict (Ioc 0 1)
  have hSpeed : ∀ᵐ t ∂μ, ‖v t‖ ≤ (K : ℝ) := ae_restrict_of_ae (hvd.mono fun _ ht =>
    ht.deriv ▸ norm_deriv_le_of_lipschitz hf)
  have hV : MemLp v 2 μ := (memLp_top_of_bound hv.1.aestronglyMeasurable _ hSpeed).mono_exponent le_top
  apply (abs_lipschitzLoop_eval_le_energy hf hclosed hvd hV hω hA).trans
  apply mul_le_mul_of_nonneg_left _ (div_nonneg ((abs_nonneg _).trans (hA 0)) (by positivity))
  rw [intervalIntegral.integral_of_le zero_le_one]
  calc
    _ ≤ ∫ _ : ℝ, (K : ℝ)^2 ∂μ := by
      apply integral_mono_of_nonneg (Eventually.of_forall fun _ => sq_nonneg _) (integrable_const _)
      exact hSpeed.mono fun _ ht => (sq_le_sq₀ (norm_nonneg _) K.coe_nonneg).2 ht
    _ = _ := by simp [μ, measureReal_def]

end MinMax.FlatTorus
