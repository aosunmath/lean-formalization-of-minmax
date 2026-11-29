import MinMax.FlatTorus.PlanarTriangleFilling
import MinMax.VolumeSpectrum.LipschitzArcLength
import Mathlib.MeasureTheory.Function.LpSpace.InfiniteSum

/-!
# Dyadic polygonal approximations in the plane

Inserting a midpoint in each interval adds a sum of oriented triangle
fillings. The Lipschitz bound makes the areas of these corrections
summable.
-/

namespace MinMax.FlatTorus

open Filter MeasureTheory Metric Set
open scoped ENNReal Interval NNReal Topology

private noncomputable def dyadicVertex (F : ℝ → Plane) (n j : ℕ) : Plane :=
  F ((j : ℝ) / (2 : ℝ) ^ n)

/-- The one-form evaluation along the polygon inscribed at dyadic parameters. -/
noncomputable def dyadicPolygonEval (F : ℝ → Plane) (n : ℕ) (ω : Plane → Plane →L[ℝ] ℝ) : ℝ :=
  ∑ j ∈ Finset.range (2 ^ n), planeSegmentEval (dyadicVertex F n j) (dyadicVertex F n (j + 1)) ω

private theorem dyadicVertex_even (F : ℝ → Plane) (n j : ℕ) :
    dyadicVertex F (n + 1) (2 * j) = dyadicVertex F n j := by
  unfold dyadicVertex
  congr 1
  push_cast
  rw [pow_succ]
  ring

private theorem norm_dyadicVertex_sub_le {F : ℝ → Plane} {K : ℝ≥0} (hF : LipschitzWith K F)
    (n j : ℕ) : ‖dyadicVertex F n (j + 1) - dyadicVertex F n j‖ ≤ (K : ℝ) / (2 : ℝ) ^ n := by
  have h := hF.dist_le_mul (((j + 1 : ℕ) : ℝ) / (2 : ℝ) ^ n) ((j : ℝ) / (2 : ℝ) ^ n)
  rw [dist_eq_norm, Real.dist_eq] at h
  have he : (((j + 1 : ℕ) : ℝ) / (2 : ℝ) ^ n - (j : ℝ) / (2 : ℝ) ^ n) = 1 / (2 : ℝ) ^ n := by
    rw [← sub_div]
    push_cast
    ring
  rw [he, abs_of_nonneg (by positivity), mul_one_div] at h
  exact h

private theorem dyadicVertex_mem_closedBall {F : ℝ → Plane} {K : ℝ≥0} (hF : LipschitzWith K F)
    {n j : ℕ} (hj : j ≤ 2 ^ n) : dyadicVertex F n j ∈ closedBall (F 0) K := by
  apply mem_closedBall.mpr
  have h := hF.dist_le_mul ((j : ℝ) / (2 : ℝ) ^ n) 0
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at h
  have hj' : (j : ℝ) / (2 : ℝ) ^ n ≤ 1 := (div_le_one (by positivity)).mpr (by exact_mod_cast hj)
  exact h.trans ((mul_le_mul_of_nonneg_left hj' K.coe_nonneg).trans_eq (mul_one _))

private theorem sum_range_pairs {A : Type*} [AddCommMonoid A] (f : ℕ → A) (n : ℕ) :
    ∑ j ∈ Finset.range (2 * n), f j = ∑ j ∈ Finset.range n, (f (2 * j) + f (2 * j + 1)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [show 2 * (n + 1) = (2 * n + 1) + 1 by omega, Finset.sum_range_succ, Finset.sum_range_succ, ih,
      Finset.sum_range_succ, add_assoc]

set_option maxHeartbeats 650000 in
/-- The difference of consecutive inscribed polygons is the boundary of
an integer density with mass bounded by `K² / (8 * 2^n)`. -/
theorem exists_dyadic_polygon_filling_increment {F : ℝ → Plane} {K : ℝ≥0}
    (hF : LipschitzWith K F) (n : ℕ) :
    ∃ u : Lp ℝ 1 (volume : Measure Plane), (∀ᵐ x ∂(volume : Measure Plane), ∃ k : ℤ, u x = k) ∧
      ‖u‖ ≤ (K : ℝ)^2 / (8 * (2 : ℝ)^n) ∧
      (∀ᵐ x ∂(volume : Measure Plane), x ∉ closedBall (F 0) K → u x = 0) ∧
      ∀ ω : Plane → Plane →L[ℝ] ℝ, ContDiff ℝ 1 ω → HasCompactSupport ω →
        (∫ x, u x * planarExteriorDerivativeCoefficient ω x) = dyadicPolygonEval F (n + 1) ω - dyadicPolygonEval F n ω := by
  classical
  let a (j : ℕ) := dyadicVertex F (n + 1) (2 * j)
  let b (j : ℕ) := dyadicVertex F (n + 1) (2 * j + 1)
  let c (j : ℕ) := dyadicVertex F (n + 1) (2 * j + 2)
  choose φ hφ hφi hφs hφz hmass hsupport hbd using fun j : ℕ =>
    exists_supported_integral_planar_triangle_filling (a j) (b j - a j) (c j - b j)
  let T (x : Plane) := ∑ j ∈ Finset.range (2 ^ n), φ j x
  have hTi : Integrable T volume := integrable_finsetSum _ (fun j _ => hφi j)
  let u := (memLp_one_iff_integrable.mpr hTi).toLp T
  have hTu : (⇑u : Plane → ℝ) =ᵐ[(volume : Measure Plane)] T := MemLp.coeFn_toLp _
  have hb (j : ℕ) : a j + (b j - a j) = b j := by abel
  have hc' (j : ℕ) : b j + (c j - b j) = c j := by abel
  refine ⟨u, ?_, ?_, ?_, ?_⟩
  · filter_upwards [hTu] with x hx
    choose z hz using fun j => hφz j x
    exact ⟨∑ j ∈ Finset.range (2 ^ n), z j, by simp only [hx, T, hz, Int.cast_sum]⟩
  · have hi (j : ℕ) : (∫ x, ‖φ j x‖) ≤ ((K : ℝ) / (2 : ℝ) ^ (n + 1)) ^ 2 / 2 := by
      rw [hmass, pow_two]
      apply div_le_div_of_nonneg_right _ (by norm_num)
      refine (abs_parallelogramDet_le _ _).trans ?_
      exact mul_le_mul (norm_dyadicVertex_sub_le hF (n + 1) (2 * j))
        (norm_dyadicVertex_sub_le hF (n + 1) (2 * j + 1)) (norm_nonneg _) (by positivity)
    rw [L1.norm_eq_integral_norm]
    calc
      (∫ x, ‖u x‖) = ∫ x, ‖T x‖ := integral_congr_ae (hTu.mono fun _ hx => congrArg norm hx)
      _ ≤ ∫ x, ∑ j ∈ Finset.range (2 ^ n), ‖φ j x‖ :=
        integral_mono hTi.norm (integrable_finsetSum _ (fun j _ => (hφi j).norm)) (fun x => norm_sum_le _ _)
      _ ≤ ∑ _j ∈ Finset.range (2 ^ n), ((K : ℝ) / (2 : ℝ) ^ (n + 1)) ^ 2 / 2 := by
        rw [integral_finsetSum _ (fun j _ => (hφi j).norm)]
        exact Finset.sum_le_sum fun j _ => hi j
      _ = _ := by
        simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat, pow_succ]
        field_simp
        ring
  · filter_upwards [hTu] with x hx hxout
    rw [hx]
    apply Finset.sum_eq_zero
    intro j hj
    have hj' := Finset.mem_range.mp hj
    have hjA : 2 * j ≤ 2 ^ (n + 1) := by rw [pow_succ]; omega
    have hjB : 2 * j + 1 ≤ 2 ^ (n + 1) := by rw [pow_succ]; omega
    have hjC : 2 * j + 2 ≤ 2 ^ (n + 1) := by rw [pow_succ]; omega
    have hA : a j ∈ closedBall (F 0) K := dyadicVertex_mem_closedBall hF hjA
    have hB : b j ∈ closedBall (F 0) K := dyadicVertex_mem_closedBall hF hjB
    have hC : c j ∈ closedBall (F 0) K := dyadicVertex_mem_closedBall hF hjC
    have hs : Function.support (φ j) ⊆ closedBall (F 0) K := by
      apply hsupport j (convex_closedBall _ _) hA
      · rwa [hb]
      · rwa [hb, hc']
    exact Function.notMem_support.mp (fun h => hxout (hs h))
  · intro ω hω hωs
    let ψ := planarExteriorDerivativeCoefficient ω
    have hc := continuous_planarExteriorDerivativeCoefficient hω
    obtain ⟨C, hC⟩ := (hasCompactSupport_planarExteriorDerivativeCoefficient hωs).exists_bound_of_continuous hc
    have hi (j : ℕ) : Integrable (fun x => φ j x * ψ x) volume :=
      (hφi j).mul_bdd hc.aestronglyMeasurable (Eventually.of_forall hC)
    have hEdge (j : ℕ) : (∫ x, φ j x * ψ x) =
        planeSegmentEval (a j) (b j) ω + planeSegmentEval (b j) (c j) ω - planeSegmentEval (a j) (c j) ω := by
      simpa only [hb, hc'] using hbd j ω hω
    have ha (j : ℕ) : a j = dyadicVertex F n j := dyadicVertex_even F n j
    have hd (j : ℕ) : c j = dyadicVertex F n (j + 1) := by
      change dyadicVertex F (n + 1) (2 * j + 2) = _
      rw [show 2 * j + 2 = 2 * (j + 1) by omega, dyadicVertex_even]
    have hT : (∫ x, u x * ψ x) = ∫ x, T x * ψ x := integral_congr_ae
      (hTu.mono fun x hx => congrArg (fun y => y * ψ x) hx)
    change (∫ x, u x * ψ x) = _
    rw [hT]
    simp_rw [T, Finset.sum_mul, integral_finsetSum _ (fun j _ => hi j), hEdge, Finset.sum_sub_distrib]
    have hFine : (∑ j ∈ Finset.range (2 ^ n),
        (planeSegmentEval (a j) (b j) ω + planeSegmentEval (b j) (c j) ω)) = dyadicPolygonEval F (n + 1) ω := by
      unfold dyadicPolygonEval
      rw [pow_succ, Nat.mul_comm (2 ^ n) 2, sum_range_pairs]
    rw [hFine]
    simp only [ha, hd, dyadicPolygonEval]

/-- A bounded continuous one-form pairs integrably with an integrable path velocity. -/
theorem intervalIntegrable_form_velocity {F v : ℝ → Plane}
    {ω : Plane → Plane →L[ℝ] ℝ} {s t M : ℝ} (hF : Continuous F) (hω : Continuous ω)
    (hM : ∀ x, ‖ω x‖ ≤ M) (hv : IntervalIntegrable v volume s t) :
    IntervalIntegrable (fun r => ω (F r) (v r)) volume s t := by
  have hint {μ : Measure ℝ} (hvμ : Integrable v μ) : Integrable (fun r => ω (F r) (v r)) μ := by
    apply (hvμ.norm.const_mul M).mono'
    · exact (continuous_fst.clm_apply continuous_snd).comp_aestronglyMeasurable
        ((hω.comp hF).aestronglyMeasurable.prodMk hvμ.aestronglyMeasurable)
    · filter_upwards with r
      exact ((ω (F r)).le_opNorm (v r)).trans (mul_le_mul_of_nonneg_right (hM _) (norm_nonneg _))
  exact ⟨hint hv.1, hint hv.2⟩

/-- Replacing a Lipschitz one-form along a path by its value at the first
endpoint has error quadratic in the interval length. -/
theorem norm_form_velocity_sub_endpoint_le {F v : ℝ → Plane} {K L : ℝ≥0}
    {ω : Plane → Plane →L[ℝ] ℝ} {s t M : ℝ} (hst : s ≤ t) (hF : LipschitzWith K F)
    (hω : LipschitzWith L ω) (hM : ∀ x, ‖ω x‖ ≤ M)
    (hv : ∀ᵐ r ∂(volume : Measure ℝ), HasDerivAt F (v r) r)
    (hI : IntervalIntegrable v volume s t) :
    ‖(∫ r in s..t, ω (F r) (v r)) - ω (F s) (F t - F s)‖ ≤
      (L : ℝ) * (K : ℝ)^2 * (t - s)^2 := by
  have h₁ := intervalIntegrable_form_velocity hF.continuous hω.continuous hM hI
  have h₂ : IntervalIntegrable (fun r => ω (F s) (v r)) volume s t :=
    ⟨(ω (F s)).integrable_comp hI.1, (ω (F s)).integrable_comp hI.2⟩
  rw [← integral_velocity_eq_endpoint_sub hF hv hI, ← (ω (F s)).intervalIntegral_comp_comm hI,
    ← intervalIntegral.integral_sub h₁ h₂]
  have hbound : ∀ᵐ r ∂(volume : Measure ℝ), r ∈ Ι s t →
      ‖ω (F r) (v r) - ω (F s) (v r)‖ ≤ (L : ℝ) * (K : ℝ) * (t - s) * K := by
    filter_upwards [hv] with r hr hrst
    rw [uIoc_of_le hst] at hrst
    have hSpeed : ‖v r‖ ≤ (K : ℝ) := hr.deriv ▸ norm_deriv_le_of_lipschitz hF
    have hOsc : ‖ω (F r) - ω (F s)‖ ≤ (L : ℝ) * (K : ℝ) * (t - s) := by
      calc
        _ ≤ (L : ℝ) * dist (F r) (F s) := by
          simpa only [dist_eq_norm] using hω.dist_le_mul (F r) (F s)
        _ ≤ (L : ℝ) * ((K : ℝ) * dist r s) := mul_le_mul_of_nonneg_left (hF.dist_le_mul r s) L.coe_nonneg
        _ ≤ _ := by
          rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hrst.1.le), ← mul_assoc]
          exact mul_le_mul_of_nonneg_left (sub_le_sub_right hrst.2 s) (by positivity)
    change ‖(ω (F r) - ω (F s)) (v r)‖ ≤ _
    exact ((ω (F r) - ω (F s)).le_opNorm _).trans
      (mul_le_mul hOsc hSpeed (norm_nonneg _) (by positivity))
  have h := intervalIntegral.norm_integral_le_of_norm_le_const_ae hbound
  rw [abs_of_nonneg (sub_nonneg.mpr hst)] at h
  convert h using 1
  ring

private theorem norm_segment_eval_sub_endpoint_le {a b : Plane} {L : ℝ≥0}
    {ω : Plane → Plane →L[ℝ] ℝ} {M : ℝ} (hω : LipschitzWith L ω) (hM : ∀ x, ‖ω x‖ ≤ M) :
    ‖planeSegmentEval a b ω - ω a (b - a)‖ ≤ (L : ℝ) * ‖b - a‖ ^ 2 := by
  let v := b - a
  let F (r : ℝ) := a + r • v
  have hF : LipschitzWith ‖v‖₊ F := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    rw [dist_eq_norm, Real.dist_eq]
    change ‖(a + x • v) - (a + y • v)‖ ≤ ‖v‖ * |x - y|
    rw [add_sub_add_left_eq_sub, ← sub_smul, norm_smul, Real.norm_eq_abs, mul_comm]
  have hv (r : ℝ) : HasDerivAt F v r := by
    simpa only [id_eq, one_smul] using ((hasDerivAt_id r).smul_const v).const_add a
  have h := norm_form_velocity_sub_endpoint_le zero_le_one hF hω hM (Eventually.of_forall hv)
    (intervalIntegrable_const (c := v))
  have h0 : F 0 = a := by simp [F]
  have h1 : F 1 = b := by simp [F, v]
  simpa only [planeSegmentEval, h0, h1, sub_zero, one_pow, mul_one, coe_nnnorm, F, v] using h

set_option maxHeartbeats 650000 in
/-- The dyadic polygon integral approximates the path integral uniformly
under common Lipschitz bounds for the path and the form. -/
theorem norm_dyadicPolygonEval_sub_integral_le {F v : ℝ → Plane} {K L : ℝ≥0}
    (hF : LipschitzWith K F) (hv : ∀ᵐ r ∂(volume : Measure ℝ), HasDerivAt F (v r) r)
    (hI : IntervalIntegrable v volume 0 1) {ω : Plane → Plane →L[ℝ] ℝ} {M : ℝ}
    (hω : LipschitzWith L ω) (hM : ∀ x, ‖ω x‖ ≤ M) (n : ℕ) :
    ‖dyadicPolygonEval F n ω - ∫ r in (0 : ℝ)..1, ω (F r) (v r)‖ ≤
      2 * (L : ℝ) * (K : ℝ)^2 / (2 : ℝ)^n := by
  let q (j : ℕ) : ℝ := (j : ℝ) / (2 : ℝ)^n
  let N : ℕ := 2 ^ n
  have hq : Monotone q := fun i j hij =>
    div_le_div_of_nonneg_right (Nat.cast_le.mpr hij) (by positivity)
  have h0 : q 0 = 0 := by simp [q]
  have hN : q N = 1 := by simp [q, N]
  have hSub (j : ℕ) (hj : j < N) : IntervalIntegrable v volume (q j) (q (j + 1)) := by
    apply hI.mono_set
    rw [uIcc_of_le (hq (Nat.le_succ j)), uIcc_of_le zero_le_one, ← h0, ← hN]
    exact Icc_subset_Icc (hq (Nat.zero_le _)) (hq (Nat.succ_le_of_lt hj))
  have hstep (j : ℕ) : q (j + 1) - q j = 1 / (2 : ℝ)^n := by
    dsimp [q]
    rw [← sub_div]
    push_cast
    ring
  let E (j : ℕ) : ℝ := ∫ r in (q j)..(q (j + 1)), ω (F r) (v r)
  have hSum : (∫ r in (0 : ℝ)..1, ω (F r) (v r)) = ∑ j ∈ Finset.range N, E j := by
    change _ = ∑ j ∈ Finset.range N, ∫ r in (q j)..(q (j + 1)), ω (F r) (v r)
    rw [intervalIntegral.sum_integral_adjacent_intervals (fun j hj =>
      intervalIntegrable_form_velocity hF.continuous hω.continuous hM (hSub j hj)), h0, hN]
  have hlocal (j : ℕ) (hj : j ∈ Finset.range N) :
      ‖planeSegmentEval (F (q j)) (F (q (j + 1))) ω - E j‖ ≤
        2 * (L : ℝ) * (K : ℝ)^2 * (1 / (2 : ℝ)^n)^2 := by
    let u := F (q (j + 1)) - F (q j)
    let p := ω (F (q j)) u
    have hA := norm_segment_eval_sub_endpoint_le (a := F (q j)) (b := F (q (j + 1))) hω hM
    have hB := norm_form_velocity_sub_endpoint_le (hq (Nat.le_succ j)) hF hω hM hv (hSub j (Finset.mem_range.mp hj))
    have hu : ‖u‖ ≤ (K : ℝ) / (2 : ℝ)^n := norm_dyadicVertex_sub_le hF n j
    have hAu : (L : ℝ) * ‖u‖^2 ≤ (L : ℝ) * ((K : ℝ) / (2 : ℝ)^n)^2 := by gcongr
    rw [hstep j] at hB
    calc
      _ = ‖(planeSegmentEval (F (q j)) (F (q (j + 1))) ω - p) - (E j - p)‖ := by
        congr 1
        abel
      _ ≤ ‖planeSegmentEval (F (q j)) (F (q (j + 1))) ω - p‖ + ‖E j - p‖ := norm_sub_le _ _
      _ ≤ (L : ℝ) * ((K : ℝ) / (2 : ℝ)^n)^2 + (L : ℝ) * (K : ℝ)^2 * (1 / (2 : ℝ)^n)^2 :=
        add_le_add (hA.trans hAu) hB
      _ = _ := by ring
  rw [hSum, dyadicPolygonEval, ← Finset.sum_sub_distrib]
  calc
    _ ≤ ∑ j ∈ Finset.range N, ‖planeSegmentEval (F (q j)) (F (q (j + 1))) ω - E j‖ := norm_sum_le _ _
    _ ≤ ∑ _j ∈ Finset.range N, 2 * (L : ℝ) * (K : ℝ)^2 * (1 / (2 : ℝ)^n)^2 := Finset.sum_le_sum hlocal
    _ = _ := by
      simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, N, Nat.cast_pow, Nat.cast_ofNat]
      field_simp

set_option maxHeartbeats 650000 in
/-- Integrals over the dyadic polygons converge to integration of the
one-form against the path's almost-everywhere velocity. -/
theorem tendsto_dyadicPolygonEval {F v : ℝ → Plane} {K : ℝ≥0}
    (hF : LipschitzWith K F) (hv : ∀ᵐ r ∂(volume : Measure ℝ), HasDerivAt F (v r) r)
    (hI : IntervalIntegrable v volume 0 1) {ω : Plane → Plane →L[ℝ] ℝ}
    (hω : ContDiff ℝ 1 ω) (hωs : HasCompactSupport ω) :
    Tendsto (fun n => dyadicPolygonEval F n ω) atTop (𝓝 (∫ r in (0 : ℝ)..1, ω (F r) (v r))) := by
  obtain ⟨M, hM⟩ := hωs.exists_bound_of_continuous hω.continuous
  obtain ⟨L, hLip⟩ := ContDiff.lipschitzWith_of_hasCompactSupport hωs hω one_ne_zero
  let C : ℝ := 2 * (L : ℝ) * (K : ℝ)^2
  have hp : Tendsto (fun n : ℕ => (1 / 2 : ℝ)^n) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  have hm : Tendsto (fun n : ℕ => C / (2 : ℝ)^n) atTop (𝓝 0) := by
    simpa only [mul_zero, div_pow, one_pow, mul_one_div] using hp.const_mul C
  let A : ℝ := ∫ r in (0 : ℝ)..1, ω (F r) (v r)
  have ht : Tendsto (fun n => dyadicPolygonEval F n ω - A) atTop (𝓝 0) :=
    squeeze_zero_norm (norm_dyadicPolygonEval_sub_integral_le hF hv hI hLip hM) hm
  have hAdd : Tendsto (fun n => (dyadicPolygonEval F n ω - A) + A) atTop (𝓝 (0 + A)) :=
    ht.add tendsto_const_nhds
  simpa only [sub_add_cancel, zero_add] using hAdd

private theorem boundary_eq_of_ae_supported_in_closedBall {F v : ℝ → Plane}
    {U : Lp ℝ 1 (volume : Measure Plane)} {x₀ : Plane} {R : ℝ}
    (hU : ∀ᵐ x ∂(volume : Measure Plane), x ∉ closedBall x₀ R → U x = 0)
    (hF : ∀ r ∈ Icc (0 : ℝ) 1, F r ∈ closedBall x₀ R)
    (hbd : ∀ ω : Plane → Plane →L[ℝ] ℝ, ContDiff ℝ 1 ω → HasCompactSupport ω →
      (∫ x, U x * planarExteriorDerivativeCoefficient ω x) =
        (∫ r in (0 : ℝ)..1, ω (F r) (v r)) - planeSegmentEval (F 0) (F 1) ω)
    (ω : Plane → Plane →L[ℝ] ℝ) (hω : ContDiff ℝ 1 ω) :
    (∫ x, U x * planarExteriorDerivativeCoefficient ω x) =
      (∫ r in (0 : ℝ)..1, ω (F r) (v r)) - planeSegmentEval (F 0) (F 1) ω := by
  have hInner : closedBall x₀ (R + 1) ⊆ ball x₀ (R + 2) := fun _ hx =>
    mem_ball.mpr ((mem_closedBall.mp hx).trans_lt (by linarith))
  obtain ⟨ρ, hρ, _, hρsupp, hρone⟩ :=
    exists_contDiff_support_eq_eq_one_iff (n := 1) isOpen_ball isClosed_closedBall hInner
  have hρs : HasCompactSupport ρ :=
    HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall x₀ (R + 2)) (by
      rw [hρsupp]
      exact ball_subset_closedBall)
  let η (x : Plane) := ρ x • ω x
  have hη : ContDiff ℝ 1 η := hρ.smul hω
  have hηs : HasCompactSupport η := hρs.smul_right
  have hVal (x : Plane) (hx : x ∈ closedBall x₀ (R + 1)) : η x = ω x := by
    simp only [η, (hρone x).mp hx, one_smul]
  have hDeriv (x : Plane) (hx : x ∈ closedBall x₀ R) : fderiv ℝ η x = fderiv ℝ ω x := by
    have hb : x ∈ ball x₀ (R + 1) := mem_ball.mpr ((mem_closedBall.mp hx).trans_lt (by linarith))
    have he : η =ᶠ[𝓝 x] ω := by
      filter_upwards [isOpen_ball.mem_nhds hb] with y hy
      exact hVal y (ball_subset_closedBall hy)
    exact he.fderiv_eq
  have hArea : (∫ x, U x * planarExteriorDerivativeCoefficient η x) =
      ∫ x, U x * planarExteriorDerivativeCoefficient ω x := by
    apply integral_congr_ae
    filter_upwards [hU] with x hx
    by_cases hb : x ∈ closedBall x₀ R
    · simp only [planarExteriorDerivativeCoefficient, hDeriv x hb]
    · simp only [hx hb, zero_mul]
  have hLine : (∫ r in (0 : ℝ)..1, η (F r) (v r)) = ∫ r in (0 : ℝ)..1, ω (F r) (v r) := by
    apply intervalIntegral.integral_congr
    rw [uIcc_of_le zero_le_one]
    intro r hr
    exact congrArg (fun A : Plane →L[ℝ] ℝ => A (v r))
      (hVal _ (closedBall_subset_closedBall (by linarith) (hF r hr)))
  have hSeg : planeSegmentEval (F 0) (F 1) η = planeSegmentEval (F 0) (F 1) ω := by
    apply intervalIntegral.integral_congr
    rw [uIcc_of_le zero_le_one]
    intro r hr
    have hMem : F 0 + r • (F 1 - F 0) ∈ closedBall x₀ R := by
      have hEq : F 0 + r • (F 1 - F 0) = (1 - r) • F 0 + r • F 1 := by
        rw [smul_sub, sub_smul, one_smul]
        abel
      rw [hEq]
      exact convex_closedBall x₀ R (hF 0 ⟨le_rfl, zero_le_one⟩) (hF 1 ⟨zero_le_one, le_rfl⟩)
        (sub_nonneg.mpr hr.2) hr.1 (sub_add_cancel _ _)
    exact congrArg (fun A : Plane →L[ℝ] ℝ => A (F 1 - F 0))
      (hVal _ (closedBall_subset_closedBall (by linarith) hMem))
  rw [← hArea, ← hLine, ← hSeg]
  exact hbd η hη hηs

set_option maxHeartbeats 650000 in
/-- A Lipschitz plane path and its endpoint chord bound an integrable
integer density, with a mass bound quadratic in the Lipschitz constant. -/
theorem exists_integral_planar_filling_of_path_sub_chord {F v : ℝ → Plane} {K : ℝ≥0}
    (hF : LipschitzWith K F)
    (hv : ∀ᵐ r ∂(volume : Measure ℝ), HasDerivAt F (v r) r)
    (hI : IntervalIntegrable v volume 0 1) :
    ∃ U : Lp ℝ 1 (volume : Measure Plane), (∀ᵐ x ∂(volume : Measure Plane), ∃ k : ℤ, U x = k) ∧
      ‖U‖ ≤ (K : ℝ)^2 / 4 ∧
      (∀ᵐ x ∂(volume : Measure Plane), x ∉ closedBall (F 0) K → U x = 0) ∧
      ∀ ω : Plane → Plane →L[ℝ] ℝ, ContDiff ℝ 1 ω →
        (∫ x, U x * planarExteriorDerivativeCoefficient ω x) =
          (∫ r in (0 : ℝ)..1, ω (F r) (v r)) - planeSegmentEval (F 0) (F 1) ω := by
  classical
  choose u huInt huMass huSupport huBoundary using exists_dyadic_polygon_filling_increment hF
  let B (n : ℕ) : ℝ := (K : ℝ)^2 / 8 * (1 / 2 : ℝ)^n
  have hB : HasSum B ((K : ℝ)^2 / 4) := by
    have h := (hasSum_geometric_of_lt_one (r := (1 / 2 : ℝ)) (by norm_num) (by norm_num)).mul_left
      ((K : ℝ)^2 / 8)
    convert h using 1
    norm_num
    ring
  have hBound (n : ℕ) : ‖u n‖ ≤ B n := by
    convert huMass n using 1
    simp only [B, div_pow, one_pow]
    ring
  have hSum : Summable fun n => ‖u n‖ := Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hBound hB.summable
  have hs := Summable.of_norm hSum
  let U := ∑' n, u n
  have ht : ∑' n, ‖u n‖ₑ ≠ ∞ := tsum_enorm_ne_top_iff_summable_norm.mpr hSum
  have hPointwise := Lp.hasSum_coeFn_tsum ht
  have hSupport : ∀ᵐ x ∂(volume : Measure Plane), x ∉ closedBall (F 0) K → U x = 0 := by
    filter_upwards [hPointwise, ae_all_iff.mpr huSupport] with x hx hz hOut
    rw [← hx.tsum_eq]
    simp only [fun n => hz n hOut, tsum_zero]
  refine ⟨U, ?_, (norm_tsum_le_tsum_norm hSum).trans ?_, hSupport, ?_⟩
  · filter_upwards [hPointwise, ae_all_iff.mpr huInt] with x hx hz
    choose k hk using hz
    have hmem (m : ℕ) : (∑ n ∈ Finset.range m, u n x) ∈ range ((↑) : ℤ → ℝ) :=
      ⟨∑ n ∈ Finset.range m, k n, by simp only [hk, Int.cast_sum]⟩
    obtain ⟨j, hj⟩ := Real.isClosed_range_intCast.mem_of_tendsto hx.tendsto_sum_nat (Eventually.of_forall hmem)
    exact ⟨j, hj.symm⟩
  · rw [← hB.tsum_eq]
    exact hSum.tsum_le_tsum hBound hB.summable
  · have hball (r : ℝ) (hr : r ∈ Icc (0 : ℝ) 1) : F r ∈ closedBall (F 0) K := by
      have h := hF.dist_le_mul r 0
      rw [Real.dist_eq, sub_zero, abs_of_nonneg hr.1] at h
      exact mem_closedBall.mpr (h.trans ((mul_le_mul_of_nonneg_left hr.2 K.coe_nonneg).trans_eq (mul_one _)))
    apply boundary_eq_of_ae_supported_in_closedBall (v := v) hSupport hball
    intro ω hω hωs
    let ψ := planarExteriorDerivativeCoefficient ω
    have hc := continuous_planarExteriorDerivativeCoefficient hω
    obtain ⟨C, hC⟩ := (hasCompactSupport_planarExteriorDerivativeCoefficient hωs).exists_bound_of_continuous hc
    let Λ := integralAgainstBoundedTest volume ψ hc.aestronglyMeasurable (Eventually.of_forall hC)
    have hBase : dyadicPolygonEval F 0 ω = planeSegmentEval (F 0) (F 1) ω := by
      simp [dyadicPolygonEval, dyadicVertex]
    have hApprox : Tendsto (fun n => dyadicPolygonEval F n ω - planeSegmentEval (F 0) (F 1) ω)
        atTop (𝓝 (Λ U)) := by
      have h := (hs.hasSum.mapL Λ).tendsto_sum_nat
      have hTel (m : ℕ) : (∑ n ∈ Finset.range m, Λ (u n)) =
          dyadicPolygonEval F m ω - planeSegmentEval (F 0) (F 1) ω := by
        calc
          _ = ∑ n ∈ Finset.range m, (dyadicPolygonEval F (n + 1) ω - dyadicPolygonEval F n ω) :=
            Finset.sum_congr rfl (fun n _ => huBoundary n ω hω hωs)
          _ = _ := by rw [Finset.sum_range_sub (fun n => dyadicPolygonEval F n ω), hBase]
      simpa only [hTel] using h
    exact tendsto_nhds_unique hApprox ((tendsto_dyadicPolygonEval hF hv hI hω hωs).sub_const _)

/-- Every closed Lipschitz plane path has an integrable integer density
whose distributional boundary is the oriented path. The mass bound uses
the Lipschitz constant on the unit parameter interval. -/
theorem exists_integral_planar_filling_of_closed_lipschitz {F v : ℝ → Plane} {K : ℝ≥0}
    (hF : LipschitzWith K F) (hclosed : F 0 = F 1)
    (hv : ∀ᵐ r ∂(volume : Measure ℝ), HasDerivAt F (v r) r)
    (hI : IntervalIntegrable v volume 0 1) :
    ∃ U : Lp ℝ 1 (volume : Measure Plane), (∀ᵐ x ∂(volume : Measure Plane), ∃ k : ℤ, U x = k) ∧
      ‖U‖ ≤ (K : ℝ)^2 / 4 ∧
      (∀ᵐ x ∂(volume : Measure Plane), x ∉ closedBall (F 0) K → U x = 0) ∧
      ∀ ω : Plane → Plane →L[ℝ] ℝ, ContDiff ℝ 1 ω →
        (∫ x, U x * planarExteriorDerivativeCoefficient ω x) = ∫ r in (0 : ℝ)..1, ω (F r) (v r) := by
  obtain ⟨U, hInt, hMass, hSupport, hBd⟩ := exists_integral_planar_filling_of_path_sub_chord hF hv hI
  exact ⟨U, hInt, hMass, hSupport, fun ω hω => by
    simpa only [hclosed, planeSegmentEval_self, sub_zero] using hBd ω hω⟩

end MinMax.FlatTorus
