import MinMax.FlatTorus.PlanarPolygonApproximation
import MinMax.FlatTorus.TorusDensityProjection
import MinMax.FlatTorus.TorusLoopCurrent

/-!
# Quantitative flat approximation by dyadic loop polygons

The tail of the dyadic triangle-filling series fills the difference between a
Lipschitz planar path and any of its inscribed dyadic polygons.  Periodizing
that tail gives the corresponding statement for arbitrary torus loops, with
no restriction on winding.
-/

namespace MinMax.FlatTorus

open Filter MeasureTheory Metric Set Topology
open scoped ENNReal Interval NNReal Topology unitInterval

set_option maxHeartbeats 650000 in
/-- The tail beginning at depth `n` of the dyadic triangle-filling series.
For compactly supported tests it fills the difference between the path and
its depth-`n` inscribed polygon. -/
theorem exists_integral_planar_filling_of_path_sub_dyadicPolygon_compactSupport
    {F v : ℝ → Plane} {K : ℝ≥0} (hF : LipschitzWith K F)
    (hv : ∀ᵐ r ∂(volume : Measure ℝ), HasDerivAt F (v r) r)
    (hI : IntervalIntegrable v volume 0 1) (n : ℕ) :
    ∃ U : Lp ℝ 1 (volume : Measure Plane),
      (∀ᵐ x ∂(volume : Measure Plane), ∃ k : ℤ, U x = k) ∧
      ‖U‖ ≤ (K : ℝ)^2 / (4 * (2 : ℝ)^n) ∧
      (∀ᵐ x ∂(volume : Measure Plane), x ∉ closedBall (F 0) K → U x = 0) ∧
      ∀ ω : Plane → Plane →L[ℝ] ℝ, ContDiff ℝ 1 ω → HasCompactSupport ω →
        (∫ x, U x * planarExteriorDerivativeCoefficient ω x) =
          (∫ r in (0 : ℝ)..1, ω (F r) (v r)) - dyadicPolygonEval F n ω := by
  classical
  choose u huInt huMass huSupport huBoundary using exists_dyadic_polygon_filling_increment hF
  let B (m : ℕ) : ℝ := (K : ℝ)^2 / (8 * (2 : ℝ)^n) * (1 / 2 : ℝ)^m
  have hB : HasSum B ((K : ℝ)^2 / (4 * (2 : ℝ)^n)) := by
    have h := (hasSum_geometric_of_lt_one (r := (1 / 2 : ℝ)) (by norm_num) (by norm_num)).mul_left
      ((K : ℝ)^2 / (8 * (2 : ℝ)^n))
    convert h using 1
    norm_num [B]
    ring
  have hBound (m : ℕ) : ‖u (n + m)‖ ≤ B m := by
    convert huMass (n + m) using 1
    simp only [B, pow_add, div_pow, one_pow]
    ring
  have hSum : Summable fun m => ‖u (n + m)‖ :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hBound hB.summable
  have hs : Summable fun m => u (n + m) := Summable.of_norm hSum
  let U := ∑' m, u (n + m)
  have ht : ∑' m, ‖u (n + m)‖ₑ ≠ ∞ := tsum_enorm_ne_top_iff_summable_norm.mpr hSum
  have hPointwise := Lp.hasSum_coeFn_tsum ht
  have hSupport : ∀ᵐ x ∂(volume : Measure Plane), x ∉ closedBall (F 0) K → U x = 0 := by
    filter_upwards [hPointwise, ae_all_iff.mpr fun m => huSupport (n + m)] with x hx hz hOut
    rw [← hx.tsum_eq]
    simp only [fun m => hz m hOut, tsum_zero]
  refine ⟨U, ?_, (norm_tsum_le_tsum_norm hSum).trans ?_, hSupport, ?_⟩
  · filter_upwards [hPointwise, ae_all_iff.mpr fun m => huInt (n + m)] with x hx hz
    choose k hk using hz
    have hmem (M : ℕ) : (∑ m ∈ Finset.range M, u (n + m) x) ∈ range ((↑) : ℤ → ℝ) :=
      ⟨∑ m ∈ Finset.range M, k m, by simp only [hk, Int.cast_sum]⟩
    obtain ⟨j, hj⟩ := Real.isClosed_range_intCast.mem_of_tendsto
      hx.tendsto_sum_nat (Eventually.of_forall hmem)
    exact ⟨j, hj.symm⟩
  · rw [← hB.tsum_eq]
    exact hSum.tsum_le_tsum hBound hB.summable
  · intro ω hω hωs
    let ψ := planarExteriorDerivativeCoefficient ω
    have hc := continuous_planarExteriorDerivativeCoefficient hω
    obtain ⟨C, hC⟩ := (hasCompactSupport_planarExteriorDerivativeCoefficient hωs).exists_bound_of_continuous hc
    let Λ := integralAgainstBoundedTest volume ψ hc.aestronglyMeasurable (Eventually.of_forall hC)
    have hApprox : Tendsto (fun m => dyadicPolygonEval F (n + m) ω - dyadicPolygonEval F n ω)
        atTop (𝓝 (Λ U)) := by
      have h := (hs.hasSum.mapL Λ).tendsto_sum_nat
      have hTel (M : ℕ) : (∑ m ∈ Finset.range M, Λ (u (n + m))) =
          dyadicPolygonEval F (n + M) ω - dyadicPolygonEval F n ω := by
        calc
          _ = ∑ m ∈ Finset.range M,
              (dyadicPolygonEval F (n + m + 1) ω - dyadicPolygonEval F (n + m) ω) :=
            Finset.sum_congr rfl (fun m _ => huBoundary (n + m) ω hω hωs)
          _ = _ := by
            simpa only [Nat.add_assoc, Nat.add_zero] using
              (Finset.sum_range_sub (fun m => dyadicPolygonEval F (n + m) ω) M)
      simpa only [hTel] using h
    have hShift : Tendsto (fun m : ℕ => n + m) atTop atTop := by
      rw [Filter.tendsto_atTop]
      intro b
      exact eventually_atTop.2 ⟨b, fun a ha => ha.trans (Nat.le_add_left a n)⟩
    have hLimit := (tendsto_dyadicPolygonEval hF hv hI hω hωs).comp hShift
    exact tendsto_nhds_unique hApprox (hLimit.sub_const _)

private theorem dyadicPolygonEval_eq_of_eq_on_pathBall {F : ℝ → Plane} {K : ℝ≥0}
    (hF : LipschitzWith K F) {η ω : Plane → Plane →L[ℝ] ℝ}
    (hEq : ∀ p ∈ closedBall (F 0) ((K : ℝ) + 1), η p = ω p) (n : ℕ) :
    dyadicPolygonEval F n η = dyadicPolygonEval F n ω := by
  have hVertex (j : ℕ) (hj : j ≤ 2 ^ n) :
      F ((j : ℝ) / (2 : ℝ)^n) ∈ closedBall (F 0) K := by
    apply mem_closedBall.mpr
    have h := hF.dist_le_mul ((j : ℝ) / (2 : ℝ)^n) 0
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at h
    have hj' : (j : ℝ) / (2 : ℝ)^n ≤ 1 :=
      (div_le_one (by positivity)).mpr (by exact_mod_cast hj)
    exact h.trans ((mul_le_mul_of_nonneg_left hj' K.coe_nonneg).trans_eq (mul_one _))
  change (∑ j ∈ Finset.range (2 ^ n),
      planeSegmentEval (F ((j : ℝ) / (2 : ℝ)^n))
        (F (((j + 1 : ℕ) : ℝ) / (2 : ℝ)^n)) η) =
    ∑ j ∈ Finset.range (2 ^ n),
      planeSegmentEval (F ((j : ℝ) / (2 : ℝ)^n))
        (F (((j + 1 : ℕ) : ℝ) / (2 : ℝ)^n)) ω
  apply Finset.sum_congr rfl
  intro j hj
  have hj' := Finset.mem_range.mp hj
  let a := F ((j : ℝ) / (2 : ℝ)^n)
  let b := F (((j + 1 : ℕ) : ℝ) / (2 : ℝ)^n)
  have ha : a ∈ closedBall (F 0) K := hVertex j hj'.le
  have hb : b ∈ closedBall (F 0) K := hVertex (j + 1) (Nat.succ_le_of_lt hj')
  unfold planeSegmentEval
  apply intervalIntegral.integral_congr
  rw [uIcc_of_le zero_le_one]
  intro r hr
  have hMem : a + r • (b - a) ∈ closedBall (F 0) K := by
    have he : a + r • (b - a) = (1 - r) • a + r • b := by
      rw [smul_sub, sub_smul, one_smul]
      abel
    rw [he]
    exact convex_closedBall (F 0) K ha hb (sub_nonneg.mpr hr.2) hr.1 (sub_add_cancel _ _)
  change η (a + r • (b - a)) (b - a) = ω (a + r • (b - a)) (b - a)
  rw [hEq _ (closedBall_subset_closedBall (by linarith) hMem)]

private theorem boundary_eq_of_ae_supported_in_pathBall_dyadic {F v : ℝ → Plane}
    {K : ℝ≥0} {U : Lp ℝ 1 (volume : Measure Plane)}
    (hU : ∀ᵐ x ∂(volume : Measure Plane), x ∉ closedBall (F 0) K → U x = 0)
    (hF : LipschitzWith K F)
    (hbd : ∀ ω : Plane → Plane →L[ℝ] ℝ, ContDiff ℝ 1 ω → HasCompactSupport ω →
      (∫ x, U x * planarExteriorDerivativeCoefficient ω x) =
        (∫ r in (0 : ℝ)..1, ω (F r) (v r)) - dyadicPolygonEval F n ω)
    (ω : Plane → Plane →L[ℝ] ℝ) (hω : ContDiff ℝ 1 ω) :
    (∫ x, U x * planarExteriorDerivativeCoefficient ω x) =
      (∫ r in (0 : ℝ)..1, ω (F r) (v r)) - dyadicPolygonEval F n ω := by
  have hInner : closedBall (F 0) ((K : ℝ) + 1) ⊆ ball (F 0) ((K : ℝ) + 2) := fun _ hx =>
    mem_ball.mpr ((mem_closedBall.mp hx).trans_lt (by linarith))
  obtain ⟨ρ, hρ, _, hρsupp, hρone⟩ :=
    exists_contDiff_support_eq_eq_one_iff (n := 1) isOpen_ball isClosed_closedBall hInner
  have hρs : HasCompactSupport ρ :=
    HasCompactSupport.of_support_subset_isCompact
      (isCompact_closedBall (F 0) ((K : ℝ) + 2)) (by
        rw [hρsupp]
        exact ball_subset_closedBall)
  let η (p : Plane) := ρ p • ω p
  have hη : ContDiff ℝ 1 η := hρ.smul hω
  have hηs : HasCompactSupport η := hρs.smul_right
  have hVal (p : Plane) (hp : p ∈ closedBall (F 0) ((K : ℝ) + 1)) : η p = ω p := by
    simp only [η, (hρone p).mp hp, one_smul]
  have hDeriv (p : Plane) (hp : p ∈ closedBall (F 0) K) : fderiv ℝ η p = fderiv ℝ ω p := by
    have hb : p ∈ ball (F 0) ((K : ℝ) + 1) :=
      mem_ball.mpr ((mem_closedBall.mp hp).trans_lt (by linarith))
    have he : η =ᶠ[𝓝 p] ω := by
      filter_upwards [isOpen_ball.mem_nhds hb] with q hq
      exact hVal q (ball_subset_closedBall hq)
    exact he.fderiv_eq
  have hArea : (∫ x, U x * planarExteriorDerivativeCoefficient η x) =
      ∫ x, U x * planarExteriorDerivativeCoefficient ω x := by
    apply integral_congr_ae
    filter_upwards [hU] with p hp
    by_cases hb : p ∈ closedBall (F 0) K
    · simp only [planarExteriorDerivativeCoefficient, hDeriv p hb]
    · simp only [hp hb, zero_mul]
  have hPath (r : ℝ) (hr : r ∈ Icc (0 : ℝ) 1) : F r ∈ closedBall (F 0) K := by
    have h := hF.dist_le_mul r 0
    rw [Real.dist_eq, sub_zero, abs_of_nonneg hr.1] at h
    exact mem_closedBall.mpr
      (h.trans ((mul_le_mul_of_nonneg_left hr.2 K.coe_nonneg).trans_eq (mul_one _)))
  have hLine : (∫ r in (0 : ℝ)..1, η (F r) (v r)) =
      ∫ r in (0 : ℝ)..1, ω (F r) (v r) := by
    apply intervalIntegral.integral_congr
    rw [uIcc_of_le zero_le_one]
    intro r hr
    exact congrArg (fun A : Plane →L[ℝ] ℝ => A (v r))
      (hVal _ (closedBall_subset_closedBall (by linarith) (hPath r hr)))
  have hPolygon : dyadicPolygonEval F n η = dyadicPolygonEval F n ω :=
    dyadicPolygonEval_eq_of_eq_on_pathBall hF hVal n
  rw [← hArea, ← hLine, ← hPolygon]
  exact hbd η hη hηs

set_option maxHeartbeats 650000 in
/-- The path minus its depth-`n` dyadic polygon is the boundary of an
integer density whose mass is at most `K² / (4 * 2^n)`. -/
theorem exists_integral_planar_filling_of_path_sub_dyadicPolygon
    {F v : ℝ → Plane} {K : ℝ≥0} (hF : LipschitzWith K F)
    (hv : ∀ᵐ r ∂(volume : Measure ℝ), HasDerivAt F (v r) r)
    (hI : IntervalIntegrable v volume 0 1) (n : ℕ) :
    ∃ U : Lp ℝ 1 (volume : Measure Plane),
      (∀ᵐ x ∂(volume : Measure Plane), ∃ k : ℤ, U x = k) ∧
      ‖U‖ ≤ (K : ℝ)^2 / (4 * (2 : ℝ)^n) ∧
      (∀ᵐ x ∂(volume : Measure Plane), x ∉ closedBall (F 0) K → U x = 0) ∧
      ∀ ω : Plane → Plane →L[ℝ] ℝ, ContDiff ℝ 1 ω →
        (∫ x, U x * planarExteriorDerivativeCoefficient ω x) =
          (∫ r in (0 : ℝ)..1, ω (F r) (v r)) - dyadicPolygonEval F n ω := by
  obtain ⟨U, hInt, hMass, hSupport, hBoundary⟩ :=
    exists_integral_planar_filling_of_path_sub_dyadicPolygon_compactSupport hF hv hI n
  exact ⟨U, hInt, hMass, hSupport, fun ω hω =>
    boundary_eq_of_ae_supported_in_pathBall_dyadic hSupport hF hBoundary ω hω⟩

variable {basis : LatticeBasis}

/-- Evaluation of the projected dyadic polygon of the lift of a based torus
loop.  The lifted polygon uses the same endpoints as the lifted path, so it
retains the loop's lattice winding. -/
noncomputable def torusDyadicPolygonEval (x : Plane)
    (γ : Path (x : Torus basis) (x : Torus basis)) (n : ℕ)
    (ω : ContinuousOneForm basis) : ℝ :=
  dyadicPolygonEval (pathExtension (liftTorusLoop basis x γ)) n
    (fun p : Plane => ω (p : Torus basis))

/-- The lifted dyadic polygon and the loop have the same endpoint displacement,
namely the lattice winding of the loop. -/
theorem liftTorusLoop_endpoint_eq_add_winding (x : Plane)
    (γ : Path (x : Torus basis) (x : Torus basis)) :
    liftTorusLoop basis x γ 1 = x + (torusLoopWinding basis x γ : Plane) := by
  change liftTorusLoop basis x γ 1 = x + (liftTorusLoop basis x γ 1 - x)
  abel

/-- The inscribed lifted polygon has total segment length at most the
length of the original torus loop. -/
theorem sum_edist_dyadic_lift_vertices_le_torusLoop_length (x : Plane)
    (γ : Path (x : Torus basis) (x : Torus basis)) (n : ℕ) :
    let F := pathExtension (liftTorusLoop basis x γ)
    (∑ j ∈ Finset.range (2 ^ n), edist (F ((j : ℝ) / (2 : ℝ) ^ n))
      (F (((j + 1 : ℕ) : ℝ) / (2 : ℝ) ^ n))) ≤ eVariationOn γ univ := by
  let F := liftTorusLoop basis x γ
  let u (j : ℕ) : I := projIcc 0 1 zero_le_one ((j : ℝ) / (2 : ℝ) ^ n)
  have hu : Monotone u := by
    intro i j hij
    apply monotone_projIcc
    exact div_le_div_of_nonneg_right (Nat.cast_le.mpr hij) (by positivity)
  rw [← eVariationOn_liftTorusLoop basis x γ]
  change (∑ j ∈ Finset.range (2 ^ n), edist (F (u j)) (F (u (j + 1)))) ≤ eVariationOn F univ
  calc
    _ = ∑ j ∈ Finset.range (2 ^ n), edist (F (u (j + 1))) (F (u j)) :=
      Finset.sum_congr rfl (fun _ _ => edist_comm _ _)
    _ ≤ _ := eVariationOn.sum_le (n := 2 ^ n) (f := F) (u := u) hu (fun _ => mem_univ _)

set_option maxHeartbeats 650000 in
/-- Periodizing the planar dyadic tail fills the difference between an
arbitrary Lipschitz torus loop and its projected dyadic polygon.  No
zero-winding hypothesis is required. -/
theorem exists_integral_torus_filling_of_loop_sub_dyadicPolygon (x : Plane)
    (γ : Path (x : Torus basis) (x : Torus basis)) {K : ℝ≥0}
    (hγ : LipschitzWith K γ) (n : ℕ) :
    ∃ U : Lp ℝ 1 (latticeArea basis),
      (∀ᵐ q ∂latticeArea basis, ∃ k : ℤ, U q = k) ∧
      ‖U‖ ≤ (K : ℝ)^2 / (4 * (2 : ℝ)^n) ∧
      ∀ ω : ContinuousOneForm basis,
        ContDiff ℝ 1 (fun p : Plane => ω (p : Torus basis)) →
        (∫ q, U q * exteriorDerivativeCoefficient ω q ∂latticeArea basis) =
          (∫ t in Ioc (0 : ℝ) 1,
            ω (γ.extend t) (planePathVelocity (liftTorusLoop basis x γ) t)) -
            torusDyadicPolygonEval x γ n ω := by
  let F := liftTorusLoop basis x γ
  have hF : LipschitzWith K F := lipschitzWith_liftTorusLoop basis x γ hγ
  have hExt : LipschitzWith K (pathExtension F) := lipschitzWith_pathExtension hF
  have hI : IntervalIntegrable (planePathVelocity F) volume 0 1 :=
    ⟨integrable_planePathVelocity hF, by simp⟩
  obtain ⟨u, hu, hm, _, hbd⟩ := exists_integral_planar_filling_of_path_sub_dyadicPolygon
    hExt (ae_hasDerivAt_planePathVelocity hF) hI n
  refine ⟨projectPlanarDensityL1 basis u, ae_projectPlanarDensityL1_integer basis u hu,
    (norm_projectPlanarDensityL1_le basis u).trans hm, ?_⟩
  intro ω hω
  let ω₀ (p : Plane) := ω (p : Torus basis)
  let ψ : C(Torus basis, ℝ) := ⟨exteriorDerivativeCoefficient ω,
    LatticePolygon.continuous_exteriorDerivativeCoefficient ω hω⟩
  have hD (p : Plane) : ψ (p : Torus basis) = planarExteriorDerivativeCoefficient ω₀ p := by
    simp only [ψ, ContinuousMap.coe_mk, exteriorDerivativeCoefficient, testDerivative_coe,
      planarExteriorDerivativeCoefficient, ω₀]
  have hproj (t : ℝ) : (pathExtension F t : Torus basis) = γ.extend t :=
    congrFun (liftTorusLoop_lifts basis x γ) (projIcc 0 1 zero_le_one t)
  change (∫ q, projectPlanarDensityL1 basis u q * ψ q ∂latticeArea basis) = _
  rw [integral_projectPlanarDensityL1_mul basis u ψ]
  simp_rw [hD]
  rw [hbd ω₀ hω, intervalIntegral.integral_of_le zero_le_one]
  congr 1
  exact integral_congr_ae (Eventually.of_forall fun t =>
    congrArg (fun q : Torus basis => ω q (planePathVelocity F t)) (hproj t))

end MinMax.FlatTorus
