import MinMax.FlatTorus.FourierCurrent
import MinMax.VolumeSpectrum.IntegralTestDuality
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Geometry.Manifold.PartitionOfUnity
import Mathlib.MeasureTheory.Function.AEEqOfIntegral
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Topology.MetricSpace.Thickening

/-!
# Constancy of planar top-degree densities

If an integrable density on the plane has zero distributional derivative,
pairing it with a compactly supported smooth test is invariant under
translation. Translating the test out to infinity makes this pairing zero.
-/

namespace MinMax.FlatTorus

open Filter MeasureTheory Metric Set Topology

/-- The coefficient of the exterior derivative in the standard plane orientation. -/
noncomputable def planarExteriorDerivativeCoefficient (ω : Plane → Plane →L[ℝ] ℝ) (x : Plane) : ℝ :=
  fderiv ℝ ω x (coordinateVector 0) (coordinateVector 1) -
    fderiv ℝ ω x (coordinateVector 1) (coordinateVector 0)

theorem continuous_planarExteriorDerivativeCoefficient {ω : Plane → Plane →L[ℝ] ℝ}
    (hω : ContDiff ℝ 1 ω) : Continuous (planarExteriorDerivativeCoefficient ω) := by
  have hc (i j : Fin 2) : Continuous (fun x => fderiv ℝ ω x (coordinateVector i) (coordinateVector j)) :=
    ((hω.continuous_fderiv one_ne_zero).clm_apply continuous_const).clm_apply continuous_const
  exact (hc 0 1).sub (hc 1 0)

theorem hasCompactSupport_planarExteriorDerivativeCoefficient {ω : Plane → Plane →L[ℝ] ℝ}
    (hω : HasCompactSupport ω) : HasCompactSupport (planarExteriorDerivativeCoefficient ω) := by
  have hs (i j : Fin 2) : HasCompactSupport (fun x => fderiv ℝ ω x (coordinateVector i) (coordinateVector j)) :=
    (hω.fderiv_apply (𝕜 := ℝ) (coordinateVector i)).comp_left
      (g := fun D : Plane →L[ℝ] ℝ => D (coordinateVector j)) rfl
  exact (hs 0 1).sub (hs 1 0)

/-- Differentiating the integral against a translated compact test gives
the integral against its translated directional derivative. -/
theorem hasDerivAt_integral_mul_translate_plane {μ : Measure Plane} {u : Plane → ℝ}
    (hu : Integrable u μ) (ψ : Plane → ℝ) (hψ : ContDiff ℝ 1 ψ) (hsupp : HasCompactSupport ψ)
    (v : Plane) (t : ℝ) :
    HasDerivAt (fun s => ∫ x, u x * ψ (x + s • v) ∂μ)
      (∫ x, u x * fderiv ℝ ψ (x + t • v) v ∂μ) t := by
  let d (x : Plane) := fderiv ℝ ψ x v
  have hd : Continuous d := (hψ.continuous_fderiv one_ne_zero).clm_apply continuous_const
  obtain ⟨A, hA⟩ := hsupp.exists_bound_of_continuous hψ.continuous
  obtain ⟨B, hB⟩ := (hsupp.fderiv_apply (𝕜 := ℝ) v).exists_bound_of_continuous hd
  let F (t : ℝ) (x : Plane) := u x * ψ (x + t • v)
  let D (t : ℝ) (x : Plane) := u x * d (x + t • v)
  have hF (t : ℝ) : Integrable (F t) μ := hu.mul_bdd
    (hψ.continuous.comp (continuous_id.add continuous_const)).aestronglyMeasurable
    (Eventually.of_forall fun x => hA (x + t • v))
  have hD (t : ℝ) : AEStronglyMeasurable (D t) μ := hu.aestronglyMeasurable.mul
    (hd.comp (continuous_id.add continuous_const)).aestronglyMeasurable
  have hpoint (x : Plane) (t : ℝ) : HasDerivAt (fun s => F s x) (D t x) t := by
    have hline : HasDerivAt (fun s : ℝ => x + s • v) v t := by
      simpa only [id_eq, one_smul] using ((hasDerivAt_id t).smul_const v).const_add x
    have h := ((hψ.differentiable one_ne_zero (x + t • v)).hasFDerivAt.comp_hasDerivAt t hline).const_mul (u x)
    simpa only [F, D, d, Function.comp_apply] using h
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := F) (F' := D)
    (s := univ) univ_mem (Eventually.of_forall fun s => (hF s).aestronglyMeasurable) (hF t) (hD t)
    (bound := fun x => ‖u x‖ * B) ?_ (hu.norm.mul_const _) ?_).2
  · filter_upwards with x
    intro s _
    change ‖u x * d (x + s • v)‖ ≤ _
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (hB _) (norm_nonneg _)
  · exact Eventually.of_forall fun x s _ => hpoint x s

private theorem integral_mul_translate_plane_eq {μ : Measure Plane} {u : Plane → ℝ}
    (hu : Integrable u μ)
    (hzero : ∀ ψ : Plane → ℝ, ContDiff ℝ 1 ψ → HasCompactSupport ψ → ∀ v : Plane,
      ∫ x, u x * fderiv ℝ ψ x v ∂μ = 0)
    (ψ : Plane → ℝ) (hψ : ContDiff ℝ 1 ψ) (hsupp : HasCompactSupport ψ) (v : Plane) :
    ∀ t : ℝ, (∫ x, u x * ψ (x + t • v) ∂μ) = ∫ x, u x * ψ x ∂μ := by
  let F (t : ℝ) (x : Plane) := u x * ψ (x + t • v)
  have hInt (t : ℝ) : HasDerivAt (fun s => ∫ x, F s x ∂μ) 0 t := by
    have hDzero : (∫ x, u x * fderiv ℝ ψ (x + t • v) v ∂μ) = 0 := by
      simpa only [fderiv_comp_add_right] using
        hzero (fun x => ψ (x + t • v)) (hψ.comp (contDiff_id.add contDiff_const))
          (hsupp.comp_homeomorph (Homeomorph.addRight (t • v))) v
    rw [← hDzero]
    exact hasDerivAt_integral_mul_translate_plane hu ψ hψ hsupp v t
  intro t
  have hconst := is_const_of_deriv_eq_zero (fun t => (hInt t).differentiableAt)
    (fun t => (hInt t).deriv) t 0
  simpa only [F, zero_smul, add_zero] using hconst

private theorem integral_mul_compactTest_eq_zero {μ : Measure Plane} {u : Plane → ℝ}
    (hu : Integrable u μ)
    (hzero : ∀ ψ : Plane → ℝ, ContDiff ℝ 1 ψ → HasCompactSupport ψ → ∀ v : Plane,
      ∫ x, u x * fderiv ℝ ψ x v ∂μ = 0)
    (ψ : Plane → ℝ) (hψ : ContDiff ℝ 1 ψ) (hsupp : HasCompactSupport ψ) :
    ∫ x, u x * ψ x ∂μ = 0 := by
  let e := coordinateVector 0
  have he : ‖e‖ = 1 := by simp [e, coordinateVector]
  obtain ⟨R, hR⟩ := hsupp.isCompact.isBounded.subset_closedBall (0 : Plane)
  obtain ⟨A, hA⟩ := hsupp.exists_bound_of_continuous hψ.continuous
  let F (n : ℕ) (x : Plane) := u x * ψ (x + (n : ℝ) • e)
  have hlim : Tendsto (fun n => ∫ x, F n x ∂μ) atTop (𝓝 0) := by
    have h := tendsto_integral_of_dominated_convergence (F := F) (f := fun _ => (0 : ℝ))
      (fun x => ‖u x‖ * A) ?_ (hu.norm.mul_const _) ?_ ?_
    · simpa only [integral_zero] using h
    · intro n
      exact hu.aestronglyMeasurable.mul (hψ.continuous.comp
        (continuous_id.add continuous_const)).aestronglyMeasurable
    · intro n
      exact Eventually.of_forall fun x => (norm_mul _ _).trans_le
        (mul_le_mul_of_nonneg_left (hA _) (norm_nonneg _))
    · filter_upwards with x
      obtain ⟨N, hN⟩ := exists_nat_gt (R + ‖x‖)
      apply tendsto_const_nhds.congr'
      filter_upwards [eventually_ge_atTop N] with n hn
      have hdist : (n : ℝ) ≤ ‖x + (n : ℝ) • e‖ + ‖x‖ := by
        have h := norm_sub_le (x + (n : ℝ) • e) x
        rwa [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg (Nat.cast_nonneg _), he, mul_one] at h
      have hout : x + (n : ℝ) • e ∉ tsupport ψ := by
        intro hn'
        have hBall := hR hn'
        rw [mem_closedBall, dist_zero_right] at hBall
        have hn' : (N : ℝ) ≤ n := by exact_mod_cast hn
        linarith
      have hz : ψ (x + (n : ℝ) • e) = 0 :=
        Function.notMem_support.mp (fun h => hout (subset_tsupport _ h))
      simp only [F, hz, mul_zero]
  have hfun : (fun n : ℕ => ∫ x, F n x ∂μ) = fun _ => ∫ x, u x * ψ x ∂μ :=
    funext fun n => integral_mul_translate_plane_eq hu hzero ψ hψ hsupp e n
  rw [hfun] at hlim
  exact tendsto_nhds_unique tendsto_const_nhds hlim

/-- A finite-mass planar density with zero distributional derivative
vanishes almost everywhere. -/
theorem ae_eq_zero_of_zero_planar_distributional_derivative {μ : Measure Plane} {u : Plane → ℝ}
    (hu : Integrable u μ)
    (hzero : ∀ ψ : Plane → ℝ, ContDiff ℝ 1 ψ → HasCompactSupport ψ → ∀ v : Plane,
      ∫ x, u x * fderiv ℝ ψ x v ∂μ = 0) : u =ᵐ[μ] 0 := by
  apply ae_eq_zero_of_forall_setIntegral_isCompact_eq_zero hu
  intro K hK
  let δ (n : ℕ) : ℝ := 1 / (n + 1)
  have hδ (n : ℕ) : 0 < δ n := by dsimp [δ]; positivity
  have hδlim : Tendsto δ atTop (𝓝 0) := by
    simpa only [δ, Nat.cast_add, Nat.cast_one] using tendsto_one_div_add_atTop_nhds_zero_nat
  have hcut (n : ℕ) := exists_contDiff_support_eq_eq_one_iff (n := 1) Metric.isOpen_thickening hK.isClosed
    (Metric.self_subset_thickening (hδ n) K)
  choose ψ hψ hψbound hψsupp hψone using hcut
  have hcompact (n : ℕ) : HasCompactSupport (ψ n) := by
    rw [HasCompactSupport, tsupport, hψsupp]
    exact (hK.cthickening (r := δ n)).of_isClosed_subset isClosed_closure (closure_thickening_subset_cthickening _ _)
  rw [← integral_indicator hK.isClosed.measurableSet]
  have hlim : Tendsto (fun n : ℕ => ∫ x, u x * ψ n x ∂μ) atTop (𝓝 (∫ x, K.indicator u x ∂μ)) := by
    apply tendsto_integral_of_dominated_convergence (fun x => ‖u x‖)
    · exact fun n => hu.aestronglyMeasurable.mul (hψ n).continuous.aestronglyMeasurable
    · exact hu.norm
    · intro n
      filter_upwards with x
      have hb := hψbound n (mem_range_self x)
      rw [norm_mul, Real.norm_of_nonneg hb.1]
      exact (mul_le_mul_of_nonneg_left hb.2 (norm_nonneg _)).trans_eq (mul_one _)
    · filter_upwards with x
      apply tendsto_const_nhds.congr'
      by_cases hx : x ∈ K
      · exact Eventually.of_forall fun n => by simp only [indicator_of_mem hx, (hψone n x).mp hx, mul_one]
      · have hx' : x ∉ closure K := by simpa only [hK.isClosed.closure_eq] using hx
        filter_upwards [hδlim.eventually (Metric.eventually_notMem_thickening_of_infEDist_pos hx')] with n hn
        have hz : ψ n x = 0 := Function.notMem_support.mp (by rwa [hψsupp])
        simp only [indicator_of_notMem hx, hz, mul_zero]
  have hfun : (fun n : ℕ => ∫ x, u x * ψ n x ∂μ) = fun _ => (0 : ℝ) :=
    funext fun n => integral_mul_compactTest_eq_zero hu hzero (ψ n) (hψ n) (hcompact n)
  rw [hfun] at hlim
  exact tendsto_nhds_unique hlim tendsto_const_nhds

set_option maxHeartbeats 600000 in
/-- A finite-mass top-degree planar density with zero distributional
boundary vanishes almost everywhere. -/
theorem ae_eq_zero_of_zero_planar_distributional_boundary {μ : Measure Plane} {u : Plane → ℝ}
    (hu : Integrable u μ)
    (hzero : ∀ ω : Plane → Plane →L[ℝ] ℝ, ContDiff ℝ 1 ω → HasCompactSupport ω →
      ∫ x, u x * planarExteriorDerivativeCoefficient ω x ∂μ = 0) : u =ᵐ[μ] 0 := by
  apply ae_eq_zero_of_zero_planar_distributional_derivative hu
  intro ψ hψ hsupp v
  obtain ⟨ℓ, hℓ⟩ := exists_exterior_contraction v
  let ω (x : Plane) : Plane →L[ℝ] ℝ := ψ x • ℓ
  have hω : ContDiff ℝ 1 ω := hψ.smul contDiff_const
  have hωsupp : HasCompactSupport ω := hsupp.comp_left (g := fun r : ℝ => r • ℓ) (zero_smul _ _)
  have he (x : Plane) : planarExteriorDerivativeCoefficient ω x = fderiv ℝ ψ x v := by
    have hd : fderiv ℝ ω x = (fderiv ℝ ψ x).smulRight ℓ :=
      ((hψ.differentiable one_ne_zero x).hasFDerivAt.smul_const ℓ).fderiv
    rw [planarExteriorDerivativeCoefficient, hd]
    exact hℓ (fderiv ℝ ψ x)
  simpa only [he] using hzero ω hω hωsupp

private noncomputable def integralAgainstCompactTest (μ : Measure Plane) (ψ : Plane → ℝ)
    (hψ : Continuous ψ) (hsupp : HasCompactSupport ψ) : Lp ℝ 1 μ →L[ℝ] ℝ := by
  let hB := (hsupp.exists_bound_of_continuous hψ).choose_spec
  exact integralAgainstBoundedTest μ ψ hψ.aestronglyMeasurable (Eventually.of_forall hB)

/-- An integrable top-degree planar filling is uniquely determined by
its boundary on compactly supported smooth one-forms. -/
theorem eq_planarDensity_of_same_boundary {μ : Measure Plane} {u v : Lp ℝ 1 μ}
    (h : ∀ ω : Plane → Plane →L[ℝ] ℝ, ContDiff ℝ 1 ω → HasCompactSupport ω →
      (∫ x, u x * planarExteriorDerivativeCoefficient ω x ∂μ) =
        ∫ x, v x * planarExteriorDerivativeCoefficient ω x ∂μ) : u = v := by
  apply sub_eq_zero.mp
  apply Lp.ext
  have hzero (ω : Plane → Plane →L[ℝ] ℝ) (hω : ContDiff ℝ 1 ω) (hωs : HasCompactSupport ω) :
      (∫ x, (u - v) x * planarExteriorDerivativeCoefficient ω x ∂μ) = 0 := by
    let L := integralAgainstCompactTest μ (planarExteriorDerivativeCoefficient ω)
      (continuous_planarExteriorDerivativeCoefficient hω) (hasCompactSupport_planarExteriorDerivativeCoefficient hωs)
    change L (u - v) = 0
    rw [map_sub]
    exact sub_eq_zero.mpr (h ω hω hωs)
  exact (ae_eq_zero_of_zero_planar_distributional_boundary (L1.integrable_coeFn (u - v)) hzero).trans
    (Lp.coeFn_zero ℝ 1 μ).symm

set_option maxHeartbeats 600000 in
/-- If the boundary evaluations of a mass-summable series of planar
densities cancel, the sum of the densities is zero in `L¹`. -/
theorem tsum_eq_zero_of_zero_planar_distributional_boundary_sum {μ : Measure Plane} {J : Type*}
    (u : J → Lp ℝ 1 μ) (hMass : Summable fun j => ‖u j‖)
    (hzero : ∀ ω : Plane → Plane →L[ℝ] ℝ, ContDiff ℝ 1 ω → HasCompactSupport ω →
      HasSum (fun j => ∫ x, u j x * planarExteriorDerivativeCoefficient ω x ∂μ) 0) :
    (∑' j, u j) = 0 := by
  have hEval (ω : Plane → Plane →L[ℝ] ℝ) (hω : ContDiff ℝ 1 ω) (hωs : HasCompactSupport ω) :
      ∫ x, (∑' j, u j) x * planarExteriorDerivativeCoefficient ω x ∂μ = 0 := by
    let φ := planarExteriorDerivativeCoefficient ω
    let L := integralAgainstCompactTest μ φ (continuous_planarExteriorDerivativeCoefficient hω)
      (hasCompactSupport_planarExteriorDerivativeCoefficient hωs)
    exact ((Summable.of_norm hMass).hasSum.mapL L).unique (hzero ω hω hωs)
  apply Lp.ext
  exact (ae_eq_zero_of_zero_planar_distributional_boundary (L1.integrable_coeFn _) hEval).trans
    (Lp.coeFn_zero ℝ 1 μ).symm

end MinMax.FlatTorus
