import MinMax.FlatTorus.PlanarBoundaryKernel
import Mathlib.Analysis.Calculus.BumpFunction.Convolution
import Mathlib.Analysis.Calculus.ContDiff.Convolution
import Mathlib.Topology.Compactness.Lindelof
import Mathlib.Topology.LocallyConstant.Basic

/-!
# Local constancy of a planar density with zero boundary

On a ball where the distributional derivative vanishes, each sufficiently
small mollification has zero classical derivative on the inner ball.
Almost-everywhere convergence of mollifiers gives local constancy of the
original density.
-/

namespace MinMax.FlatTorus

open Filter MeasureTheory Metric Set Topology
open scoped Convolution

set_option maxHeartbeats 1000000 in
/-- If the distributional derivative vanishes on a ball, the density is
almost everywhere constant on the concentric ball of half the radius. -/
theorem exists_ae_eq_const_on_ball_of_zero_planar_distributional_derivative
    {u : Plane → ℝ} (hu : Integrable u volume) (p : Plane) {r : ℝ} (hr : 0 < r)
    (hZero : ∀ ψ : Plane → ℝ, ContDiff ℝ 1 ψ → tsupport ψ ⊆ ball p r → ∀ v : Plane,
      (∫ x, u x * fderiv ℝ ψ x v) = 0) :
    ∃ c : ℝ, ∀ᵐ x ∂(volume : Measure Plane).restrict (ball p (r / 2)), u x = c := by
  let B := ball p (r / 2)
  let δ (n : ℕ) : ℝ := (r / 2) * (1 / ((n : ℝ) + 1))
  have hδ (n : ℕ) : 0 < δ n := by dsimp [δ]; positivity
  have hδle (n : ℕ) : δ n ≤ r / 2 := by
    have hDenom : 0 < (n : ℝ) + 1 := by positivity
    have hRecip : (1 : ℝ) / ((n : ℝ) + 1) ≤ 1 :=
      (div_le_one hDenom).mpr (by linarith [Nat.cast_nonneg (α := ℝ) n])
    exact mul_le_of_le_one_right (by positivity) hRecip
  let φ (n : ℕ) : ContDiffBump (0 : Plane) := ⟨δ n / 2, δ n, by positivity, by linarith [hδ n]⟩
  let χ (n : ℕ) := (φ n).normed (volume : Measure Plane)
  let L : ℝ →L[ℝ] ℝ →L[ℝ] ℝ := ContinuousLinearMap.lsmul ℝ ℝ
  let g (n : ℕ) : Plane → ℝ := u ⋆[L, volume] χ n
  have hCompact (n : ℕ) : HasCompactSupport (χ n) := (φ n).hasCompactSupport_normed
  have hSmooth (n : ℕ) : ContDiff ℝ 1 (χ n) := (φ n).contDiff_normed
  have hDer (n : ℕ) (x : Plane) := (hCompact n).hasFDerivAt_convolution_right L
    hu.locallyIntegrable (hSmooth n) x
  have hConst (n : ℕ) (x y : Plane) (hx : x ∈ B) (hy : y ∈ B) : g n x = g n y := by
    apply (convex_ball p (r / 2)).is_const_of_fderivWithin_eq_zero
      (fun z _ => (hDer n z).differentiableAt.differentiableWithinAt) _ hx hy
    intro z hz
    rw [fderivWithin_of_isOpen isOpen_ball hz, (hDer n z).fderiv]
    ext v
    rw [convolution_precompR_apply L hu.locallyIntegrable
      ((hCompact n).fderiv ℝ) ((hSmooth n).continuous_fderiv one_ne_zero)]
    change (∫ t, u t * fderiv ℝ (χ n) (z - t) v) = 0
    let ψ (t : Plane) := χ n (z - t)
    have hψ : ContDiff ℝ 1 ψ := (hSmooth n).comp (contDiff_const.sub contDiff_id)
    have hSub : tsupport ψ ⊆ closedBall z (δ n) := by
      apply closure_minimal _ isClosed_closedBall
      intro t ht
      have ht' : z - t ∈ Function.support (χ n) := ht
      rw [(φ n).support_normed_eq (μ := (volume : Measure Plane))] at ht'
      rw [mem_ball, dist_zero_right] at ht'
      rw [mem_closedBall, dist_comm, dist_eq_norm]
      exact ht'.le
    have hIn : tsupport ψ ⊆ ball p r := by
      intro t ht
      have he := dist_triangle t z p
      have ht' := mem_closedBall.mp (hSub ht)
      have hz' := mem_ball.mp hz
      exact mem_ball.mpr (by linarith [hδle n])
    have hD (t : Plane) : fderiv ℝ ψ t (-v) = fderiv ℝ (χ n) (z - t) v := by
      have hsub : HasFDerivAt (fun t : Plane => z - t) (-ContinuousLinearMap.id ℝ Plane) t := by
        exact (hasFDerivAt_id t).const_sub z
      have hdψ : HasFDerivAt ψ ((fderiv ℝ (χ n) (z - t)).comp (-ContinuousLinearMap.id ℝ Plane)) t :=
        ((hSmooth n).differentiable one_ne_zero (z - t)).hasFDerivAt.comp t hsub
      rw [hdψ.fderiv]
      simp only [ContinuousLinearMap.comp_apply, neg_apply, ContinuousLinearMap.id_apply, neg_neg]
    simpa only [hD] using hZero ψ hψ hIn (-v)
  have hδT : Tendsto δ atTop (𝓝 0) := by
    simpa only [δ, Function.comp_def, mul_zero] using tendsto_one_div_add_atTop_nhds_zero_nat.const_mul (r / 2)
  have hRatio : ∀ᶠ n : ℕ in atTop, (φ n).rOut ≤ (2 : ℝ) * (φ n).rIn :=
    Eventually.of_forall fun n => by change δ n ≤ 2 * (δ n / 2); linarith
  have hApprox : ∀ᵐ x ∂(volume : Measure Plane), Tendsto (fun n => g n x) atTop (𝓝 (u x)) := by
    filter_upwards [ContDiffBump.ae_convolution_tendsto_right_of_locallyIntegrable (φ := φ) hδT hRatio
      hu.locallyIntegrable] with x hx
    apply hx.congr
    intro n
    rw [convolution_lsmul_swap]
    change (∫ t, χ n (x - t) • u t) = ∫ t, u t • χ n (x - t)
    exact integral_congr_ae (Eventually.of_forall fun t => mul_comm (χ n (x - t)) (u t))
  let μ := (volume : Measure Plane).restrict B
  have hAE : ∀ᵐ x ∂μ, x ∈ B ∧ Tendsto (fun n => g n x) atTop (𝓝 (u x)) :=
    (ae_restrict_mem measurableSet_ball).and (ae_mono Measure.restrict_le_self hApprox)
  have hμ : μ ≠ 0 := by
    intro h
    have hz : (volume : Measure Plane) B = 0 := by
      simpa only [μ, Measure.restrict_apply_univ, Measure.coe_zero, Pi.zero_apply] using
        congrArg (fun ν : Measure Plane => ν univ) h
    exact (measure_ball_pos (μ := (volume : Measure Plane)) p (by positivity : 0 < r / 2)).ne' hz
  let : NeBot (ae μ) := ae_neBot.mpr hμ
  obtain ⟨x, hx, hxl⟩ := hAE.exists
  refine ⟨u x, ?_⟩
  filter_upwards [hAE] with y ⟨hy, hyl⟩
  exact tendsto_nhds_unique hyl (hxl.congr fun n => hConst n x y hx hy)

/-- A density with zero distributional derivative is almost everywhere
constant on each preconnected open region. -/
theorem exists_ae_eq_const_on_open_of_zero_planar_distributional_derivative
    {u : Plane → ℝ} (hu : Integrable u volume) {Ω : Set Plane} (hΩ : IsOpen Ω)
    (hConn : IsPreconnected Ω)
    (hZero : ∀ ψ : Plane → ℝ, ContDiff ℝ 1 ψ → tsupport ψ ⊆ Ω → ∀ v : Plane,
      (∫ x, u x * fderiv ℝ ψ x v) = 0) :
    ∃ c : ℝ, ∀ᵐ x ∂(volume : Measure Plane).restrict Ω, u x = c := by
  rcases Ω.eq_empty_or_nonempty with rfl | ⟨x₀, hx₀⟩
  · exact ⟨0, by simp⟩
  have hBall (x : Ω) : ∃ r : ℝ, 0 < r ∧ ball (x : Plane) r ⊆ Ω :=
    Metric.isOpen_iff.mp hΩ x x.property
  choose r hr hSub using hBall
  let B (x : Ω) := ball (x : Plane) (r x / 2)
  have hLoc (x : Ω) : ∃ c : ℝ, ∀ᵐ q ∂(volume : Measure Plane).restrict (B x), u q = c :=
    exists_ae_eq_const_on_ball_of_zero_planar_distributional_derivative hu x (hr x)
      (fun ψ hp hs => hZero ψ hp (hs.trans (hSub x)))
  choose c hc using hLoc
  have hAt (x : Ω) : (x : Plane) ∈ B x := mem_ball_self (by positivity [hr x])
  have hLocal : IsLocallyConstant c := by
    apply (IsLocallyConstant.iff_eventually_eq _).mpr
    intro x
    have hNhds : ∀ᶠ y : Ω in 𝓝 x, (y : Plane) ∈ B x :=
      (continuous_subtype_val.tendsto x).eventually (isOpen_ball.mem_nhds (hAt x))
    filter_upwards [hNhds] with y hy
    let A := B x ∩ B y
    let μ := (volume : Measure Plane).restrict A
    have hPos : 0 < (volume : Measure Plane) A :=
      (isOpen_ball.inter isOpen_ball).measure_pos volume ⟨y, hy, hAt y⟩
    have hμ : μ ≠ 0 := by
      intro h
      have hz := congrArg (fun ν : Measure Plane => ν univ) h
      simp only [μ, Measure.restrict_apply_univ, Measure.coe_zero, Pi.zero_apply] at hz
      exact hPos.ne' hz
    let : NeBot (ae μ) := ae_neBot.mpr hμ
    have hAtY : ∀ᵐ q ∂μ, u q = c y := ae_mono (Measure.restrict_mono inter_subset_right le_rfl) (hc y)
    have hAtX : ∀ᵐ q ∂μ, u q = c x := ae_mono (Measure.restrict_mono inter_subset_left le_rfl) (hc x)
    have hPair := hAtY.and hAtX
    obtain ⟨q, hqy, hqx⟩ := hPair.exists
    exact hqy.symm.trans hqx
  let : PreconnectedSpace Ω := isPreconnected_iff_preconnectedSpace.mp hConn
  let x : Ω := ⟨x₀, hx₀⟩
  have hConst (y : Ω) : c y = c x := hLocal.apply_eq_of_preconnectedSpace y x
  have hCover : Ω ⊆ ⋃ y : Ω, B y := fun q hq => mem_iUnion.mpr ⟨⟨q, hq⟩, hAt ⟨q, hq⟩⟩
  obtain ⟨J, hJ, hSubCover⟩ := (IsLindelof.of_coe (s := Ω)).elim_countable_subcover B
    (fun _ => isOpen_ball) hCover
  let : Countable J := hJ.to_subtype
  have hEach (j : J) : ∀ᵐ q ∂(volume : Measure Plane), q ∈ B j.val → u q = c x := by
    apply (ae_restrict_iff' measurableSet_ball).mp
    simpa only [hConst] using hc j.val
  refine ⟨c x, (ae_restrict_iff' hΩ.measurableSet).mpr ?_⟩
  filter_upwards [ae_all_iff.mpr hEach] with q hq hqΩ
  obtain ⟨j, hj⟩ := mem_iUnion.mp (hSubCover hqΩ)
  obtain ⟨hjJ, hjB⟩ := mem_iUnion.mp hj
  exact hq ⟨j, hjJ⟩ hjB

/-- A planar density with boundary equal to the current of a path is
almost everywhere constant on a preconnected open set disjoint from its trace. -/
theorem exists_ae_eq_const_on_open_off_planarTrace
    {u : Plane → ℝ} (hu : Integrable u volume) {F v : ℝ → Plane} {Ω : Set Plane}
    (hΩ : IsOpen Ω) (hConn : IsPreconnected Ω) (hOff : Disjoint Ω (F '' Icc 0 1))
    (hBoundary : ∀ ω : Plane → Plane →L[ℝ] ℝ, ContDiff ℝ 1 ω →
      (∫ x, u x * planarExteriorDerivativeCoefficient ω x) = ∫ t in (0 : ℝ)..1, ω (F t) (v t)) :
    ∃ c : ℝ, ∀ᵐ x ∂(volume : Measure Plane).restrict Ω, u x = c := by
  apply exists_ae_eq_const_on_open_of_zero_planar_distributional_derivative hu hΩ hConn
  intro ψ hψ hSupp a
  obtain ⟨ℓ, hℓ⟩ := exists_exterior_contraction a
  let ω (x : Plane) : Plane →L[ℝ] ℝ := ψ x • ℓ
  have hω : ContDiff ℝ 1 ω := hψ.smul contDiff_const
  have hSupport : tsupport ω ⊆ Ω := by
    apply Subset.trans _ hSupp
    apply closure_mono
    intro x hx hψx
    exact hx (by simp [ω, hψx])
  have hD (x : Plane) : planarExteriorDerivativeCoefficient ω x = fderiv ℝ ψ x a := by
    have hd : fderiv ℝ ω x = (fderiv ℝ ψ x).smulRight ℓ :=
      ((hψ.differentiable one_ne_zero x).hasFDerivAt.smul_const ℓ).fderiv
    rw [planarExteriorDerivativeCoefficient, hd]
    exact hℓ (fderiv ℝ ψ x)
  simp_rw [← hD]
  rw [hBoundary ω hω]
  calc
    _ = ∫ _t in (0 : ℝ)..1, (0 : ℝ) := by
      apply intervalIntegral.integral_congr
      intro t ht
      have hFt : F t ∉ Ω := fun h => (disjoint_left.mp hOff) h ⟨t, by simpa [uIcc_of_le zero_le_one] using ht, rfl⟩
      have hAt : ω (F t) = 0 := Function.notMem_support.mp (fun h => hFt (hSupport (subset_tsupport _ h)))
      change ω (F t) (v t) = 0
      rw [hAt, zero_apply]
    _ = 0 := by simp

end MinMax.FlatTorus
