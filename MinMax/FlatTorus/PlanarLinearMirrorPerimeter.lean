import MinMax.FlatTorus.PlanarFiniteMirrorPerimeter
import MinMax.FlatTorus.PlanarLinearStrips
import MinMax.FlatTorus.PlanarMirrorCutoff

/-!
# Perimeter across planar affine mirror lines

A smooth scalar cutoff vanishes near a line and equals one outside a
strip of width proportional to the inverse frequency. Its derivative
grows at most linearly with the frequency. For bounded densities in a
bounded ball the strip area cancels that growth.
-/

namespace MinMax.FlatTorus

open Filter MeasureTheory Metric Set Topology
open scoped ENNReal

private noncomputable def awayTransition (z : ℝ) : ℝ :=
  Real.smoothTransition (z - 1) + Real.smoothTransition (-z - 1)

private theorem contDiff_awayTransition : ContDiff ℝ 1 awayTransition := by
  unfold awayTransition
  fun_prop

private theorem awayTransition_range (z : ℝ) : 0 ≤ awayTransition z ∧ awayTransition z ≤ 1 := by
  unfold awayTransition
  constructor
  · exact add_nonneg (Real.smoothTransition.nonneg _) (Real.smoothTransition.nonneg _)
  · rcases le_total 0 z with h | h
    · rw [Real.smoothTransition.zero_of_nonpos (by linarith : -z - 1 ≤ 0), add_zero]
      exact Real.smoothTransition.le_one _
    · rw [Real.smoothTransition.zero_of_nonpos (by linarith : z - 1 ≤ 0), zero_add]
      exact Real.smoothTransition.le_one _

private theorem awayTransition_zero {z : ℝ} (h : |z| ≤ 1) : awayTransition z = 0 := by
  obtain ⟨h₁, h₂⟩ := abs_le.mp h
  rw [awayTransition, Real.smoothTransition.zero_of_nonpos (by linarith : z - 1 ≤ 0),
    Real.smoothTransition.zero_of_nonpos (by linarith : -z - 1 ≤ 0), zero_add]

private theorem awayTransition_one {z : ℝ} (h : 2 ≤ |z|) : awayTransition z = 1 := by
  rcases le_total 0 z with hz | hz
  · rw [abs_of_nonneg hz] at h
    rw [awayTransition, Real.smoothTransition.one_of_one_le (by linarith : 1 ≤ z - 1),
      Real.smoothTransition.zero_of_nonpos (by linarith : -z - 1 ≤ 0), add_zero]
  · rw [abs_of_nonpos hz] at h
    rw [awayTransition, Real.smoothTransition.one_of_one_le (by linarith : 1 ≤ -z - 1),
      Real.smoothTransition.zero_of_nonpos (by linarith : z - 1 ≤ 0), zero_add]

private theorem deriv_awayTransition_zero {z : ℝ} (h : 2 < |z|) : deriv awayTransition z = 0 := by
  have hN : ∀ᶠ y in 𝓝 z, 2 < |y| :=
    (isOpen_lt continuous_const continuous_abs).mem_nhds h
  have hEq : awayTransition =ᶠ[𝓝 z] fun _ => 1 := hN.mono fun _ hy => awayTransition_one hy.le
  rw [hEq.deriv_eq, deriv_const]

set_option maxHeartbeats 1400000 in
/-- A single affine mirror line admits smooth cutoffs with uniform integrated
derivative error for every bounded density supported in a prescribed ball. -/
theorem exists_planar_linearMirror_cutoffs
    (u : Lp ℝ 1 (volume : Measure Plane)) (ξ : Plane →L[ℝ] ℝ) (hξ : ξ ≠ 0) (a : ℝ)
    {R : ℝ} (hR : 0 ≤ R) (hBound : ∀ᵐ x ∂(volume : Measure Plane), |u x| ≤ 1)
    (hSupport : ∀ᵐ x ∂(volume : Measure Plane), x ∉ closedBall 0 R → u x = 0) :
    ∃ (χ : ℕ → Plane → ℝ) (E : ℝ),
      (∀ n, ContDiff ℝ 1 (χ n)) ∧ (∀ n x, |χ n x| ≤ 1) ∧
      (∀ n, VanishesNearSet (χ n) {x | ξ x = a}) ∧
      (∀ᵐ x ∂(volume : Measure Plane), Tendsto (fun n => χ n x) atTop (𝓝 1)) ∧
      ∀ n (ψ : Plane → ℝ), ContDiff ℝ 1 ψ → HasCompactSupport ψ →
        (∀ x, |ψ x| ≤ 1) → ∀ v : Plane,
          |∫ x, u x * ψ x * fderiv ℝ (χ n) x v| ≤ E * ‖v‖ := by
  obtain ⟨C, hC, hStrip⟩ := exists_volume_planar_linearStrip_inter_closedBall_le ξ hξ hR
  obtain ⟨M, hM, hDerivative⟩ := exists_abs_deriv_smoothTransition_le
  have hBoundDerivative (z : ℝ) : |deriv awayTransition z| ≤ 2 * M := by
    have hp := ((Real.smoothTransition.contDiff (n := 1)).differentiable one_ne_zero (z - 1)).hasDerivAt
    have hn := ((Real.smoothTransition.contDiff (n := 1)).differentiable one_ne_zero (-z - 1)).hasDerivAt
    have ha := hp.comp z ((hasDerivAt_id z).sub_const 1)
    have hb := hn.comp z (((hasDerivAt_id z).neg).sub_const 1)
    have h : HasDerivAt awayTransition
        (deriv Real.smoothTransition (z - 1) - deriv Real.smoothTransition (-z - 1)) z := by
      change HasDerivAt ((fun y : ℝ => Real.smoothTransition (y - 1)) +
        fun y : ℝ => Real.smoothTransition (-y - 1)) _ _
      simpa [Function.comp_def, sub_eq_add_neg] using ha.add hb
    rw [h.deriv, two_mul]
    exact (abs_sub _ _).trans (add_le_add (hDerivative _) (hDerivative _))
  let k (n : ℕ) : ℝ := (n : ℝ) + 1
  have hk (n : ℕ) : 0 < k n := by dsimp [k]; positivity
  let z (n : ℕ) (x : Plane) := k n * (ξ x - a)
  let χ (n : ℕ) := awayTransition ∘ z n
  let E := 4 * C * M * ‖ξ‖
  have hzDiff (n : ℕ) : ContDiff ℝ 1 (z n) := by
    change ContDiff ℝ 1 (fun x => k n * (ξ x - a))
    exact contDiff_const.mul (ξ.contDiff.sub contDiff_const)
  have hχDiff (n : ℕ) : ContDiff ℝ 1 (χ n) := contDiff_awayTransition.comp (hzDiff n)
  have hDeriv (n : ℕ) (x : Plane) : fderiv ℝ (χ n) x =
      (k n * deriv awayTransition (z n x)) • ξ := by
    have hz : HasFDerivAt (z n) (k n • ξ) x := (ξ.hasFDerivAt.sub_const a).const_smul (k n)
    have hχ := (contDiff_awayTransition.differentiable one_ne_zero (z n x)).hasDerivAt
    exact (hχ.comp_hasFDerivAt x hz).fderiv.trans (by rw [smul_smul, mul_comm])
  refine ⟨χ, E, hχDiff, fun n x => ?_, ?_, ?_, ?_⟩
  · exact abs_le.mpr ⟨(by norm_num : (-1 : ℝ) ≤ 0).trans (awayTransition_range _).1,
      (awayTransition_range _).2⟩
  · intro n x hx
    have hx' : z n x = 0 := by dsimp [z]; rw [show ξ x = a from hx, sub_self, mul_zero]
    have hN : ∀ᶠ y in 𝓝 x, |z n y| < 1 := by
      apply (isOpen_lt ((hzDiff n).continuous.abs) continuous_const).mem_nhds
      change |z n x| < 1
      rw [hx', abs_zero]
      exact zero_lt_one
    exact hN.mono (fun _ hy => awayTransition_zero hy.le)
  · filter_upwards [ae_iff.mpr (show (volume : Measure Plane) {x | ¬ ξ x ≠ a} = 0 by
      simpa only [ne_eq, not_not] using volume_planar_linearLevel_eq_zero ξ hξ a)] with x hx
    have hd : 0 < |ξ x - a| := abs_pos.mpr (sub_ne_zero.mpr hx)
    have hN : ∀ᶠ n : ℕ in atTop, 2 / |ξ x - a| < (n : ℝ) :=
      tendsto_natCast_atTop_atTop.eventually (eventually_gt_atTop _)
    apply tendsto_const_nhds.congr'
    filter_upwards [hN] with n hn
    have hz' := (div_lt_iff₀ hd).mp hn
    have he : 2 ≤ |z n x| := by
      rw [show z n x = k n * (ξ x - a) from rfl, abs_mul, abs_of_pos (hk n)]
      dsimp [k]
      nlinarith only [hz', hd]
    exact (awayTransition_one he).symm
  · intro n ψ hψ hψS hψBound v
    let μ : Measure Plane := volume
    let K := closedBall (0 : Plane) R ∩ {x : Plane | |ξ x - a| ≤ 2 / k n}
    have hK : MeasurableSet K := measurableSet_closedBall.inter
      (measurableSet_le ((ξ.continuous.sub continuous_const).abs.measurable) measurable_const)
    have hMass : μ K ≤ ENNReal.ofReal (C * (2 / k n)) := hStrip a (by positivity)
    have hTop : μ K ≠ ∞ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hMass
    let D := 2 * M * k n * ‖ξ‖ * ‖v‖
    have hD : 0 ≤ D := by dsimp [D]; positivity
    let g (x : Plane) := u x * ψ x * fderiv ℝ (χ n) x v
    let b := K.indicator (fun _ => D)
    have hb : Integrable b μ := (integrable_indicator_iff hK).mpr (integrableOn_const hTop)
    have hgMeas : AEStronglyMeasurable g μ := ((Lp.aestronglyMeasurable u).mul hψ.continuous.aestronglyMeasurable).mul
      (((hχDiff n).continuous_fderiv one_ne_zero).clm_apply continuous_const).aestronglyMeasurable
    have hDom : ∀ᵐ x ∂μ, ‖g x‖ ≤ b x := by
      filter_upwards [hBound, hSupport] with x hx hu
      by_cases hIn : x ∈ K
      · rw [show b x = D from indicator_of_mem hIn _, Real.norm_eq_abs]
        have hNorm : |ξ v| ≤ ‖ξ‖ * ‖v‖ := by rw [← Real.norm_eq_abs]; exact ξ.le_opNorm v
        simp only [g, hDeriv, smul_apply, smul_eq_mul, abs_mul, abs_of_pos (hk n)]
        dsimp only [D]
        calc
          _ ≤ (1 * 1) * (k n * (2 * M) * (‖ξ‖ * ‖v‖)) := by
            gcongr
            · exact hψBound x
            · exact hBoundDerivative _
          _ = _ := by ring
      · rw [show b x = 0 from indicator_of_notMem hIn _]
        by_cases hxBall : x ∈ closedBall (0 : Plane) R
        · have hz' : 2 < |z n x| := by
            have h : 2 / k n < |ξ x - a| := lt_of_not_ge fun hh => hIn ⟨hxBall, hh⟩
            rw [show z n x = k n * (ξ x - a) from rfl, abs_mul, abs_of_pos (hk n)]
            exact ((div_lt_iff₀ (hk n)).mp h).trans_le (mul_comm _ _).le
          simp [g, hDeriv, deriv_awayTransition_zero hz']
        · simp [g, hu hxBall]
    have hg : Integrable g μ := hb.mono' hgMeas hDom
    have hMassReal : μ.real K ≤ C * (2 / k n) := by
      have hm := ENNReal.toReal_mono ENNReal.ofReal_ne_top hMass
      rwa [ENNReal.toReal_ofReal (by positivity)] at hm
    calc
      |∫ x, g x ∂μ| ≤ ∫ x, |g x| ∂μ := abs_integral_le_integral_abs
      _ ≤ ∫ x, b x ∂μ := integral_mono_ae hg.abs hb (by
        filter_upwards [hDom] with x hx
        simpa only [Real.norm_eq_abs] using hx)
      _ = μ.real K * D := by rw [integral_indicator_const D hK, smul_eq_mul]
      _ ≤ (C * (2 / k n)) * D := mul_le_mul_of_nonneg_right hMassReal hD
      _ = E * ‖v‖ := by
        dsimp only [D, E]
        field_simp [(hk n).ne']
        ring

/-- A bounded planar density with bounded support and finite variation off
finitely many affine lines has a finite vector-measure boundary. -/
theorem exists_planarDensityBoundary_of_finite_linearMirrors
    {ι : Type*} [Fintype ι] (u : Lp ℝ 1 (volume : Measure Plane))
    (ξ : ι → Plane →L[ℝ] ℝ) (hξ : ∀ i, ξ i ≠ 0) (a : ι → ℝ)
    {R B : ℝ} (hR : 0 ≤ R) (hBound : ∀ᵐ x ∂(volume : Measure Plane), |u x| ≤ 1)
    (hSupport : ∀ᵐ x ∂(volume : Measure Plane), x ∉ closedBall 0 R → u x = 0)
    (hAway : PlanarVariationBoundAway u (⋃ i, {x | ξ i x = a i}) B) :
    ∃ U : VectorMeasure Plane Plane, IsFiniteMeasure U.variation ∧ HasPlanarDensityBoundary u U := by
  classical
  choose χ E hDiff hCutBound hZero hLim hError using
    fun i => exists_planar_linearMirror_cutoffs u (ξ i) (hξ i) (a i) hR hBound hSupport
  exact exists_planarDensityBoundary_of_finite_away_cutoffs u _ hAway χ E hDiff hCutBound hZero
    (ae_all_iff.mpr hLim) hError

end MinMax.FlatTorus
