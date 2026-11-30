import MinMax.FlatTorus.PlanarMirrorCutoff
import MinMax.FlatTorus.PlanarSplicePerimeter
import MinMax.FlatTorus.StripAveraging

/-!
# A planar cut with controlled splice perimeter

A cut in a prescribed interval can be chosen so that the interface
contribution is bounded by a constant times the (L^1) mismatch divided
by the interval length. The original variations are counted only in the
regions where their respective densities are used.
-/

namespace MinMax.FlatTorus

open Filter MeasureTheory Set
open scoped ENNReal Topology

private theorem exists_frequently_small_planar_cut_error
    (ξ : Plane →L[ℝ] ℝ) (u v : Lp ℝ 1 (volume : Measure Plane))
    {a b B : ℝ} (hB : 0 < B)
    (hMismatch : (∫ x, |v x - u x|) < B * (b - a))
    {N : Set ℝ} (hN : volume N = 0)
    (r : ℕ → ℝ) (hr : ∀ n, 0 < r n) :
    ∃ t ∈ Icc a b, t ∉ N ∧ ∃ᶠ n in atTop,
      (∫ x in ξ ⁻¹' Icc t (t + r n), |v x - u x|) < B * r n := by
  let w (x : Plane) := |v x - u x|
  have hw : Integrable w volume := ((L1.integrable_coeFn v).sub (L1.integrable_coeFn u)).abs
  have hw₀ (x : Plane) : 0 ≤ w x := abs_nonneg _
  let ρ := (volume : Measure Plane).withDensity (fun x => ENNReal.ofReal (w x))
  let ν := ρ.map ξ
  have hOfReal (S : Set Plane) : ENNReal.ofReal (∫ x in S, w x) = ∫⁻ x in S, ENNReal.ofReal (w x) :=
    ofReal_integral_eq_lintegral_ofReal hw.restrict (Eventually.of_forall hw₀)
  have hρ (S : Set Plane) (hS : MeasurableSet S) : ρ S = ENNReal.ofReal (∫ x in S, w x) := by
    change ((volume : Measure Plane).withDensity (fun x => ENNReal.ofReal (w x))) S = _
    rw [withDensity_apply _ hS, hOfReal]
  have hν (S : Set ℝ) (hS : MeasurableSet S) : ν S = ENNReal.ofReal (∫ x in ξ ⁻¹' S, w x) := by
    change (ρ.map ξ) S = _
    rw [Measure.map_apply ξ.continuous.measurable hS, hρ _ (hS.preimage ξ.continuous.measurable)]
  have hνuniv : ν univ = ENNReal.ofReal (∫ x, w x) := by rw [hν _ MeasurableSet.univ, preimage_univ, Measure.restrict_univ]
  let : IsFiniteMeasure ν := ⟨by rw [hνuniv]; exact ENNReal.ofReal_lt_top⟩
  have hMass : ν univ < ENNReal.ofReal B * ENNReal.ofReal (b - a) := by
    rw [hνuniv, ← ENNReal.ofReal_mul hB.le]
    exact (ENNReal.ofReal_lt_ofReal_iff ((integral_nonneg hw₀).trans_lt hMismatch)).mpr hMismatch
  obtain ⟨t, ht, htN, he⟩ :=
    exists_cut_frequently_normalized_measure_movingIcc_lt ν r hr hN hMass
  refine ⟨t, ht, htN, he.mono fun n hn => ?_⟩
  have hNe : ENNReal.ofReal (r n) ≠ 0 := ENNReal.ofReal_ne_zero_iff.mpr (hr n)
  have hLe : ν (Icc t (t + r n)) < ENNReal.ofReal B * ENNReal.ofReal (r n) := by
    have hh := ENNReal.mul_lt_mul_left hNe ENNReal.ofReal_ne_top hn
    rwa [mul_right_comm, ENNReal.inv_mul_cancel hNe ENNReal.ofReal_ne_top, one_mul] at hh
  rw [hν _ measurableSet_Icc, ← ENNReal.ofReal_mul hB.le] at hLe
  exact (ENNReal.ofReal_lt_ofReal_iff (mul_pos hB (hr n))).mp hLe

private noncomputable def halfspaceTransition (ξ : Plane →L[ℝ] ℝ) (t : ℝ) (n : ℕ) (x : Plane) : ℝ :=
  Real.smoothTransition (((n : ℝ) + 1) * (ξ x - t))

private theorem contDiff_halfspaceTransition (ξ : Plane →L[ℝ] ℝ) (t : ℝ) (n : ℕ) :
    ContDiff ℝ 1 (halfspaceTransition ξ t n) :=
  Real.smoothTransition.contDiff.comp
    (contDiff_const.mul ((ξ.contDiff : ContDiff ℝ 1 (⇑ξ)).sub (contDiff_const (c := t))))

private theorem fderiv_halfspaceTransition (ξ : Plane →L[ℝ] ℝ) (t : ℝ) (n : ℕ) (x : Plane) :
    fderiv ℝ (halfspaceTransition ξ t n) x =
      (((n : ℝ) + 1) * deriv Real.smoothTransition (((n : ℝ) + 1) * (ξ x - t))) • ξ := by
  let k : ℝ := (n : ℝ) + 1
  have h : HasFDerivAt (fun p => k * (ξ p - t)) (k • ξ) x :=
    (ξ.hasFDerivAt.sub_const t).const_smul k
  have hs := ((Real.smoothTransition.contDiff (n := 1)).differentiable one_ne_zero
    (k * (ξ x - t))).hasDerivAt
  exact (hs.comp_hasFDerivAt x h).fderiv.trans (by rw [smul_smul, mul_comm])

private theorem tendsto_halfspaceTransition (ξ : Plane →L[ℝ] ℝ) (t : ℝ) (x : Plane) :
    Tendsto (fun n => halfspaceTransition ξ t n x) atTop
      (𝓝 (({p : Plane | t < ξ p}).indicator (fun _ => (1 : ℝ)) x)) := by
  by_cases hx : t < ξ x
  · have hLarge : ∀ᶠ n : ℕ in atTop, 1 / (ξ x - t) < (n : ℝ) :=
      tendsto_natCast_atTop_atTop.eventually (eventually_gt_atTop _)
    rw [indicator_of_mem (show x ∈ {p : Plane | t < ξ p} from hx)]
    apply tendsto_const_nhds.congr'
    filter_upwards [hLarge] with n hn
    have h := (div_lt_iff₀ (sub_pos.mpr hx)).mp hn
    exact (Real.smoothTransition.one_of_one_le (by nlinarith [sub_pos.mpr hx])).symm
  · rw [indicator_of_notMem (show x ∉ {p : Plane | t < ξ p} from hx)]
    convert (tendsto_const_nhds (x := (0 : ℝ))) using 1
    funext n
    exact Real.smoothTransition.zero_of_nonpos
      (mul_nonpos_of_nonneg_of_nonpos (by positivity) (sub_nonpos.mpr (le_of_not_gt hx)))

private theorem halfspaceTransition_error_bound (ξ : Plane →L[ℝ] ℝ) (t : ℝ)
    (u v : Lp ℝ 1 (volume : Measure Plane)) {M : ℝ}
    (hD : ∀ y, |deriv Real.smoothTransition y| ≤ M) (n : ℕ) :
    (∫ x, |v x - u x| * ‖fderiv ℝ (halfspaceTransition ξ t n) x‖) ≤
      (((n : ℝ) + 1) * M * ‖ξ‖) *
        ∫ x in ξ ⁻¹' Icc t (t + ((n : ℝ) + 1)⁻¹), |v x - u x| := by
  let k : ℝ := (n : ℝ) + 1
  have hk : 0 < k := by dsimp [k]; positivity
  let A := k * M * ‖ξ‖
  let S := ξ ⁻¹' Icc t (t + k⁻¹)
  have hS : MeasurableSet S := measurableSet_Icc.preimage ξ.continuous.measurable
  let w (x : Plane) := |v x - u x|
  have hw : Integrable w volume := ((L1.integrable_coeFn v).sub (L1.integrable_coeFn u)).abs
  have hGrad (x : Plane) : ‖fderiv ℝ (halfspaceTransition ξ t n) x‖ ≤ A := by
    rw [fderiv_halfspaceTransition, norm_smul, Real.norm_eq_abs, abs_mul, abs_of_pos hk]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hD _) hk.le) (norm_nonneg _)
  have hOff (x : Plane) (hx : x ∉ S) : fderiv ℝ (halfspaceTransition ξ t n) x = 0 := by
    rw [fderiv_halfspaceTransition]
    have hx' : k * (ξ x - t) ∉ Icc (0 : ℝ) 1 := by
      rintro ⟨h₀, h₁⟩
      apply hx
      change ξ x ∈ Icc t (t + k⁻¹)
      refine ⟨sub_nonneg.mp (nonneg_of_mul_nonneg_left (by simpa only [mul_comm] using h₀) hk), ?_⟩
      have he := (le_div_iff₀ hk).mpr (by rwa [mul_comm] : (ξ x - t) * k ≤ 1)
      rw [one_div] at he
      linarith
    rw [smoothTransition_deriv_eq_zero_of_outside hx', mul_zero, zero_smul]
  change (∫ x, w x * ‖fderiv ℝ (halfspaceTransition ξ t n) x‖) ≤ A * ∫ x in S, w x
  rw [← integral_const_mul, ← integral_indicator hS]
  have hG := (contDiff_halfspaceTransition ξ t n).continuous_fderiv one_ne_zero
  apply integral_mono_ae (hw.mul_bdd hG.norm.aestronglyMeasurable (Eventually.of_forall fun x => by
    simpa using hGrad x)) ((hw.const_mul A).indicator hS)
  filter_upwards with x
  by_cases hx : x ∈ S
  · rw [indicator_of_mem hx, mul_comm A]
    exact mul_le_mul_of_nonneg_left (hGrad x) (abs_nonneg _)
  · simp [indicator_of_notMem hx, hOff x hx]

/-- There is a cut in the prescribed interval, outside a given null set,
with finite splice perimeter controlled by the two regional variations and
the (L^1) mismatch across the transition. -/
theorem exists_planarHalfspaceSplice_boundary_mass_le
    (ξ : Plane →L[ℝ] ℝ) (u v : Lp ℝ 1 (volume : Measure Plane))
    (U V : VectorMeasure Plane Plane) [IsFiniteMeasure U.variation] [IsFiniteMeasure V.variation]
    (hU : HasPlanarDensityBoundary u U) (hV : HasPlanarDensityBoundary v V)
    {a b B M : ℝ} (hB : 0 < B) (hM : 0 ≤ M)
    (hD : ∀ y, |deriv Real.smoothTransition y| ≤ M)
    (hMismatch : (∫ x, |v x - u x|) < B * (b - a))
    {N : Set ℝ} (hN : volume N = 0) :
    ∃ t ∈ Icc a b, t ∉ N ∧
      ∃ W : VectorMeasure Plane Plane, IsFiniteMeasure W.variation ∧
        HasPlanarDensityBoundary
          (planarDensitySplice {x | t < ξ x}
            (measurableSet_lt measurable_const ξ.continuous.measurable) u v) W ∧
        W.variation.real univ ≤
          U.variation.real {x | ξ x ≤ t} + V.variation.real {x | t < ξ x} + 2 * M * ‖ξ‖ * B := by
  let k (n : ℕ) : ℝ := (n : ℝ) + 1
  have hk (n : ℕ) : 0 < k n := by dsimp [k]; positivity
  let r (n : ℕ) := (k n)⁻¹
  obtain ⟨t, ht, htN, herr⟩ :=
    exists_frequently_small_planar_cut_error ξ u v hB hMismatch hN r (fun n => inv_pos.mpr (hk n))
  let S := {x : Plane | t < ξ x}
  have hS : MeasurableSet S := measurableSet_lt measurable_const ξ.continuous.measurable
  let χ := halfspaceTransition ξ t
  have hRange (n : ℕ) (x : Plane) : χ n x ∈ Icc (0 : ℝ) 1 :=
    ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩
  have hDeriv (n : ℕ) : ∃ C : ℝ, ∀ x, ‖fderiv ℝ (χ n) x‖ ≤ C := by
    refine ⟨k n * M * ‖ξ‖, fun x => ?_⟩
    change ‖fderiv ℝ (halfspaceTransition ξ t n) x‖ ≤ _
    rw [fderiv_halfspaceTransition, norm_smul, Real.norm_eq_abs, abs_mul, abs_of_pos (hk n)]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hD _) (hk n).le) (norm_nonneg _)
  have hErr : ∃ᶠ n in atTop,
      (∫ x, |v x - u x| * ‖fderiv ℝ (χ n) x‖) ≤ M * ‖ξ‖ * B := by
    refine herr.mono fun n hn => ?_
    have hA : 0 ≤ k n * M * ‖ξ‖ := mul_nonneg (mul_nonneg (hk n).le hM) (norm_nonneg _)
    calc
      _ ≤ (k n * M * ‖ξ‖) * ∫ x in ξ ⁻¹' Icc t (t + r n), |v x - u x| :=
        halfspaceTransition_error_bound ξ t u v hD n
      _ ≤ (k n * M * ‖ξ‖) * (B * r n) := mul_le_mul_of_nonneg_left hn.le hA
      _ = M * ‖ξ‖ * B := by
        calc
          _ = (k n * (k n)⁻¹) * (M * ‖ξ‖ * B) := by dsimp [r]; ring
          _ = _ := by rw [mul_inv_cancel₀ (hk n).ne', one_mul]
  obtain ⟨W, hWfin, hW, hMass⟩ :=
    exists_planarDensitySplice_boundary_mass_le u v U V hU hV S hS χ (contDiff_halfspaceTransition ξ t)
      hRange hDeriv (tendsto_halfspaceTransition ξ t) hErr
  refine ⟨t, ht, htN, W, hWfin, hW, ?_⟩
  have hComp : Sᶜ = {x | ξ x ≤ t} := by ext x; simp [S]
  rw [← hComp]
  linarith only [hMass, show 2 * (M * ‖ξ‖ * B) = 2 * M * ‖ξ‖ * B by ring]

end MinMax.FlatTorus
