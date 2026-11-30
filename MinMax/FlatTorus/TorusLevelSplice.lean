import MinMax.FlatTorus.PlanarMirrorCutoff
import MinMax.FlatTorus.StripAveraging
import MinMax.FlatTorus.TorusSpliceCutoffs

/-!
# Splicing across a level of a smooth periodic function

The cut lies in a prescribed interval. Its perimeter cost is bounded
by the original variation on the two regions and by the integral
mismatch divided by the width of the available interval.
-/

namespace MinMax.FlatTorus

open Filter MeasureTheory Set
open scoped ENNReal Topology

variable {basis : LatticeBasis}

private noncomputable def torusLevelTransition (ψ : C(Torus basis, ℝ)) (t : ℝ) (n : ℕ) : C(Torus basis, ℝ) :=
  ⟨fun x => Real.smoothTransition (((n : ℝ) + 1) * (ψ x - t)),
    Real.smoothTransition.continuous.comp
      (continuous_const.mul (ψ.continuous.sub continuous_const))⟩

private theorem torusLevelTransition_differentiable (ψ : C(Torus basis, ℝ))
    (hψ : ψ ∈ differentiableTestAlgebra basis) (t : ℝ) (n : ℕ) :
    torusLevelTransition ψ t n ∈ differentiableTestAlgebra basis := by
  change ContDiff ℝ 1 (fun p : Plane => Real.smoothTransition (((n : ℝ) + 1) * (ψ (p : Torus basis) - t)))
  exact Real.smoothTransition.contDiff.comp (contDiff_const.mul
    ((show ContDiff ℝ 1 (fun p : Plane => ψ (p : Torus basis)) from hψ).sub contDiff_const))

private theorem testDerivative_torusLevelTransition (ψ : C(Torus basis, ℝ))
    (hψ : ψ ∈ differentiableTestAlgebra basis) (t : ℝ) (n : ℕ) (x : Torus basis) :
    testDerivative (torusLevelTransition ψ t n) x =
      (((n : ℝ) + 1) * deriv Real.smoothTransition (((n : ℝ) + 1) * (ψ x - t))) • testDerivative ψ x := by
  obtain ⟨p, rfl⟩ := QuotientAddGroup.mk_surjective x
  let k : ℝ := (n : ℝ) + 1
  have hb := hasFDerivAt_testDerivative (show ContDiff ℝ 1 (fun p : Plane => ψ (p : Torus basis)) from hψ) p
  have h : HasFDerivAt (fun q : Plane => k * (ψ (q : Torus basis) - t))
      (k • testDerivative ψ (p : Torus basis)) p := (hb.sub_const t).const_smul k
  have hs := ((Real.smoothTransition.contDiff (n := 1)).differentiable one_ne_zero
    (k * (ψ (p : Torus basis) - t))).hasDerivAt
  rw [testDerivative_coe]
  exact (hs.comp_hasFDerivAt p h).fderiv.trans (by rw [smul_smul, mul_comm])

private theorem tendsto_torusLevelTransition (ψ : C(Torus basis, ℝ)) (t : ℝ) (x : Torus basis) :
    Tendsto (fun n => torusLevelTransition ψ t n x) atTop
      (𝓝 (({y : Torus basis | t < ψ y}).indicator (fun _ => (1 : ℝ)) x)) := by
  by_cases hx : t < ψ x
  · rw [indicator_of_mem (show x ∈ {y : Torus basis | t < ψ y} from hx)]
    have hLarge : ∀ᶠ n : ℕ in atTop, 1 / (ψ x - t) < (n : ℝ) :=
      tendsto_natCast_atTop_atTop.eventually (eventually_gt_atTop _)
    apply tendsto_const_nhds.congr'
    filter_upwards [hLarge] with n hn
    have h := (div_lt_iff₀ (sub_pos.mpr hx)).mp hn
    exact (Real.smoothTransition.one_of_one_le (by nlinarith [sub_pos.mpr hx])).symm
  · rw [indicator_of_notMem (show x ∉ {y : Torus basis | t < ψ y} from hx)]
    convert (tendsto_const_nhds (x := (0 : ℝ))) using 1
    funext n
    exact Real.smoothTransition.zero_of_nonpos
      (mul_nonpos_of_nonneg_of_nonpos (by positivity) (sub_nonpos.mpr (le_of_not_gt hx)))

private theorem integral_torusLevelTransition_error_le (ψ : C(Torus basis, ℝ))
    (hψ : ψ ∈ differentiableTestAlgebra basis) (t : ℝ)
    (w : Torus basis → ℝ) (hw : Integrable w (latticeArea basis)) (hw₀ : ∀ x, 0 ≤ w x) {M L : ℝ}
    (hD : ∀ y, |deriv Real.smoothTransition y| ≤ M) (hL : ∀ x, ‖testDerivative ψ x‖ ≤ L) (n : ℕ) :
    (∫ x, w x * ‖testDerivative (torusLevelTransition ψ t n) x‖ ∂latticeArea basis) ≤
      (((n : ℝ) + 1) * M * L) *
        ∫ x in ψ ⁻¹' Icc t (t + ((n : ℝ) + 1)⁻¹), w x ∂latticeArea basis := by
  let μ := latticeArea basis
  let k : ℝ := (n : ℝ) + 1
  have hk : 0 < k := by dsimp [k]; positivity
  have hM : 0 ≤ M := (abs_nonneg _).trans (hD 0)
  let A := k * M * L
  let S := ψ ⁻¹' Icc t (t + k⁻¹)
  have hS : MeasurableSet S := measurableSet_Icc.preimage ψ.continuous.measurable
  have hGrad (x : Torus basis) : ‖testDerivative (torusLevelTransition ψ t n) x‖ ≤ A := by
    rw [testDerivative_torusLevelTransition ψ hψ, norm_smul, Real.norm_eq_abs, abs_mul, abs_of_pos hk]
    exact mul_le_mul (mul_le_mul_of_nonneg_left (hD _) hk.le) (hL x) (norm_nonneg _) (mul_nonneg hk.le hM)
  have hOff (x : Torus basis) (hx : x ∉ S) : testDerivative (torusLevelTransition ψ t n) x = 0 := by
    rw [testDerivative_torusLevelTransition ψ hψ]
    have hx' : k * (ψ x - t) ∉ Icc (0 : ℝ) 1 := by
      rintro ⟨h₀, h₁⟩
      apply hx
      change ψ x ∈ Icc t (t + k⁻¹)
      refine ⟨sub_nonneg.mp (nonneg_of_mul_nonneg_left (by simpa only [mul_comm] using h₀) hk), ?_⟩
      have he := (le_div_iff₀ hk).mpr (by rwa [mul_comm] : (ψ x - t) * k ≤ 1)
      rw [one_div] at he
      linarith
    rw [smoothTransition_deriv_eq_zero_of_outside hx', mul_zero, zero_smul]
  let K : C(Torus basis, ℝ) :=
    ⟨fun x => ‖testDerivative (torusLevelTransition ψ t n) x‖,
      (continuous_testDerivative (show ContDiff ℝ 1
        (fun p : Plane => torusLevelTransition ψ t n (p : Torus basis)) from
          torusLevelTransition_differentiable ψ hψ t n)).norm⟩
  change (∫ x, w x * K x ∂μ) ≤ A * ∫ x in S, w x ∂μ
  rw [← integral_const_mul, ← integral_indicator hS]
  apply integral_mono_ae (integral_mul_continuousMap_integrable hw K) ((hw.const_mul A).indicator hS)
  filter_upwards with x
  by_cases hx : x ∈ S
  · rw [indicator_of_mem hx, mul_comm A]
    exact mul_le_mul_of_nonneg_left (hGrad x) (hw₀ x)
  · simp [indicator_of_notMem hx, K, hOff x hx]

/-- A smooth periodic function admits a cut in the prescribed interval
whose cutoff sequence has controlled weighted-gradient cost. -/
theorem exists_torusSpliceCutoffs_level
    (ψ : C(Torus basis, ℝ)) (hψ : ψ ∈ differentiableTestAlgebra basis)
    (w : Torus basis → ℝ) (hw : Integrable w (latticeArea basis)) (hw₀ : ∀ x, 0 ≤ w x)
    {a b B L M : ℝ} (hB : 0 < B) (hL₀ : 0 ≤ L)
    (hL : ∀ x, ‖testDerivative ψ x‖ ≤ L) (hD : ∀ y, |deriv Real.smoothTransition y| ≤ M)
    (hMismatch : (∫ x, w x ∂latticeArea basis) < B * (b - a))
    {N : Set ℝ} (hN : volume N = 0) :
    ∃ t ∈ Icc a b, t ∉ N ∧ HasTorusSpliceCutoffs w {x | t < ψ x} (M * L * B) := by
  let k (n : ℕ) : ℝ := (n : ℝ) + 1
  have hk (n : ℕ) : 0 < k n := by dsimp [k]; positivity
  have hM : 0 ≤ M := (abs_nonneg _).trans (hD 0)
  let r (n : ℕ) := (k n)⁻¹
  obtain ⟨t, ht, htN, herr⟩ := exists_cut_frequently_setIntegral_lt ψ ψ.continuous.measurable
    w hw hw₀ hB hMismatch hN r (fun n => inv_pos.mpr (hk n))
  let χ := torusLevelTransition ψ t
  have hRange (n : ℕ) (x : Torus basis) : χ n x ∈ Icc (0 : ℝ) 1 :=
    ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩
  have hErr : ∃ᶠ n in atTop,
      (∫ x, w x * ‖testDerivative (χ n) x‖ ∂latticeArea basis) ≤ M * L * B := by
    refine herr.mono fun n hn => ?_
    have hA : 0 ≤ k n * M * L := mul_nonneg (mul_nonneg (hk n).le hM) hL₀
    calc
      _ ≤ (k n * M * L) * ∫ x in ψ ⁻¹' Icc t (t + r n), w x ∂latticeArea basis :=
        integral_torusLevelTransition_error_le ψ hψ t w hw hw₀ hD hL n
      _ ≤ (k n * M * L) * (B * r n) := mul_le_mul_of_nonneg_left hn.le hA
      _ = M * L * B := by
        calc
          _ = (k n * (k n)⁻¹) * (M * L * B) := by dsimp [r]; ring
          _ = _ := by rw [mul_inv_cancel₀ (hk n).ne', one_mul]
  obtain ⟨k', hk'Lim, hk'⟩ := exists_seq_forall_of_frequently hErr
  exact ⟨t, ht, htN, χ ∘ k', fun j => torusLevelTransition_differentiable ψ hψ t (k' j),
    fun j => hRange (k' j), fun x => (tendsto_torusLevelTransition ψ t x).comp hk'Lim, hk'⟩

/-- A smooth periodic function admits a level in any interval with
controlled splice perimeter. The cut can avoid any prescribed null set. -/
theorem exists_torusAreaDensityPerimeter_levelSplice_le
    (ψ : C(Torus basis, ℝ)) (hψ : ψ ∈ differentiableTestAlgebra basis)
    (u v : Lp ℝ 1 (latticeArea basis)) (U V : VectorMeasure (Torus basis) Plane)
    [IsFiniteMeasure U.variation] [IsFiniteMeasure V.variation]
    (hU : ∀ ω : SmoothTorusOneForm basis, areaDensityBoundary ω.val ω.property u =
      vectorMeasureOneFormEval U ω.val)
    (hV : ∀ ω : SmoothTorusOneForm basis, areaDensityBoundary ω.val ω.property v =
      vectorMeasureOneFormEval V ω.val)
    {a b B L M : ℝ} (hB : 0 < B) (hL₀ : 0 ≤ L)
    (hL : ∀ x, ‖testDerivative ψ x‖ ≤ L) (hD : ∀ y, |deriv Real.smoothTransition y| ≤ M)
    (hMismatch : (∫ x, |v x - u x| ∂latticeArea basis) < B * (b - a))
    {N : Set ℝ} (hN : volume N = 0) :
    ∃ t ∈ Icc a b, t ∉ N ∧
      torusAreaDensityPerimeter
        (densitySplice {x | t < ψ x} (measurableSet_lt measurable_const ψ.continuous.measurable) u v) ≤
        ENNReal.ofReal (U.variation.real {x | ψ x ≤ t} + V.variation.real {x | t < ψ x} + 2 * M * L * B) := by
  obtain ⟨t, ht, htN, hCut⟩ := exists_torusSpliceCutoffs_level ψ hψ
    (fun x => |v x - u x|) ((L1.integrable_coeFn v).sub (L1.integrable_coeFn u)).abs
    (fun _ => abs_nonneg _) hB hL₀ hL hD hMismatch hN
  let S := {x : Torus basis | t < ψ x}
  have hS : MeasurableSet S := measurableSet_lt measurable_const ψ.continuous.measurable
  have h := hCut.perimeter_le u v U V hU hV hS
  refine ⟨t, ht, htN, ?_⟩
  have hComp : Sᶜ = {x | ψ x ≤ t} := by ext x; simp [S]
  rwa [hComp, show 2 * (M * L * B) = 2 * M * L * B by ring] at h

end MinMax.FlatTorus
