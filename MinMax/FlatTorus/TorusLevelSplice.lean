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

private theorem norm_covector_le_two_coordinate_norms (a : Plane →L[ℝ] ℝ) :
    ‖a‖ ≤ ‖a (coordinateVector 0)‖ + ‖a (coordinateVector 1)‖ := by
  apply ContinuousLinearMap.opNorm_le_bound _ (add_nonneg (norm_nonneg _) (norm_nonneg _))
  intro p
  rw [oneForm_apply_eq_coordinate_sum, add_mul]
  apply (norm_add_le _ _).trans
  simp only [norm_mul]
  refine add_le_add (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
    (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
  all_goals exact PiLp.norm_apply_le p _

private noncomputable def levelNormalOneForm (ψ : C(Torus basis, ℝ))
    (hψ : ContDiff ℝ 2 (fun p : Plane => ψ (p : Torus basis))) : SmoothTorusOneForm basis := by
  let e₀ : Plane →L[ℝ] ℝ := PiLp.proj 2 (fun _ : Fin 2 => ℝ) 0
  let e₁ : Plane →L[ℝ] ℝ := PiLp.proj 2 (fun _ : Fin 2 => ℝ) 1
  have hSmooth : ContDiff ℝ 1 (fun p : Plane => ψ (p : Torus basis)) :=
    hψ.of_le (by norm_num)
  have h := continuous_testDerivative hSmooth
  refine ⟨⟨fun x => testDerivative ψ x (coordinateVector 0) • e₁ -
      testDerivative ψ x (coordinateVector 1) • e₀, ?_⟩, ?_⟩
  · exact ((h.clm_apply continuous_const).smul continuous_const).sub
      ((h.clm_apply continuous_const).smul continuous_const)
  · change ContDiff ℝ 1 (fun p : Plane => testDerivative ψ (p : Torus basis) (coordinateVector 0) • e₁ -
      testDerivative ψ (p : Torus basis) (coordinateVector 1) • e₀)
    simp only [testDerivative_coe]
    have hD : ContDiff ℝ 1 (fderiv ℝ (fun p : Plane => ψ (p : Torus basis))) :=
      hψ.fderiv_right (by norm_num)
    exact ((hD.clm_apply contDiff_const).smul contDiff_const).sub
      ((hD.clm_apply contDiff_const).smul contDiff_const)

private theorem levelNormalOneForm_coordinates (ψ : C(Torus basis, ℝ))
    (hψ : ContDiff ℝ 2 (fun p : Plane => ψ (p : Torus basis))) (x : Torus basis) :
    (levelNormalOneForm ψ hψ).val x (coordinateVector 0) = -testDerivative ψ x (coordinateVector 1) ∧
    (levelNormalOneForm ψ hψ).val x (coordinateVector 1) = testDerivative ψ x (coordinateVector 0) := by
  constructor <;> simp [levelNormalOneForm, PiLp.proj_apply, coordinateVector]

/-- A fixed smooth level with derivative bounded away from zero in a collar
has cutoff costs bounded linearly by the mass and L¹ norm of the density.
The constants depend on the cut and apply to every nonnegative density. -/
theorem exists_torusSpliceCutoffs_fixed_level
    (ψ : C(Torus basis, ℝ)) (hψ : ContDiff ℝ 2 (fun p : Plane => ψ (p : Torus basis)))
    {t δ κ : ℝ} (hδ : 0 < δ) (hκ : 0 < κ)
    (hLower : ∀ x, ψ x ∈ Icc t (t + δ) → κ ≤ ‖testDerivative ψ x‖) :
    ∃ A B : ℝ, 0 ≤ A ∧ 0 ≤ B ∧
      ∀ (u : Lp ℝ 1 (latticeArea basis)), (∀ᵐ x ∂latticeArea basis, 0 ≤ u x) →
        ∀ (U : VectorMeasure (Torus basis) Plane) [IsFiniteMeasure U.variation],
          (∀ ω : SmoothTorusOneForm basis, areaDensityBoundary ω.val ω.property u =
            vectorMeasureOneFormEval U ω.val) →
          HasTorusSpliceCutoffs u {x | t < ψ x} (A * U.variation.real univ + B * ‖u‖) := by
  let η := levelNormalOneForm ψ hψ
  let D : C(Torus basis, ℝ) := ⟨exteriorDerivativeCoefficient η.val,
    LatticePolygon.continuous_exteriorDerivativeCoefficient η.val η.property⟩
  let K : ℝ := 2 / κ
  have hK : 0 ≤ K := div_nonneg (by norm_num) hκ.le
  refine ⟨K * ‖η.val‖, K * ‖D‖, mul_nonneg hK (norm_nonneg η.val),
    mul_nonneg hK (norm_nonneg D), ?_⟩
  intro u hu U hUf hU
  have hSmooth : ψ ∈ differentiableTestAlgebra basis := by
    change ContDiff ℝ 1 (fun p : Plane => ψ (p : Torus basis))
    exact hψ.of_le (by norm_num)
  let χ := torusLevelTransition ψ t
  have hRange (n : ℕ) (x : Torus basis) : χ n x ∈ Icc (0 : ℝ) 1 :=
    ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩
  have hLarge : ∀ᶠ n : ℕ in atTop, δ⁻¹ ≤ (n : ℝ) :=
    tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop _)
  have hBound : ∀ᶠ n in atTop,
      (∫ x, u x * ‖testDerivative (χ n) x‖ ∂latticeArea basis) ≤
        K * ‖η.val‖ * U.variation.real univ + K * ‖D‖ * ‖u‖ := by
    filter_upwards [hLarge] with n hn
    rw [mul_assoc K, mul_assoc K, ← mul_add]
    refine integral_mul_cutoffGradient_le_of_wedge u hu U hU (χ n)
      (torusLevelTransition_differentiable ψ hSmooth t n) ?_ η hK ?_ ?_
    · exact fun x => by rw [Real.norm_of_nonneg (hRange n x).1]; exact (hRange n x).2
    · intro x
      change |D x| ≤ ‖D‖
      simpa only [Real.norm_eq_abs] using D.norm_coe_le_norm x
    · intro x
      let k : ℝ := (n : ℝ) + 1
      have hk : 0 < k := by dsimp [k]; positivity
      let s : ℝ := k * (ψ x - t)
      let d : ℝ := k * deriv Real.smoothTransition s
      let a := testDerivative ψ x
      have hd : 0 ≤ d := mul_nonneg hk.le Real.smoothTransition.monotone.deriv_nonneg
      have hDerivative : testDerivative (χ n) x = d • a :=
        testDerivative_torusLevelTransition ψ hSmooth t n x
      rw [hDerivative]
      by_cases hs : s ∈ Icc (0 : ℝ) 1
      · have hδ' : 1 ≤ k * δ := by
          have he := mul_le_mul_of_nonneg_right hn hδ.le
          rw [inv_mul_cancel₀ hδ.ne'] at he
          dsimp [k]
          nlinarith only [he, hδ]
        have hx : ψ x ∈ Icc t (t + δ) := by
          refine ⟨sub_nonneg.mp ((mul_nonneg_iff_of_pos_left hk).mp hs.1), ?_⟩
          have h := (mul_le_mul_iff_of_pos_left hk).mp (hs.2.trans hδ')
          linarith only [h]
        have hNorm : ‖a‖ ≤ K * (a (coordinateVector 0) ^ 2 + a (coordinateVector 1) ^ 2) := by
          have hh := norm_covector_le_two_coordinate_norms a
          have hh' := mul_self_le_mul_self (norm_nonneg a) hh
          have hh₁ := mul_le_mul_of_nonneg_right (hLower x hx) (norm_nonneg a)
          have hh₂ := sq_nonneg (‖a (coordinateVector 0)‖ - ‖a (coordinateVector 1)‖)
          have hSquare (r : ℝ) : ‖r‖ ^ 2 = r ^ 2 := by rw [Real.norm_eq_abs, sq_abs]
          have hSq : ‖a‖ ^ 2 ≤ 2 * (a (coordinateVector 0) ^ 2 + a (coordinateVector 1) ^ 2) := by
            nlinarith only [hh', hh₂, hSquare (a (coordinateVector 0)),
              hSquare (a (coordinateVector 1))]
          rw [show K * (a (coordinateVector 0) ^ 2 + a (coordinateVector 1) ^ 2) =
            (2 * (a (coordinateVector 0) ^ 2 + a (coordinateVector 1) ^ 2)) / κ by
              dsimp [K]; ring]
          exact (le_div_iff₀ hκ).mpr (by linarith only [hh₁, hSq])
        obtain ⟨hη₀, hη₁⟩ := levelNormalOneForm_coordinates ψ hψ x
        change η.val x (coordinateVector 0) = -a (coordinateVector 1) at hη₀
        change η.val x (coordinateVector 1) = a (coordinateVector 0) at hη₁
        rw [norm_smul, Real.norm_of_nonneg hd, smul_apply, smul_apply, hη₀, hη₁]
        calc
          _ ≤ d * (K * (a (coordinateVector 0) ^ 2 + a (coordinateVector 1) ^ 2)) :=
            mul_le_mul_of_nonneg_left hNorm hd
          _ = _ := by simp only [smul_eq_mul]; ring
      · have hZero : d = 0 := by
          dsimp [d]
          rw [smoothTransition_deriv_eq_zero_of_outside hs, mul_zero]
        simp [hZero]
  obtain ⟨k, hkLim, hk⟩ := exists_seq_forall_of_frequently hBound.frequently
  exact ⟨χ ∘ k, fun n => torusLevelTransition_differentiable ψ hSmooth t (k n),
    fun n => hRange (k n), fun x => (tendsto_torusLevelTransition ψ t x).comp hkLim, hk⟩

/-- At a regular level of a smooth periodic function, compactness supplies
a collar with a uniform derivative bound. The same cut works for every
nonnegative finite-perimeter density. -/
theorem exists_torusSpliceCutoffs_regular_level
    (ψ : C(Torus basis, ℝ)) (hψ : ContDiff ℝ 2 (fun p : Plane => ψ (p : Torus basis)))
    (t : ℝ) (hRegular : ∀ x, ψ x = t → testDerivative ψ x ≠ 0) :
    ∃ A B : ℝ, 0 ≤ A ∧ 0 ≤ B ∧
      ∀ (u : Lp ℝ 1 (latticeArea basis)), (∀ᵐ x ∂latticeArea basis, 0 ≤ u x) →
        ∀ (U : VectorMeasure (Torus basis) Plane) [IsFiniteMeasure U.variation],
          (∀ ω : SmoothTorusOneForm basis, areaDensityBoundary ω.val ω.property u =
            vectorMeasureOneFormEval U ω.val) →
          HasTorusSpliceCutoffs u {x | t < ψ x} (A * U.variation.real univ + B * ‖u‖) := by
  let q (x : Torus basis) := max |ψ x - t| ‖testDerivative ψ x‖
  have hSmooth : ContDiff ℝ 1 (fun p : Plane => ψ (p : Torus basis)) :=
    hψ.of_le (by norm_num)
  have hCont : Continuous q :=
    (ψ.continuous.sub continuous_const).abs.max (continuous_testDerivative hSmooth).norm
  have hPos (x : Torus basis) : 0 < q x := by
    by_cases hx : ψ x = t
    · exact (norm_pos_iff.mpr (hRegular x hx)).trans_le (le_max_right _ _)
    · exact (abs_pos.mpr (sub_ne_zero.mpr hx)).trans_le (le_max_left _ _)
  obtain ⟨x₀, -, hMin⟩ := isCompact_univ.exists_isMinOn
    (univ_nonempty : (univ : Set (Torus basis)).Nonempty) hCont.continuousOn
  have hHalf : 0 < q x₀ / 2 := half_pos (hPos x₀)
  apply exists_torusSpliceCutoffs_fixed_level ψ hψ hHalf (hPos x₀)
  intro x hx
  have hAbs : |ψ x - t| < q x₀ := by
    rw [abs_of_nonneg (sub_nonneg.mpr hx.1)]
    linarith only [hx.2, hPos x₀]
  have h := hMin (mem_univ x)
  exact le_of_not_gt fun hLt => (not_lt_of_ge h) (max_lt hAbs hLt)

/-- Restriction to the superlevel set of a fixed regular cut preserves finite
perimeter. The interior variation enters with coefficient one, and the
interface cost is bounded by the original variation and the L¹ norm. -/
theorem exists_torusAreaDensityPerimeter_regular_levelRestriction_le
    (ψ : C(Torus basis, ℝ)) (hψ : ContDiff ℝ 2 (fun p : Plane => ψ (p : Torus basis)))
    (t : ℝ) (hRegular : ∀ x, ψ x = t → testDerivative ψ x ≠ 0)
    (hS : MeasurableSet {x : Torus basis | t < ψ x}) :
    ∃ A B : ℝ, 0 ≤ A ∧ 0 ≤ B ∧
      ∀ (u : Lp ℝ 1 (latticeArea basis)), (∀ᵐ x ∂latticeArea basis, 0 ≤ u x) →
        ∀ (U : VectorMeasure (Torus basis) Plane) [IsFiniteMeasure U.variation],
          (∀ ω : SmoothTorusOneForm basis, areaDensityBoundary ω.val ω.property u =
            vectorMeasureOneFormEval U ω.val) →
          torusAreaDensityPerimeter (densitySplice {x | t < ψ x} hS 0 u) ≤
            ENNReal.ofReal (U.variation.real {x | t < ψ x} +
              (A * U.variation.real univ + B * ‖u‖)) := by
  obtain ⟨A, B, hA, hB, hCut⟩ := exists_torusSpliceCutoffs_regular_level ψ hψ t hRegular
  refine ⟨2 * A, 2 * B, mul_nonneg two_pos.le hA, mul_nonneg two_pos.le hB, ?_⟩
  intro u hu U hUf hU
  let μ := latticeArea basis
  let S : Set (Torus basis) := {x | t < ψ x}
  let Z : VectorMeasure (Torus basis) Plane := 0
  let : IsFiniteMeasure Z.variation := by
    change IsFiniteMeasure (0 : VectorMeasure (Torus basis) Plane).variation
    rw [VectorMeasure.variation_zero]
    infer_instance
  have hZ (ω : SmoothTorusOneForm basis) :
      areaDensityBoundary ω.val ω.property (0 : Lp ℝ 1 μ) =
        vectorMeasureOneFormEval Z ω.val := by
    simp [Z, vectorMeasureOneFormEval_zero]
  have hEq : (fun x => |u x - (0 : Lp ℝ 1 μ) x|) =ᵐ[μ] u := by
    filter_upwards [Lp.coeFn_zero (E := ℝ) (p := 1) (μ := μ), hu] with x hx hux
    change (0 : Lp ℝ 1 μ) x = (0 : ℝ) at hx
    rw [hx, sub_zero, abs_of_nonneg hux]
  obtain ⟨χ, hχ, hRange, hLim, hCosts⟩ := hCut u hu U hU
  have hCut' : HasTorusSpliceCutoffs (fun x => |u x - (0 : Lp ℝ 1 μ) x|) S
      (A * U.variation.real univ + B * ‖u‖) := by
    refine ⟨χ, hχ, hRange, hLim, fun n => ?_⟩
    exact (integral_congr_ae (hEq.mono fun x hx => by simp only [hx])).trans_le (hCosts n)
  have h := hCut'.perimeter_le 0 u Z U hZ hU hS
  change torusAreaDensityPerimeter (densitySplice S hS 0 u) ≤ _
  refine h.trans ?_
  apply ENNReal.ofReal_le_ofReal
  have hZero : Z.variation.real Sᶜ = 0 := by simp [Z, VectorMeasure.variation_zero, Measure.real_def]
  rw [hZero, zero_add]
  ring_nf
  exact le_rfl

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
