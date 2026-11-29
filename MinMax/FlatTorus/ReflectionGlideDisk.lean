import MinMax.FlatTorus.RectangularReflectionGlideQuotient
import Mathlib.Analysis.SpecialFunctions.Complex.Circle

/-!
# The disk underlying the reflection--glide quotient

The residual involution on the checked reflection--glide annulus is converted
to reciprocal inversion on the complex annulus of radii `1 / 2` and `2`.
The Joukowski map has exactly the reciprocal pairs as fibers; its image is a
filled ellipse, hence a closed disk.
-/

namespace MinMax.FlatTorus

open Function Metric Set Topology
open scoped ComplexConjugate

noncomputable section

private instance : Fact (0 < (1 : ℝ)) := ⟨one_pos⟩

/-- The reciprocal-symmetric radius used to identify the reflection--glide
annulus with the complex annulus of radii `1 / 2` and `2`. -/
def reflectionGlideRadius (s : Icc (0 : ℝ) (1 / 2)) : ℝ :=
  (1 + 2 * s.val) / (2 - 2 * s.val)

theorem reflectionGlideRadius_pos (s : Icc (0 : ℝ) (1 / 2)) :
    0 < reflectionGlideRadius s := by
  apply div_pos
  · linarith [s.property.1]
  · linarith [s.property.2]

theorem reflectionGlideRadius_mem (s : Icc (0 : ℝ) (1 / 2)) :
    reflectionGlideRadius s ∈ Icc (1 / 2 : ℝ) 2 := by
  have hd : 0 < 2 - 2 * s.val := by linarith [s.property.2]
  constructor
  · change (1 / 2 : ℝ) ≤ (1 + 2 * s.val) / (2 - 2 * s.val)
    rw [le_div_iff₀ hd]
    linarith [s.property.1]
  · change (1 + 2 * s.val) / (2 - 2 * s.val) ≤ (2 : ℝ)
    rw [div_le_iff₀ hd]
    linarith [s.property.2]

theorem reflectionGlideRadius_surjective :
    Surjective (fun s : Icc (0 : ℝ) (1 / 2) =>
      (⟨reflectionGlideRadius s, reflectionGlideRadius_mem s⟩ : Icc (1 / 2 : ℝ) 2)) := by
  rintro ⟨r, hr⟩
  let s : ℝ := (2 * r - 1) / (2 * r + 2)
  have hd : 0 < 2 * r + 2 := by linarith [hr.1]
  have hs : s ∈ Icc (0 : ℝ) (1 / 2) := by
    constructor
    · dsimp [s]
      exact div_nonneg (by linarith [hr.1]) hd.le
    · dsimp [s]
      rw [div_le_iff₀ hd]
      norm_num
      linarith [hr.2]
  refine ⟨⟨s, hs⟩, Subtype.ext ?_⟩
  have hsden : 2 - 2 * s ≠ 0 := ne_of_gt (by linarith [hs.2])
  change (1 + 2 * s) / (2 - 2 * s) = r
  apply (div_eq_iff hsden).2
  have hsrel : s * (2 * r + 2) = 2 * r - 1 := by
    dsimp [s]
    exact div_mul_cancel₀ _ (ne_of_gt hd)
  linear_combination hsrel

theorem reflectionGlideRadius_injective : Injective reflectionGlideRadius := by
  intro s t h
  apply Subtype.ext
  have hs : 2 - 2 * s.val ≠ 0 := ne_of_gt (by linarith [s.property.2])
  have ht : 2 - 2 * t.val ≠ 0 := ne_of_gt (by linarith [t.property.2])
  dsimp [reflectionGlideRadius] at h
  have h' := (div_eq_div_iff hs ht).mp h
  ring_nf at h'
  linarith

theorem reflectionGlideRadius_reverse (s : Icc (0 : ℝ) (1 / 2)) :
    reflectionGlideRadius (reverseHalfInterval s) = (reflectionGlideRadius s)⁻¹ := by
  have hs : 1 + 2 * s.val ≠ 0 := ne_of_gt (by linarith [s.property.1])
  have ht : 2 - 2 * s.val ≠ 0 := ne_of_gt (by linarith [s.property.2])
  change (1 + 2 * (1 / 2 - s.val)) / (2 - 2 * (1 / 2 - s.val)) =
    ((1 + 2 * s.val) / (2 - 2 * s.val))⁻¹
  rw [show 1 + 2 * (1 / 2 - s.val) = 2 - 2 * s.val by ring,
    show 2 - 2 * (1 / 2 - s.val) = 1 + 2 * s.val by ring]
  rw [inv_div]

/-- Complex coordinates on the reflection--glide annulus. -/
def reflectionGlideAnnulusComplex (p : ReflectionGlideAnnulus) : ℂ :=
  (reflectionGlideRadius p.1 : ℂ) * (AddCircle.toCircle p.2 : ℂ)

theorem continuous_reflectionGlideAnnulusComplex :
    Continuous reflectionGlideAnnulusComplex := by
  have hval : Continuous (fun p : ReflectionGlideAnnulus => p.1.val) :=
    continuous_subtype_val.comp continuous_fst
  apply Continuous.mul
  · apply Complex.continuous_ofReal.comp
    exact (continuous_const.add (hval.const_mul 2)).div
      (continuous_const.sub (hval.const_mul 2))
      (fun p => ne_of_gt (by linarith [p.1.property.2]))
  · exact continuous_subtype_val.comp (AddCircle.continuous_toCircle.comp continuous_snd)

@[simp] theorem norm_reflectionGlideAnnulusComplex (p : ReflectionGlideAnnulus) :
    ‖reflectionGlideAnnulusComplex p‖ = reflectionGlideRadius p.1 := by
  rw [reflectionGlideAnnulusComplex, norm_mul, Complex.norm_real,
    Real.norm_eq_abs, abs_of_pos (reflectionGlideRadius_pos p.1)]
  simp

theorem reflectionGlideAnnulusComplex_ne_zero (p : ReflectionGlideAnnulus) :
    reflectionGlideAnnulusComplex p ≠ 0 := by
  rw [ne_eq, ← norm_eq_zero, norm_reflectionGlideAnnulusComplex]
  exact ne_of_gt (reflectionGlideRadius_pos p.1)

theorem reflectionGlideAnnulusComplex_involution (p : ReflectionGlideAnnulus) :
    reflectionGlideAnnulusComplex (reflectionGlideAnnulusInvolution p) =
      (reflectionGlideAnnulusComplex p)⁻¹ := by
  change (reflectionGlideRadius (reverseHalfInterval p.1) : ℂ) *
      (AddCircle.toCircle (-p.2) : ℂ) =
    ((reflectionGlideRadius p.1 : ℂ) * (AddCircle.toCircle p.2 : ℂ))⁻¹
  rw [reflectionGlideRadius_reverse, AddCircle.toCircle_neg, mul_inv]
  norm_cast

/-- The Joukowski map `z ↦ z + z⁻¹`. -/
def reflectionGlideJoukowski (z : ℂ) : ℂ := z + z⁻¹

theorem continuous_reflectionGlideJoukowski_on_ne_zero :
    ContinuousOn reflectionGlideJoukowski ({0}ᶜ : Set ℂ) := by
  exact continuousOn_id.add continuousOn_inv₀

theorem reflectionGlideJoukowski_eq_iff {z w : ℂ} (hz : z ≠ 0) (hw : w ≠ 0) :
    reflectionGlideJoukowski z = reflectionGlideJoukowski w ↔
      z = w ∨ z = w⁻¹ := by
  constructor
  · intro h
    have halg : (z - w) * (z * w - 1) =
        z * w * (reflectionGlideJoukowski z - reflectionGlideJoukowski w) := by
      rw [reflectionGlideJoukowski, reflectionGlideJoukowski]
      field_simp [hz, hw]
      all_goals ring
    have hfactor : (z - w) * (z * w - 1) = 0 := by
      rw [halg, h, sub_self, mul_zero]
    rcases mul_eq_zero.mp hfactor with hzw | hprod
    · exact Or.inl (sub_eq_zero.mp hzw)
    · right
      have hmul : z * w = 1 := sub_eq_zero.mp hprod
      calc
        z = z * (w * w⁻¹) := by rw [mul_inv_cancel₀ hw, mul_one]
        _ = (z * w) * w⁻¹ := by ring
        _ = w⁻¹ := by rw [hmul, one_mul]
  · rintro (rfl | rfl)
    · rfl
    · simp [reflectionGlideJoukowski, add_comm]

private theorem complex_inv_coe_circle (c : Circle) :
    (c.val : ℂ)⁻¹ = conj c.val := by
  rw [Complex.inv_def]
  have hc : Complex.normSq c.val = 1 := by
    rw [← Complex.sq_norm]
    simp
  rw [hc]
  simp

theorem reflectionGlideJoukowski_circle_re (R : ℝ) (c : Circle) :
    (reflectionGlideJoukowski ((R : ℂ) * c.val)).re =
      (R + R⁻¹) * c.val.re := by
  rw [reflectionGlideJoukowski, Complex.add_re, mul_inv, complex_inv_coe_circle,
    Complex.mul_re, Complex.mul_re]
  simp [Complex.inv_re, Complex.inv_im]
  ring

theorem reflectionGlideJoukowski_circle_im (R : ℝ) (c : Circle) :
    (reflectionGlideJoukowski ((R : ℂ) * c.val)).im =
      (R - R⁻¹) * c.val.im := by
  rw [reflectionGlideJoukowski, Complex.add_im, mul_inv, complex_inv_coe_circle,
    Complex.mul_im, Complex.mul_im]
  simp [Complex.inv_re, Complex.inv_im]
  ring

private theorem reflectionGlide_radius_axis_bounds {R : ℝ}
    (hR : R ∈ Icc (1 / 2 : ℝ) 2) :
    0 ≤ R + R⁻¹ ∧ R + R⁻¹ ≤ 5 / 2 ∧ |R - R⁻¹| ≤ 3 / 2 := by
  have hpos : 0 < R := lt_of_lt_of_le (by norm_num) hR.1
  have hsum : R + R⁻¹ ≤ 5 / 2 := by
    rw [inv_eq_one_div,
      show R + 1 / R = (R ^ 2 + 1) / R by
        field_simp [ne_of_gt hpos],
      div_le_iff₀ hpos]
    have hfac : (2 * R - 1) * (R - 2) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (by linarith [hR.1]) (by linarith [hR.2])
    nlinarith
  have hdiffUpper : R - R⁻¹ ≤ 3 / 2 := by
    rw [inv_eq_one_div,
      show R - 1 / R = (R ^ 2 - 1) / R by
        field_simp [ne_of_gt hpos],
      div_le_iff₀ hpos]
    have hfac : (2 * R + 1) * (R - 2) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (by linarith [hpos]) (by linarith [hR.2])
    nlinarith
  have hdiffLower : -(3 / 2 : ℝ) ≤ R - R⁻¹ := by
    rw [inv_eq_one_div,
      show R - 1 / R = (R ^ 2 - 1) / R by
        field_simp [ne_of_gt hpos],
      le_div_iff₀ hpos]
    have hfac : (2 * R - 1) * (R + 2) ≥ 0 :=
      mul_nonneg (by linarith [hR.1]) (by linarith [hpos])
    nlinarith
  exact ⟨by positivity, hsum, (abs_le).2 ⟨hdiffLower, hdiffUpper⟩⟩

/-- The annulus orbit map obtained from the Joukowski map. -/
def reflectionGlideDiskFold (p : ReflectionGlideAnnulus) : ℂ :=
  reflectionGlideJoukowski (reflectionGlideAnnulusComplex p)

theorem continuous_reflectionGlideDiskFold : Continuous reflectionGlideDiskFold := by
  apply ContinuousOn.comp_continuous
    continuous_reflectionGlideJoukowski_on_ne_zero
    continuous_reflectionGlideAnnulusComplex
  intro p
  exact reflectionGlideAnnulusComplex_ne_zero p

theorem reflectionGlideDiskFold_eq_iff (p q : ReflectionGlideAnnulus) :
    reflectionGlideDiskFold p = reflectionGlideDiskFold q ↔
      p = q ∨ p = reflectionGlideAnnulusInvolution q := by
  rw [reflectionGlideDiskFold, reflectionGlideDiskFold,
    reflectionGlideJoukowski_eq_iff
      (reflectionGlideAnnulusComplex_ne_zero p)
      (reflectionGlideAnnulusComplex_ne_zero q)]
  constructor
  · rintro (h | h)
    · left
      have hr : reflectionGlideRadius p.1 = reflectionGlideRadius q.1 := by
        rw [← norm_reflectionGlideAnnulusComplex, ← norm_reflectionGlideAnnulusComplex, h]
      have hs : p.1 = q.1 := reflectionGlideRadius_injective hr
      have hc : AddCircle.toCircle p.2 = AddCircle.toCircle q.2 := by
        have hpos : (reflectionGlideRadius q.1 : ℂ) ≠ 0 := by
          exact_mod_cast ne_of_gt (reflectionGlideRadius_pos q.1)
        apply Subtype.ext
        apply mul_left_cancel₀ hpos
        simpa [reflectionGlideAnnulusComplex, hs] using h
      exact Prod.ext hs (AddCircle.injective_toCircle one_ne_zero hc)
    · right
      rw [← reflectionGlideAnnulusComplex_involution q] at h
      have hr : reflectionGlideRadius p.1 =
          reflectionGlideRadius (reverseHalfInterval q.1) := by
        calc
          reflectionGlideRadius p.1 = ‖reflectionGlideAnnulusComplex p‖ :=
            (norm_reflectionGlideAnnulusComplex p).symm
          _ = ‖reflectionGlideAnnulusComplex (reflectionGlideAnnulusInvolution q)‖ :=
            congrArg norm h
          _ = reflectionGlideRadius (reverseHalfInterval q.1) := by
            simp [reflectionGlideAnnulusInvolution]
      have hs : p.1 = reverseHalfInterval q.1 := reflectionGlideRadius_injective hr
      have hc : AddCircle.toCircle p.2 = AddCircle.toCircle (-q.2) := by
        have hpos : (reflectionGlideRadius (reverseHalfInterval q.1) : ℂ) ≠ 0 := by
          exact_mod_cast ne_of_gt (reflectionGlideRadius_pos (reverseHalfInterval q.1))
        apply Subtype.ext
        apply mul_left_cancel₀ hpos
        simpa [reflectionGlideAnnulusComplex, reflectionGlideAnnulusInvolution, hs] using h
      exact Prod.ext hs (AddCircle.injective_toCircle one_ne_zero hc)
  · rintro (rfl | rfl)
    · exact Or.inl rfl
    · exact Or.inr (reflectionGlideAnnulusComplex_involution q)

/-- Affine rescaling of the Joukowski ellipse to the unit disk. -/
def reflectionGlideEllipseRescale (z : ℂ) : ℂ :=
  (2 * z.re / 5 : ℝ) + (2 * z.im / 3 : ℝ) * Complex.I

@[simp] theorem reflectionGlideEllipseRescale_re (z : ℂ) :
    (reflectionGlideEllipseRescale z).re = 2 * z.re / 5 := by
  simp [reflectionGlideEllipseRescale, Complex.add_re, Complex.mul_re]

@[simp] theorem reflectionGlideEllipseRescale_im (z : ℂ) :
    (reflectionGlideEllipseRescale z).im = 2 * z.im / 3 := by
  simp [reflectionGlideEllipseRescale, Complex.add_im, Complex.mul_im]

/-- The inverse affine rescaling from the unit disk to the Joukowski ellipse. -/
def reflectionGlideEllipseUnscale (z : ℂ) : ℂ :=
  (5 * z.re / 2 : ℝ) + (3 * z.im / 2 : ℝ) * Complex.I

theorem reflectionGlideEllipseRescale_unscale (z : ℂ) :
    reflectionGlideEllipseRescale (reflectionGlideEllipseUnscale z) = z := by
  apply Complex.ext
  · simp [reflectionGlideEllipseRescale, reflectionGlideEllipseUnscale,
      Complex.add_re, Complex.mul_re]
    all_goals ring
  · simp [reflectionGlideEllipseRescale, reflectionGlideEllipseUnscale,
      Complex.add_im, Complex.mul_im]
    all_goals ring

theorem reflectionGlideEllipseUnscale_rescale (z : ℂ) :
    reflectionGlideEllipseUnscale (reflectionGlideEllipseRescale z) = z := by
  apply Complex.ext
  · simp [reflectionGlideEllipseRescale, reflectionGlideEllipseUnscale,
      Complex.add_re, Complex.mul_re]
    all_goals ring
  · simp [reflectionGlideEllipseRescale, reflectionGlideEllipseUnscale,
      Complex.add_im, Complex.mul_im]
    all_goals ring

theorem continuous_reflectionGlideEllipseRescale :
    Continuous reflectionGlideEllipseRescale := by
  exact ((Complex.continuous_ofReal.comp
    ((Complex.continuous_re.const_mul 2).div_const 5))).add
      ((Complex.continuous_ofReal.comp
        ((Complex.continuous_im.const_mul 2).div_const 3)).mul_const Complex.I)

theorem continuous_reflectionGlideEllipseUnscale :
    Continuous reflectionGlideEllipseUnscale := by
  exact ((Complex.continuous_ofReal.comp
    ((Complex.continuous_re.const_mul 5).div_const 2))).add
      ((Complex.continuous_ofReal.comp
        ((Complex.continuous_im.const_mul 3).div_const 2)).mul_const Complex.I)

/-- The filled ellipse with semiaxes `5 / 2` and `3 / 2`. -/
def ReflectionGlideEllipse : Set ℂ :=
  {z | ‖reflectionGlideEllipseRescale z‖ ≤ 1}

/-- The Joukowski ellipse is a standard closed disk after affine rescaling. -/
noncomputable def reflectionGlideEllipseHomeomorphDisk :
    ReflectionGlideEllipse ≃ₜ closedBall (0 : ℂ) 1 where
  toFun z := ⟨reflectionGlideEllipseRescale z, by
    rw [mem_closedBall, dist_zero_right]
    exact z.property⟩
  invFun z := ⟨reflectionGlideEllipseUnscale z, by
    change ‖reflectionGlideEllipseRescale (reflectionGlideEllipseUnscale z)‖ ≤ 1
    rw [reflectionGlideEllipseRescale_unscale]
    simpa only [mem_closedBall, dist_zero_right] using z.property⟩
  left_inv z := Subtype.ext (reflectionGlideEllipseUnscale_rescale z)
  right_inv z := Subtype.ext (reflectionGlideEllipseRescale_unscale z)
  continuous_toFun :=
    (continuous_reflectionGlideEllipseRescale.comp continuous_subtype_val).subtype_mk
      (fun z => by
        rw [mem_closedBall, dist_zero_right]
        exact z.property)
  continuous_invFun :=
    (continuous_reflectionGlideEllipseUnscale.comp continuous_subtype_val).subtype_mk
      (fun z => by
        change ‖reflectionGlideEllipseRescale (reflectionGlideEllipseUnscale z)‖ ≤ 1
        rw [reflectionGlideEllipseRescale_unscale]
        simpa only [mem_closedBall, dist_zero_right] using z.property)

private theorem reflectionGlideJoukowski_circle_mem_ellipse {R : ℝ}
    (hR : R ∈ Icc (1 / 2 : ℝ) 2) (c : Circle) :
    reflectionGlideJoukowski ((R : ℂ) * c.val) ∈ ReflectionGlideEllipse := by
  rcases reflectionGlide_radius_axis_bounds hR with ⟨hA0, hA, hB⟩
  have hA' : (2 * (R + R⁻¹) / 5) ^ 2 ≤ 1 := by nlinarith
  have hB' : (2 * (R - R⁻¹) / 3) ^ 2 ≤ 1 := by
    have hsq := (sq_le_sq₀ (abs_nonneg (R - R⁻¹))
      (by norm_num : (0 : ℝ) ≤ 3 / 2)).2 hB
    rw [sq_abs] at hsq
    nlinarith
  have hc : c.val.re ^ 2 + c.val.im ^ 2 = 1 := by
    have hcNormSq : Complex.normSq c.val = 1 := by
      rw [← Complex.sq_norm]
      simp
    simpa [Complex.normSq_apply, pow_two] using hcNormSq
  change ‖reflectionGlideEllipseRescale
    (reflectionGlideJoukowski ((R : ℂ) * c.val))‖ ≤ 1
  apply (sq_le_sq₀ (norm_nonneg _) zero_le_one).mp
  rw [Complex.sq_norm, Complex.normSq_apply,
    reflectionGlideEllipseRescale_re, reflectionGlideEllipseRescale_im]
  rw [reflectionGlideJoukowski_circle_re, reflectionGlideJoukowski_circle_im]
  have hre := mul_le_mul_of_nonneg_right hA' (sq_nonneg c.val.re)
  have him := mul_le_mul_of_nonneg_right hB' (sq_nonneg c.val.im)
  ring_nf at hre him ⊢
  nlinarith

private theorem exists_reflectionGlideJoukowski_circle_of_im_ne_zero
    (w : ℂ) (hw : w ∈ ReflectionGlideEllipse) (hwi : w.im ≠ 0) :
    ∃ R : ℝ, R ∈ Icc (1 : ℝ) 2 ∧ ∃ c : Circle,
      reflectionGlideJoukowski ((R : ℂ) * c.val) = w := by
  let A : ℝ → ℝ := fun R => R + R⁻¹
  let B : ℝ → ℝ := fun R => R - R⁻¹
  let F : ℝ → ℝ := fun R => w.re ^ 2 * (B R) ^ 2 +
    w.im ^ 2 * (A R) ^ 2 - (A R) ^ 2 * (B R) ^ 2
  have hwSq : (2 * w.re / 5) ^ 2 + (2 * w.im / 3) ^ 2 ≤ 1 := by
    have hsq := (sq_le_sq₀ (norm_nonneg (reflectionGlideEllipseRescale w))
      zero_le_one).mpr hw
    rw [Complex.sq_norm, Complex.normSq_apply,
      reflectionGlideEllipseRescale_re, reflectionGlideEllipseRescale_im] at hsq
    simpa [pow_two] using hsq
  have hInv : ContinuousOn (fun R : ℝ => R⁻¹) (Icc (1 : ℝ) 2) :=
    continuousOn_id.inv₀ (fun R hR => by
      simpa only [id_eq] using ne_of_gt (lt_of_lt_of_le zero_lt_one hR.1))
  have hA : ContinuousOn A (Icc (1 : ℝ) 2) := continuousOn_id.add hInv
  have hB : ContinuousOn B (Icc (1 : ℝ) 2) := continuousOn_id.sub hInv
  have hF : ContinuousOn F (Icc (1 : ℝ) 2) :=
    (continuousOn_const.mul (hB.pow 2)).add (continuousOn_const.mul (hA.pow 2)) |>.sub
      ((hA.pow 2).mul (hB.pow 2))
  have hF1 : 0 < F 1 := by
    dsimp [F, A, B]
    norm_num
    positivity
  have hF2 : F 2 ≤ 0 := by
    dsimp [F, A, B]
    norm_num
    nlinarith [hwSq]
  have hzero : (0 : ℝ) ∈ Icc (F 2) (F 1) := ⟨hF2, hF1.le⟩
  obtain ⟨R, hR, hFR⟩ := (intermediate_value_Icc' (by norm_num) hF) hzero
  have hR1 : 1 < R := by
    refine lt_of_le_of_ne hR.1 ?_
    intro hEq
    subst R
    linarith
  have hApos : 0 < A R := by
    dsimp [A]
    positivity
  have hBpos : 0 < B R := by
    dsimp [B]
    rw [sub_pos, inv_eq_one_div, div_lt_iff₀ (lt_trans zero_lt_one hR1)]
    nlinarith
  let c0 : ℂ := ⟨w.re / A R, w.im / B R⟩
  have hcSq : c0.re ^ 2 + c0.im ^ 2 = 1 := by
    have hAne := ne_of_gt hApos
    have hBne := ne_of_gt hBpos
    dsimp [c0]
    dsimp [F] at hFR
    field_simp [hAne, hBne]
    nlinarith [hFR]
  have hcNorm : ‖c0‖ = 1 := by
    apply (sq_eq_sq₀ (norm_nonneg c0) zero_le_one).mp
    rw [Complex.sq_norm, Complex.normSq_apply]
    simpa [pow_two] using hcSq
  let c : Circle := ⟨c0, mem_sphere_zero_iff_norm.mpr hcNorm⟩
  refine ⟨R, hR, c, ?_⟩
  apply Complex.ext
  · rw [reflectionGlideJoukowski_circle_re]
    change A R * (w.re / A R) = w.re
    field_simp [ne_of_gt hApos]
  · rw [reflectionGlideJoukowski_circle_im]
    change B R * (w.im / B R) = w.im
    field_simp [ne_of_gt hBpos]

private theorem exists_reflectionGlideJoukowski_circle_of_im_eq_zero
    (w : ℂ) (hw : w ∈ ReflectionGlideEllipse) (hwi : w.im = 0) :
    ∃ R : ℝ, R ∈ Icc (1 : ℝ) 2 ∧ ∃ c : Circle,
      reflectionGlideJoukowski ((R : ℂ) * c.val) = w := by
  have hwSq : (2 * w.re / 5) ^ 2 + (2 * w.im / 3) ^ 2 ≤ 1 := by
    have hsq := (sq_le_sq₀ (norm_nonneg (reflectionGlideEllipseRescale w))
      zero_le_one).mpr hw
    rw [Complex.sq_norm, Complex.normSq_apply,
      reflectionGlideEllipseRescale_re, reflectionGlideEllipseRescale_im] at hsq
    simpa [pow_two] using hsq
  have hxUpper : |w.re| ≤ 5 / 2 := by
    rw [hwi] at hwSq
    norm_num at hwSq
    have habs : |2 * w.re / 5| = (2 / 5 : ℝ) * |w.re| := by
      rw [abs_div, abs_mul]
      norm_num
      ring
    rw [habs] at hwSq
    nlinarith
  by_cases hxSmall : |w.re| ≤ 2
  · have hxBounds := (abs_le.mp hxSmall)
    have hrad : 0 ≤ 1 - (w.re / 2) ^ 2 := by
      nlinarith [sq_nonneg (w.re + 2), sq_nonneg (w.re - 2)]
    let c₀ : ℂ := ⟨w.re / 2, Real.sqrt (1 - (w.re / 2) ^ 2)⟩
    have hcSq : c₀.re ^ 2 + c₀.im ^ 2 = 1 := by
      dsimp [c₀]
      rw [Real.sq_sqrt hrad]
      ring
    have hcNorm : ‖c₀‖ = 1 := by
      apply (sq_eq_sq₀ (norm_nonneg c₀) zero_le_one).mp
      rw [Complex.sq_norm, Complex.normSq_apply]
      simpa [pow_two] using hcSq
    let c : Circle := ⟨c₀, mem_sphere_zero_iff_norm.mpr hcNorm⟩
    refine ⟨1, by norm_num, c, ?_⟩
    apply Complex.ext
    · rw [reflectionGlideJoukowski_circle_re]
      change (1 + (1 : ℝ)⁻¹) * (w.re / 2) = w.re
      norm_num
      ring
    · rw [reflectionGlideJoukowski_circle_im]
      change (1 - (1 : ℝ)⁻¹) * Real.sqrt (1 - (w.re / 2) ^ 2) = w.im
      simp [hwi]
  · have hxLower : 2 ≤ |w.re| := le_of_lt (lt_of_not_ge hxSmall)
    let A : ℝ → ℝ := fun R => R + R⁻¹
    have hInv : ContinuousOn (fun R : ℝ => R⁻¹) (Icc (1 : ℝ) 2) :=
      continuousOn_id.inv₀ (fun R hR => by
        simpa only [id_eq] using ne_of_gt (lt_of_lt_of_le zero_lt_one hR.1))
    have hA : ContinuousOn A (Icc (1 : ℝ) 2) := continuousOn_id.add hInv
    have htarget : |w.re| ∈ Icc (A 1) (A 2) := by
      dsimp [A]
      norm_num
      exact ⟨hxLower, hxUpper⟩
    obtain ⟨R, hR, hAR⟩ := (intermediate_value_Icc (by norm_num) hA) htarget
    by_cases hxNonneg : 0 ≤ w.re
    · refine ⟨R, hR, 1, ?_⟩
      apply Complex.ext
      · rw [reflectionGlideJoukowski_circle_re]
        simpa [A, abs_of_nonneg hxNonneg] using hAR
      · rw [reflectionGlideJoukowski_circle_im]
        simp [hwi]
    · refine ⟨R, hR, -1, ?_⟩
      apply Complex.ext
      · rw [reflectionGlideJoukowski_circle_re]
        have hxNeg : w.re < 0 := lt_of_not_ge hxNonneg
        change A R * (-1) = w.re
        rw [hAR, abs_of_neg hxNeg]
        ring
      · rw [reflectionGlideJoukowski_circle_im]
        simp [hwi]

private theorem exists_reflectionGlideJoukowski_circle
    (w : ℂ) (hw : w ∈ ReflectionGlideEllipse) :
    ∃ R : ℝ, R ∈ Icc (1 : ℝ) 2 ∧ ∃ c : Circle,
      reflectionGlideJoukowski ((R : ℂ) * c.val) = w := by
  by_cases hwi : w.im = 0
  · exact exists_reflectionGlideJoukowski_circle_of_im_eq_zero w hw hwi
  · exact exists_reflectionGlideJoukowski_circle_of_im_ne_zero w hw hwi

theorem reflectionGlideDiskFold_mem_ellipse (p : ReflectionGlideAnnulus) :
    reflectionGlideDiskFold p ∈ ReflectionGlideEllipse := by
  simpa [reflectionGlideDiskFold, reflectionGlideAnnulusComplex] using
    reflectionGlideJoukowski_circle_mem_ellipse
      (reflectionGlideRadius_mem p.1) (AddCircle.toCircle p.2)

/-- The Joukowski fold, regarded as a map into its filled ellipse. -/
def reflectionGlideDiskFoldEllipse (p : ReflectionGlideAnnulus) :
    ReflectionGlideEllipse :=
  ⟨reflectionGlideDiskFold p, reflectionGlideDiskFold_mem_ellipse p⟩

theorem continuous_reflectionGlideDiskFoldEllipse :
    Continuous reflectionGlideDiskFoldEllipse :=
  continuous_reflectionGlideDiskFold.subtype_mk reflectionGlideDiskFold_mem_ellipse

theorem reflectionGlideDiskFoldEllipse_surjective :
    Surjective reflectionGlideDiskFoldEllipse := by
  rintro ⟨w, hw⟩
  obtain ⟨R, hR, c, hc⟩ := exists_reflectionGlideJoukowski_circle w hw
  have hR' : R ∈ Icc (1 / 2 : ℝ) 2 := ⟨by linarith [hR.1], hR.2⟩
  obtain ⟨s, hs⟩ := reflectionGlideRadius_surjective ⟨R, hR'⟩
  let y : UnitAddCircle := (AddCircle.homeomorphCircle one_ne_zero).symm c
  refine ⟨⟨s, y⟩, Subtype.ext ?_⟩
  change reflectionGlideDiskFold (s, y) = w
  rw [reflectionGlideDiskFold, reflectionGlideAnnulusComplex]
  have hy : AddCircle.toCircle y = c := by
    rw [← AddCircle.homeomorphCircle_apply one_ne_zero]
    exact (AddCircle.homeomorphCircle one_ne_zero).apply_symm_apply c
  rw [hy]
  change reflectionGlideJoukowski ((reflectionGlideRadius s : ℂ) * c.val) = w
  have hsval : reflectionGlideRadius s = R := congrArg Subtype.val hs
  simpa [hsval] using hc

/-- The two boundary circles of the checked annulus have the same image under
the disk fold, with the angular parameters paired by negation. -/
theorem reflectionGlideDiskFold_boundary_pair (y : UnitAddCircle) :
    reflectionGlideDiskFold
        (⟨⟨0, by norm_num⟩, y⟩ : ReflectionGlideAnnulus) =
      reflectionGlideDiskFold
        (⟨⟨1 / 2, by norm_num⟩, -y⟩ : ReflectionGlideAnnulus) := by
  apply (reflectionGlideDiskFold_eq_iff _ _).mpr
  right
  apply Prod.ext
  · apply Subtype.ext
    simp [reflectionGlideAnnulusInvolution, reverseHalfInterval]
  · simp [reflectionGlideAnnulusInvolution]

/-- On the right annulus boundary, the ellipse rescaling recovers the unit
circle parameter.  Together with `reflectionGlideDiskFold_boundary_pair`,
this identifies the common boundary image with the disk boundary. -/
theorem reflectionGlideDiskFold_right_boundary_rescale (y : UnitAddCircle) :
    reflectionGlideEllipseRescale
        (reflectionGlideDiskFold
          (⟨⟨1 / 2, by norm_num⟩, y⟩ : ReflectionGlideAnnulus)) =
      AddCircle.toCircle y := by
  apply Complex.ext
  · rw [reflectionGlideEllipseRescale_re]
    rw [reflectionGlideDiskFold, reflectionGlideAnnulusComplex]
    rw [reflectionGlideJoukowski_circle_re]
    norm_num [reflectionGlideRadius]
    ring
  · rw [reflectionGlideEllipseRescale_im]
    rw [reflectionGlideDiskFold, reflectionGlideAnnulusComplex]
    rw [reflectionGlideJoukowski_circle_im]
    norm_num [reflectionGlideRadius]
    ring

/-- The residual involution quotient of the checked annulus is the filled
Joukowski ellipse. -/
noncomputable def reflectionGlideAnnulusOrbitHomeomorphEllipse :
    Quotient (involutionOrbitSetoid reflectionGlideAnnulusInvolution
      involutive_reflectionGlideAnnulusInvolution) ≃ₜ ReflectionGlideEllipse :=
  involutionOrbitHomeomorph reflectionGlideAnnulusInvolution
    involutive_reflectionGlideAnnulusInvolution reflectionGlideDiskFoldEllipse
    continuous_reflectionGlideDiskFoldEllipse reflectionGlideDiskFoldEllipse_surjective
    (fun p q => by
      rw [Subtype.ext_iff]
      exact reflectionGlideDiskFold_eq_iff p q)

/-- The residual involution quotient of the checked annulus is a closed disk. -/
noncomputable def reflectionGlideAnnulusOrbitHomeomorphDisk :
    Quotient (involutionOrbitSetoid reflectionGlideAnnulusInvolution
      involutive_reflectionGlideAnnulusInvolution) ≃ₜ closedBall (0 : ℂ) 1 :=
  reflectionGlideAnnulusOrbitHomeomorphEllipse.trans reflectionGlideEllipseHomeomorphDisk

/-- The type `22*` checked reflection--glide quotient is a closed disk. -/
noncomputable def reflectionGlideQuotientHomeomorphDisk :
    MulAction.orbitRel.Quotient ReflectionGlideGroup
        (UnitAddCircle × UnitAddCircle) ≃ₜ closedBall (0 : ℂ) 1 :=
  reflectionGlideQuotientHomeomorphAnnulusOrbit.trans
    reflectionGlideAnnulusOrbitHomeomorphDisk

end

end MinMax.FlatTorus
