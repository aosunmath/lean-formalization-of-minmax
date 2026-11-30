import MinMax.FlatTorus.PlanarLinearStrips
import MinMax.FlatTorus.PlanarMirrorCutoff
import MinMax.FlatTorus.PlanarSplicePerimeter

/-!
# Perimeter of planar box restrictions

Four smooth coordinate transitions approximate an open rectangle from inside.
Their weighted gradient cost is controlled by the two side lengths, uniformly
in the position, scale, and cutoff width.  The planar splice theorem then gives
a finite boundary for restriction to the rectangle.
-/

namespace MinMax.FlatTorus

open Filter MeasureTheory Set
open scoped ENNReal Topology

/-- The open rectangle with coordinate intervals `(a,b)` and `(c,d)`. -/
def planarOpenBox (a b c d : ℝ) : Set Plane :=
  {x | a < x 0 ∧ x 0 < b ∧ c < x 1 ∧ x 1 < d}

theorem measurableSet_planarOpenBox (a b c d : ℝ) : MeasurableSet (planarOpenBox a b c d) := by
  unfold planarOpenBox
  measurability

private def planarCoordinateBox (a b c d : ℝ) : Set Plane :=
  {x | x 0 ∈ Icc a b ∧ x 1 ∈ Icc c d}

private theorem measurableSet_planarCoordinateBox (a b c d : ℝ) :
    MeasurableSet (planarCoordinateBox a b c d) := by
  exact
    (measurableSet_Icc.preimage
      (PiLp.proj 2 (fun _ : Fin 2 => ℝ) 0 : Plane →L[ℝ] ℝ).continuous.measurable).inter
      (measurableSet_Icc.preimage
        (PiLp.proj 2 (fun _ : Fin 2 => ℝ) 1 : Plane →L[ℝ] ℝ).continuous.measurable)

private theorem volume_planarCoordinateBox (a b c d : ℝ) :
    (volume : Measure Plane) (planarCoordinateBox a b c d) =
      ENNReal.ofReal (b - a) * ENNReal.ofReal (d - c) := by
  let e : (ℝ × ℝ) ≃ᵐ Plane :=
    (MeasurableEquiv.piFinTwo (fun _ => ℝ)).symm.trans (MeasurableEquiv.toLp 2 (Fin 2 → ℝ))
  have he : MeasurePreserving e (volume : Measure (ℝ × ℝ)) volume :=
    (PiLp.volume_preserving_toLp (ι := Fin 2)).comp
      (volume_preserving_piFinTwo (fun _ => ℝ)).symm
  have hS := measurableSet_planarCoordinateBox a b c d
  rw [← he.measure_preimage hS.nullMeasurableSet]
  change (volume : Measure (ℝ × ℝ)) (Icc a b ×ˢ Icc c d) = _
  rw [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Icc, Real.volume_Icc]

private theorem volumeReal_planarCoordinateBox {a b c d : ℝ} (hab : a ≤ b) (hcd : c ≤ d) :
    (volume : Measure Plane).real (planarCoordinateBox a b c d) = (b - a) * (d - c) := by
  rw [Measure.real_def, volume_planarCoordinateBox, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (sub_nonneg.mpr hab), ENNReal.toReal_ofReal (sub_nonneg.mpr hcd)]

private noncomputable def lowerBoxTransition (i : Fin 2) (t : ℝ) (n : ℕ) (x : Plane) : ℝ :=
  Real.smoothTransition (((n : ℝ) + 1) * (x i - t))

private noncomputable def upperBoxTransition (i : Fin 2) (t : ℝ) (n : ℕ) (x : Plane) : ℝ :=
  Real.smoothTransition (((n : ℝ) + 1) * (t - x i))

private theorem contDiff_lowerBoxTransition (i : Fin 2) (t : ℝ) (n : ℕ) :
    ContDiff ℝ 1 (lowerBoxTransition i t n) :=
  Real.smoothTransition.contDiff.comp
    (contDiff_const.mul
      ((PiLp.proj 2 (fun _ : Fin 2 => ℝ) i : Plane →L[ℝ] ℝ).contDiff.sub contDiff_const))

private theorem contDiff_upperBoxTransition (i : Fin 2) (t : ℝ) (n : ℕ) :
    ContDiff ℝ 1 (upperBoxTransition i t n) :=
  Real.smoothTransition.contDiff.comp
    (contDiff_const.mul
      (contDiff_const.sub (PiLp.proj 2 (fun _ : Fin 2 => ℝ) i : Plane →L[ℝ] ℝ).contDiff))

private theorem fderiv_lowerBoxTransition (i : Fin 2) (t : ℝ) (n : ℕ) (x : Plane) :
    fderiv ℝ (lowerBoxTransition i t n) x =
      (((n : ℝ) + 1) * deriv Real.smoothTransition (((n : ℝ) + 1) * (x i - t))) •
        (PiLp.proj 2 (fun _ : Fin 2 => ℝ) i : Plane →L[ℝ] ℝ) := by
  let k : ℝ := (n : ℝ) + 1
  let π : Plane →L[ℝ] ℝ := PiLp.proj 2 (fun _ : Fin 2 => ℝ) i
  have h : HasFDerivAt (fun p : Plane => k * (π p - t)) (k • π) x :=
    (π.hasFDerivAt.sub_const t).const_smul k
  have hs := ((Real.smoothTransition.contDiff (n := 1)).differentiable one_ne_zero
    (k * (π x - t))).hasDerivAt
  change fderiv ℝ (Real.smoothTransition ∘ fun p : Plane => k * (π p - t)) x = _
  simpa [k, π, smul_smul, mul_comm] using (hs.comp_hasFDerivAt x h).fderiv

private theorem fderiv_upperBoxTransition (i : Fin 2) (t : ℝ) (n : ℕ) (x : Plane) :
    fderiv ℝ (upperBoxTransition i t n) x =
      (-((n : ℝ) + 1) * deriv Real.smoothTransition (((n : ℝ) + 1) * (t - x i))) •
        (PiLp.proj 2 (fun _ : Fin 2 => ℝ) i : Plane →L[ℝ] ℝ) := by
  let k : ℝ := (n : ℝ) + 1
  let π : Plane →L[ℝ] ℝ := PiLp.proj 2 (fun _ : Fin 2 => ℝ) i
  have h : HasFDerivAt (fun p : Plane => k * (t - π p)) (k • (-π)) x :=
    (π.hasFDerivAt.const_sub t).const_smul k
  have hs := ((Real.smoothTransition.contDiff (n := 1)).differentiable one_ne_zero
    (k * (t - π x))).hasDerivAt
  change fderiv ℝ (Real.smoothTransition ∘ fun p : Plane => k * (t - π p)) x = _
  rw [(hs.comp_hasFDerivAt x h).fderiv]
  simp only [smul_neg, smul_smul]
  rw [← neg_smul]
  apply congrArg (fun r : ℝ => r • π)
  change -(deriv Real.smoothTransition (((n : ℝ) + 1) * (t - x i)) * ((n : ℝ) + 1)) =
    -((n : ℝ) + 1) * deriv Real.smoothTransition (((n : ℝ) + 1) * (t - x i))
  ring

private theorem norm_planeCoordinate_le_one (i : Fin 2) :
    ‖(PiLp.proj 2 (fun _ : Fin 2 => ℝ) i : Plane →L[ℝ] ℝ)‖ ≤ 1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro x
  change ‖x i‖ ≤ 1 * ‖x‖
  simpa only [one_mul] using PiLp.norm_apply_le x i

private theorem lowerBoxTransition_mem_Icc (i : Fin 2) (t : ℝ) (n : ℕ) (x : Plane) :
    lowerBoxTransition i t n x ∈ Icc (0 : ℝ) 1 :=
  ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩

private theorem upperBoxTransition_mem_Icc (i : Fin 2) (t : ℝ) (n : ℕ) (x : Plane) :
    upperBoxTransition i t n x ∈ Icc (0 : ℝ) 1 :=
  ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩

private theorem lowerBoxTransition_eq_zero_of_le (i : Fin 2) (t : ℝ) (n : ℕ)
    {x : Plane} (hx : x i ≤ t) : lowerBoxTransition i t n x = 0 := by
  exact Real.smoothTransition.zero_of_nonpos
    (mul_nonpos_of_nonneg_of_nonpos (by positivity) (sub_nonpos.mpr hx))

private theorem upperBoxTransition_eq_zero_of_le (i : Fin 2) (t : ℝ) (n : ℕ)
    {x : Plane} (hx : t ≤ x i) : upperBoxTransition i t n x = 0 := by
  exact Real.smoothTransition.zero_of_nonpos
    (mul_nonpos_of_nonneg_of_nonpos (by positivity) (sub_nonpos.mpr hx))

private theorem norm_fderiv_lowerBoxTransition_le (i : Fin 2) (t : ℝ) (n : ℕ) (x : Plane)
    {M : ℝ} (hM : 0 ≤ M) (hDeriv : ∀ y, |deriv Real.smoothTransition y| ≤ M) :
    ‖fderiv ℝ (lowerBoxTransition i t n) x‖ ≤ ((n : ℝ) + 1) * M := by
  rw [fderiv_lowerBoxTransition, norm_smul, Real.norm_eq_abs, abs_mul,
    abs_of_nonneg (by positivity : 0 ≤ (n : ℝ) + 1)]
  calc
    ((n : ℝ) + 1) * |deriv Real.smoothTransition (((n : ℝ) + 1) * (x i - t))| *
        ‖(PiLp.proj 2 (fun _ : Fin 2 => ℝ) i : Plane →L[ℝ] ℝ)‖ ≤
      ((n : ℝ) + 1) * M * ‖(PiLp.proj 2 (fun _ : Fin 2 => ℝ) i : Plane →L[ℝ] ℝ)‖ := by
        gcongr
        exact hDeriv _
    _ ≤ ((n : ℝ) + 1) * M * 1 := by gcongr; exact norm_planeCoordinate_le_one i
    _ = _ := mul_one _

private theorem norm_fderiv_upperBoxTransition_le (i : Fin 2) (t : ℝ) (n : ℕ) (x : Plane)
    {M : ℝ} (hM : 0 ≤ M) (hDeriv : ∀ y, |deriv Real.smoothTransition y| ≤ M) :
    ‖fderiv ℝ (upperBoxTransition i t n) x‖ ≤ ((n : ℝ) + 1) * M := by
  rw [fderiv_upperBoxTransition, norm_smul, Real.norm_eq_abs, abs_mul, abs_neg,
    abs_of_nonneg (by positivity : 0 ≤ (n : ℝ) + 1)]
  calc
    ((n : ℝ) + 1) * |deriv Real.smoothTransition (((n : ℝ) + 1) * (t - x i))| *
        ‖(PiLp.proj 2 (fun _ : Fin 2 => ℝ) i : Plane →L[ℝ] ℝ)‖ ≤
      ((n : ℝ) + 1) * M * ‖(PiLp.proj 2 (fun _ : Fin 2 => ℝ) i : Plane →L[ℝ] ℝ)‖ := by
        gcongr
        exact hDeriv _
    _ ≤ ((n : ℝ) + 1) * M * 1 := by gcongr; exact norm_planeCoordinate_le_one i
    _ = _ := mul_one _

private theorem fderiv_lowerBoxTransition_eq_zero_of_not_mem (i : Fin 2) (t : ℝ) (n : ℕ)
    {x : Plane} (hx : x i ∉ Icc t (t + ((n : ℝ) + 1)⁻¹)) :
    fderiv ℝ (lowerBoxTransition i t n) x = 0 := by
  rw [fderiv_lowerBoxTransition]
  have hk : 0 < (n : ℝ) + 1 := by positivity
  have hs : ((n : ℝ) + 1) * (x i - t) ∉ Icc (0 : ℝ) 1 := by
    rintro ⟨h₀, h₁⟩
    apply hx
    refine ⟨sub_nonneg.mp (nonneg_of_mul_nonneg_left (by simpa [mul_comm] using h₀) hk), ?_⟩
    have he : x i - t ≤ ((n : ℝ) + 1)⁻¹ := by
      rw [inv_eq_one_div]
      apply (le_div_iff₀ hk).mpr
      nlinarith
    linarith
  rw [smoothTransition_deriv_eq_zero_of_outside hs, mul_zero, zero_smul]

private theorem fderiv_upperBoxTransition_eq_zero_of_not_mem (i : Fin 2) (t : ℝ) (n : ℕ)
    {x : Plane} (hx : x i ∉ Icc (t - ((n : ℝ) + 1)⁻¹) t) :
    fderiv ℝ (upperBoxTransition i t n) x = 0 := by
  rw [fderiv_upperBoxTransition]
  have hk : 0 < (n : ℝ) + 1 := by positivity
  have hs : ((n : ℝ) + 1) * (t - x i) ∉ Icc (0 : ℝ) 1 := by
    rintro ⟨h₀, h₁⟩
    apply hx
    refine ⟨?_, sub_nonneg.mp (nonneg_of_mul_nonneg_left (by simpa [mul_comm] using h₀) hk)⟩
    have he : t - x i ≤ ((n : ℝ) + 1)⁻¹ := by
      rw [inv_eq_one_div]
      apply (le_div_iff₀ hk).mpr
      nlinarith
    linarith
  rw [smoothTransition_deriv_eq_zero_of_outside hs, mul_zero, zero_smul]

/-- The product of four inward transitions used to approximate an open rectangle. -/
noncomputable def planarBoxCutoff (a b c d : ℝ) (n : ℕ) (x : Plane) : ℝ :=
  lowerBoxTransition 0 a n x * upperBoxTransition 0 b n x *
    (lowerBoxTransition 1 c n x * upperBoxTransition 1 d n x)

theorem contDiff_planarBoxCutoff (a b c d : ℝ) (n : ℕ) :
    ContDiff ℝ 1 (planarBoxCutoff a b c d n) :=
  ((contDiff_lowerBoxTransition 0 a n).mul (contDiff_upperBoxTransition 0 b n)).mul
    ((contDiff_lowerBoxTransition 1 c n).mul (contDiff_upperBoxTransition 1 d n))

theorem planarBoxCutoff_mem_Icc (a b c d : ℝ) (n : ℕ) (x : Plane) :
    planarBoxCutoff a b c d n x ∈ Icc (0 : ℝ) 1 := by
  have hL := lowerBoxTransition_mem_Icc 0 a n x
  have hR := upperBoxTransition_mem_Icc 0 b n x
  have hB := lowerBoxTransition_mem_Icc 1 c n x
  have hT := upperBoxTransition_mem_Icc 1 d n x
  constructor
  · exact mul_nonneg (mul_nonneg hL.1 hR.1) (mul_nonneg hB.1 hT.1)
  · have hLR : lowerBoxTransition 0 a n x * upperBoxTransition 0 b n x ≤ 1 :=
      (mul_le_mul hL.2 hR.2 hR.1 zero_le_one).trans_eq (one_mul 1)
    have hBT : lowerBoxTransition 1 c n x * upperBoxTransition 1 d n x ≤ 1 :=
      (mul_le_mul hB.2 hT.2 hT.1 zero_le_one).trans_eq (one_mul 1)
    exact (mul_le_mul hLR hBT (mul_nonneg hB.1 hT.1) zero_le_one).trans_eq (one_mul 1)

private theorem tendsto_lowerBoxTransition (i : Fin 2) (t : ℝ) (x : Plane) :
    Tendsto (fun n => lowerBoxTransition i t n x) atTop
      (𝓝 (({p : Plane | t < p i}).indicator (fun _ => (1 : ℝ)) x)) := by
  by_cases hx : t < x i
  · have hLarge : ∀ᶠ n : ℕ in atTop, 1 / (x i - t) < (n : ℝ) :=
      tendsto_natCast_atTop_atTop.eventually (eventually_gt_atTop _)
    rw [indicator_of_mem (show x ∈ {p : Plane | t < p i} from hx)]
    apply tendsto_const_nhds.congr'
    filter_upwards [hLarge] with n hn
    have h := (div_lt_iff₀ (sub_pos.mpr hx)).mp hn
    exact (Real.smoothTransition.one_of_one_le (by nlinarith [sub_pos.mpr hx])).symm
  · rw [indicator_of_notMem (show x ∉ {p : Plane | t < p i} from hx)]
    convert (tendsto_const_nhds (x := (0 : ℝ))) using 1
    funext n
    exact lowerBoxTransition_eq_zero_of_le i t n (le_of_not_gt hx)

private theorem tendsto_upperBoxTransition (i : Fin 2) (t : ℝ) (x : Plane) :
    Tendsto (fun n => upperBoxTransition i t n x) atTop
      (𝓝 (({p : Plane | p i < t}).indicator (fun _ => (1 : ℝ)) x)) := by
  by_cases hx : x i < t
  · have hLarge : ∀ᶠ n : ℕ in atTop, 1 / (t - x i) < (n : ℝ) :=
      tendsto_natCast_atTop_atTop.eventually (eventually_gt_atTop _)
    rw [indicator_of_mem (show x ∈ {p : Plane | p i < t} from hx)]
    apply tendsto_const_nhds.congr'
    filter_upwards [hLarge] with n hn
    have h := (div_lt_iff₀ (sub_pos.mpr hx)).mp hn
    exact (Real.smoothTransition.one_of_one_le (by nlinarith [sub_pos.mpr hx])).symm
  · rw [indicator_of_notMem (show x ∉ {p : Plane | p i < t} from hx)]
    convert (tendsto_const_nhds (x := (0 : ℝ))) using 1
    funext n
    exact upperBoxTransition_eq_zero_of_le i t n (le_of_not_gt hx)

theorem tendsto_planarBoxCutoff (a b c d : ℝ) (x : Plane) :
    Tendsto (fun n => planarBoxCutoff a b c d n x) atTop
      (𝓝 ((planarOpenBox a b c d).indicator (fun _ => (1 : ℝ)) x)) := by
  have h := (((tendsto_lowerBoxTransition 0 a x).mul (tendsto_upperBoxTransition 0 b x)).mul
    ((tendsto_lowerBoxTransition 1 c x).mul (tendsto_upperBoxTransition 1 d x)))
  by_cases h₁ : a < x 0 <;> by_cases h₂ : x 0 < b <;>
    by_cases h₃ : c < x 1 <;> by_cases h₄ : x 1 < d <;>
    simpa [planarBoxCutoff, planarOpenBox, h₁, h₂, h₃, h₄] using h

private theorem norm_fderiv_planarBoxCutoff_le_terms (a b c d : ℝ) (n : ℕ) (x : Plane) :
    ‖fderiv ℝ (planarBoxCutoff a b c d n) x‖ ≤
      |upperBoxTransition 0 b n x *
          (lowerBoxTransition 1 c n x * upperBoxTransition 1 d n x)| *
        ‖fderiv ℝ (lowerBoxTransition 0 a n) x‖ +
      |lowerBoxTransition 0 a n x *
          (lowerBoxTransition 1 c n x * upperBoxTransition 1 d n x)| *
        ‖fderiv ℝ (upperBoxTransition 0 b n) x‖ +
      |lowerBoxTransition 0 a n x * upperBoxTransition 0 b n x *
          upperBoxTransition 1 d n x| *
        ‖fderiv ℝ (lowerBoxTransition 1 c n) x‖ +
      |lowerBoxTransition 0 a n x * upperBoxTransition 0 b n x *
          lowerBoxTransition 1 c n x| *
        ‖fderiv ℝ (upperBoxTransition 1 d n) x‖ := by
  let L := lowerBoxTransition 0 a n
  let R := upperBoxTransition 0 b n
  let B := lowerBoxTransition 1 c n
  let T := upperBoxTransition 1 d n
  have hL := (contDiff_lowerBoxTransition 0 a n).differentiable one_ne_zero x
  have hR := (contDiff_upperBoxTransition 0 b n).differentiable one_ne_zero x
  have hB := (contDiff_lowerBoxTransition 1 c n).differentiable one_ne_zero x
  have hT := (contDiff_upperBoxTransition 1 d n).differentiable one_ne_zero x
  rw [show planarBoxCutoff a b c d n = (L * R) * (B * T) from rfl,
    fderiv_mul (hL.mul hR) (hB.mul hT), fderiv_mul hL hR, fderiv_mul hB hT]
  calc
    _ ≤ ‖(L * R) x • (B x • fderiv ℝ T x + T x • fderiv ℝ B x)‖ +
        ‖(B * T) x • (L x • fderiv ℝ R x + R x • fderiv ℝ L x)‖ := norm_add_le _ _
    _ ≤ |(L * R) x| * ‖B x • fderiv ℝ T x + T x • fderiv ℝ B x‖ +
        |(B * T) x| * ‖L x • fderiv ℝ R x + R x • fderiv ℝ L x‖ := by
      exact add_le_add
        (by simpa only [Real.norm_eq_abs] using
          norm_smul_le ((L * R) x) (B x • fderiv ℝ T x + T x • fderiv ℝ B x))
        (by simpa only [Real.norm_eq_abs] using
          norm_smul_le ((B * T) x) (L x • fderiv ℝ R x + R x • fderiv ℝ L x))
    _ ≤ |(L * R) x| * (‖B x • fderiv ℝ T x‖ + ‖T x • fderiv ℝ B x‖) +
        |(B * T) x| * (‖L x • fderiv ℝ R x‖ + ‖R x • fderiv ℝ L x‖) := by
      gcongr <;> exact norm_add_le _ _
    _ ≤ |(L * R) x| * (|B x| * ‖fderiv ℝ T x‖ + |T x| * ‖fderiv ℝ B x‖) +
        |(B * T) x| * (|L x| * ‖fderiv ℝ R x‖ + |R x| * ‖fderiv ℝ L x‖) := by
      gcongr
      · simpa only [Real.norm_eq_abs] using norm_smul_le (B x) (fderiv ℝ T x)
      · simpa only [Real.norm_eq_abs] using norm_smul_le (T x) (fderiv ℝ B x)
      · simpa only [Real.norm_eq_abs] using norm_smul_le (L x) (fderiv ℝ R x)
      · simpa only [Real.norm_eq_abs] using norm_smul_le (R x) (fderiv ℝ L x)
    _ = _ := by simp only [Pi.mul_apply, abs_mul]; ring

private theorem norm_fderiv_planarBoxCutoff_le (a b c d M : ℝ) (hM : 0 ≤ M)
    (hDeriv : ∀ y, |deriv Real.smoothTransition y| ≤ M) (n : ℕ) (x : Plane) :
    ‖fderiv ℝ (planarBoxCutoff a b c d n) x‖ ≤ 4 * ((n : ℝ) + 1) * M := by
  let A := ((n : ℝ) + 1) * M
  have hA : 0 ≤ A := mul_nonneg (by positivity) hM
  have hLower (i : Fin 2) (t : ℝ) : |lowerBoxTransition i t n x| ≤ 1 := by
    rw [abs_of_nonneg (lowerBoxTransition_mem_Icc i t n x).1]
    exact (lowerBoxTransition_mem_Icc i t n x).2
  have hUpper (i : Fin 2) (t : ℝ) : |upperBoxTransition i t n x| ≤ 1 := by
    rw [abs_of_nonneg (upperBoxTransition_mem_Icc i t n x).1]
    exact (upperBoxTransition_mem_Icc i t n x).2
  have hMul {r s : ℝ} (hr : |r| ≤ 1) (hs : |s| ≤ 1) : |r * s| ≤ 1 := by
    rw [abs_mul]
    exact (mul_le_mul hr hs (abs_nonneg _) zero_le_one).trans_eq (one_mul 1)
  have hTerm {r q : ℝ} (hr : 0 ≤ r) (hr1 : r ≤ 1) (hq0 : 0 ≤ q) (hq : q ≤ A) :
      r * q ≤ A := (mul_le_mul hr1 hq hq0 zero_le_one).trans_eq (one_mul A)
  have h₁ : |upperBoxTransition 0 b n x *
      (lowerBoxTransition 1 c n x * upperBoxTransition 1 d n x)| *
      ‖fderiv ℝ (lowerBoxTransition 0 a n) x‖ ≤ A :=
    hTerm (abs_nonneg _) (hMul (hUpper 0 b) (hMul (hLower 1 c) (hUpper 1 d)))
      (norm_nonneg _) (norm_fderiv_lowerBoxTransition_le 0 a n x hM hDeriv)
  have h₂ : |lowerBoxTransition 0 a n x *
      (lowerBoxTransition 1 c n x * upperBoxTransition 1 d n x)| *
      ‖fderiv ℝ (upperBoxTransition 0 b n) x‖ ≤ A :=
    hTerm (abs_nonneg _) (hMul (hLower 0 a) (hMul (hLower 1 c) (hUpper 1 d)))
      (norm_nonneg _) (norm_fderiv_upperBoxTransition_le 0 b n x hM hDeriv)
  have h₃ : |lowerBoxTransition 0 a n x * upperBoxTransition 0 b n x *
      upperBoxTransition 1 d n x| * ‖fderiv ℝ (lowerBoxTransition 1 c n) x‖ ≤ A :=
    hTerm (abs_nonneg _) (hMul (hMul (hLower 0 a) (hUpper 0 b)) (hUpper 1 d))
      (norm_nonneg _) (norm_fderiv_lowerBoxTransition_le 1 c n x hM hDeriv)
  have h₄ : |lowerBoxTransition 0 a n x * upperBoxTransition 0 b n x *
      lowerBoxTransition 1 c n x| * ‖fderiv ℝ (upperBoxTransition 1 d n) x‖ ≤ A :=
    hTerm (abs_nonneg _) (hMul (hMul (hLower 0 a) (hUpper 0 b)) (hLower 1 c))
      (norm_nonneg _) (norm_fderiv_upperBoxTransition_le 1 d n x hM hDeriv)
  calc
    _ ≤ _ := norm_fderiv_planarBoxCutoff_le_terms a b c d n x
    _ ≤ A + A + A + A := add_le_add (add_le_add (add_le_add h₁ h₂) h₃) h₄
    _ = 4 * ((n : ℝ) + 1) * M := by dsimp [A]; ring

private theorem planarBoxCutoff_term_majorants {a b c d M : ℝ} (_hab : a < b) (_hcd : c < d)
    (hM : 0 ≤ M) (hDeriv : ∀ y, |deriv Real.smoothTransition y| ≤ M) (n : ℕ) (x : Plane) :
    let k := (n : ℝ) + 1
    let A := k * M
    let Sₗ := planarCoordinateBox a (a + k⁻¹) c d
    let Sᵣ := planarCoordinateBox (b - k⁻¹) b c d
    let Sᵦ := planarCoordinateBox a b c (c + k⁻¹)
    let Sₜ := planarCoordinateBox a b (d - k⁻¹) d
    |upperBoxTransition 0 b n x *
        (lowerBoxTransition 1 c n x * upperBoxTransition 1 d n x)| *
        ‖fderiv ℝ (lowerBoxTransition 0 a n) x‖ ≤ Sₗ.indicator (fun _ => A) x ∧
    |lowerBoxTransition 0 a n x *
        (lowerBoxTransition 1 c n x * upperBoxTransition 1 d n x)| *
        ‖fderiv ℝ (upperBoxTransition 0 b n) x‖ ≤ Sᵣ.indicator (fun _ => A) x ∧
    |lowerBoxTransition 0 a n x * upperBoxTransition 0 b n x *
        upperBoxTransition 1 d n x| *
        ‖fderiv ℝ (lowerBoxTransition 1 c n) x‖ ≤ Sᵦ.indicator (fun _ => A) x ∧
    |lowerBoxTransition 0 a n x * upperBoxTransition 0 b n x *
        lowerBoxTransition 1 c n x| *
        ‖fderiv ℝ (upperBoxTransition 1 d n) x‖ ≤ Sₜ.indicator (fun _ => A) x := by
  dsimp only
  have hk : 0 < (n : ℝ) + 1 := by positivity
  have hA : 0 ≤ ((n : ℝ) + 1) * M := mul_nonneg hk.le hM
  have hLower (i : Fin 2) (t : ℝ) : |lowerBoxTransition i t n x| ≤ 1 := by
    rw [abs_of_nonneg (lowerBoxTransition_mem_Icc i t n x).1]
    exact (lowerBoxTransition_mem_Icc i t n x).2
  have hUpper (i : Fin 2) (t : ℝ) : |upperBoxTransition i t n x| ≤ 1 := by
    rw [abs_of_nonneg (upperBoxTransition_mem_Icc i t n x).1]
    exact (upperBoxTransition_mem_Icc i t n x).2
  have hMul {r s : ℝ} (hr : |r| ≤ 1) (hs : |s| ≤ 1) : |r * s| ≤ 1 := by
    rw [abs_mul]
    exact (mul_le_mul hr hs (abs_nonneg _) zero_le_one).trans_eq (one_mul 1)
  have hCoeffL : |upperBoxTransition 0 b n x *
      (lowerBoxTransition 1 c n x * upperBoxTransition 1 d n x)| ≤ 1 :=
    hMul (hUpper 0 b) (hMul (hLower 1 c) (hUpper 1 d))
  have hCoeffR : |lowerBoxTransition 0 a n x *
      (lowerBoxTransition 1 c n x * upperBoxTransition 1 d n x)| ≤ 1 :=
    hMul (hLower 0 a) (hMul (hLower 1 c) (hUpper 1 d))
  have hCoeffB : |lowerBoxTransition 0 a n x * upperBoxTransition 0 b n x *
      upperBoxTransition 1 d n x| ≤ 1 :=
    hMul (hMul (hLower 0 a) (hUpper 0 b)) (hUpper 1 d)
  have hCoeffT : |lowerBoxTransition 0 a n x * upperBoxTransition 0 b n x *
      lowerBoxTransition 1 c n x| ≤ 1 :=
    hMul (hMul (hLower 0 a) (hUpper 0 b)) (hLower 1 c)
  have hBound {r q : ℝ} (hr : 0 ≤ r) (hr1 : r ≤ 1) (hq0 : 0 ≤ q)
      (hq : q ≤ ((n : ℝ) + 1) * M) :
      r * q ≤ ((n : ℝ) + 1) * M := by
    exact (mul_le_mul hr1 hq hq0 zero_le_one).trans_eq (one_mul _)
  constructor
  · by_cases hx : x ∈ planarCoordinateBox a (a + ((n : ℝ) + 1)⁻¹) c d
    · rw [indicator_of_mem hx]
      exact hBound (abs_nonneg _) hCoeffL (norm_nonneg _)
        (norm_fderiv_lowerBoxTransition_le 0 a n x hM hDeriv)
    · rw [indicator_of_notMem hx]
      change ¬(x 0 ∈ Icc a (a + ((n : ℝ) + 1)⁻¹) ∧ x 1 ∈ Icc c d) at hx
      rw [not_and_or] at hx
      rcases hx with hx | hx
      · rw [fderiv_lowerBoxTransition_eq_zero_of_not_mem 0 a n hx, norm_zero, mul_zero]
      · simp only [mem_Icc, not_and_or] at hx
        rcases hx with hx | hx
        · simp [lowerBoxTransition_eq_zero_of_le 1 c n (le_of_not_ge hx)]
        · simp [upperBoxTransition_eq_zero_of_le 1 d n (le_of_not_ge hx)]
  constructor
  · by_cases hx : x ∈ planarCoordinateBox (b - ((n : ℝ) + 1)⁻¹) b c d
    · rw [indicator_of_mem hx]
      exact hBound (abs_nonneg _) hCoeffR (norm_nonneg _)
        (norm_fderiv_upperBoxTransition_le 0 b n x hM hDeriv)
    · rw [indicator_of_notMem hx]
      change ¬(x 0 ∈ Icc (b - ((n : ℝ) + 1)⁻¹) b ∧ x 1 ∈ Icc c d) at hx
      rw [not_and_or] at hx
      rcases hx with hx | hx
      · rw [fderiv_upperBoxTransition_eq_zero_of_not_mem 0 b n hx, norm_zero, mul_zero]
      · simp only [mem_Icc, not_and_or] at hx
        rcases hx with hx | hx
        · simp [lowerBoxTransition_eq_zero_of_le 1 c n (le_of_not_ge hx)]
        · simp [upperBoxTransition_eq_zero_of_le 1 d n (le_of_not_ge hx)]
  constructor
  · by_cases hx : x ∈ planarCoordinateBox a b c (c + ((n : ℝ) + 1)⁻¹)
    · rw [indicator_of_mem hx]
      exact hBound (abs_nonneg _) hCoeffB (norm_nonneg _)
        (norm_fderiv_lowerBoxTransition_le 1 c n x hM hDeriv)
    · rw [indicator_of_notMem hx]
      change ¬(x 0 ∈ Icc a b ∧ x 1 ∈ Icc c (c + ((n : ℝ) + 1)⁻¹)) at hx
      rw [not_and_or] at hx
      rcases hx with hx | hx
      · simp only [mem_Icc, not_and_or] at hx
        rcases hx with hx | hx
        · simp [lowerBoxTransition_eq_zero_of_le 0 a n (le_of_not_ge hx)]
        · simp [upperBoxTransition_eq_zero_of_le 0 b n (le_of_not_ge hx)]
      · rw [fderiv_lowerBoxTransition_eq_zero_of_not_mem 1 c n hx, norm_zero, mul_zero]
  · by_cases hx : x ∈ planarCoordinateBox a b (d - ((n : ℝ) + 1)⁻¹) d
    · rw [indicator_of_mem hx]
      exact hBound (abs_nonneg _) hCoeffT (norm_nonneg _)
        (norm_fderiv_upperBoxTransition_le 1 d n x hM hDeriv)
    · rw [indicator_of_notMem hx]
      change ¬(x 0 ∈ Icc a b ∧ x 1 ∈ Icc (d - ((n : ℝ) + 1)⁻¹) d) at hx
      rw [not_and_or] at hx
      rcases hx with hx | hx
      · simp only [mem_Icc, not_and_or] at hx
        rcases hx with hx | hx
        · simp [lowerBoxTransition_eq_zero_of_le 0 a n (le_of_not_ge hx)]
        · simp [upperBoxTransition_eq_zero_of_le 0 b n (le_of_not_ge hx)]
      · rw [fderiv_upperBoxTransition_eq_zero_of_not_mem 1 d n hx, norm_zero, mul_zero]

set_option maxHeartbeats 1000000 in
/-- The four-transition box cutoffs have gradient cost bounded uniformly by
twice the derivative bound times the sum of the side lengths. -/
theorem integral_abs_mul_norm_fderiv_planarBoxCutoff_le
    (u : Lp ℝ 1 (volume : Measure Plane)) (hu : ∀ᵐ x ∂(volume : Measure Plane), |u x| ≤ 1)
    {a b c d M : ℝ} (hab : a < b) (hcd : c < d) (hM : 0 ≤ M)
    (hDeriv : ∀ y, |deriv Real.smoothTransition y| ≤ M) (n : ℕ) :
    (∫ x, |u x| * ‖fderiv ℝ (planarBoxCutoff a b c d n) x‖) ≤
      2 * M * ((b - a) + (d - c)) := by
  let k : ℝ := (n : ℝ) + 1
  have hk : 0 < k := by dsimp [k]; positivity
  let A := k * M
  have hA : 0 ≤ A := mul_nonneg hk.le hM
  let Sₗ := planarCoordinateBox a (a + k⁻¹) c d
  let Sᵣ := planarCoordinateBox (b - k⁻¹) b c d
  let Sᵦ := planarCoordinateBox a b c (c + k⁻¹)
  let Sₜ := planarCoordinateBox a b (d - k⁻¹) d
  let g (x : Plane) := Sₗ.indicator (fun _ => A) x + Sᵣ.indicator (fun _ => A) x +
    Sᵦ.indicator (fun _ => A) x + Sₜ.indicator (fun _ => A) x
  have hMeas (S : Set Plane) (hS : MeasurableSet S) :
      AEStronglyMeasurable (S.indicator fun _ : Plane => A) volume :=
    (aestronglyMeasurable_const.indicator hS)
  have hFin (p q r s : ℝ) (hpq : p ≤ q) (hrs : r ≤ s) :
      (volume : Measure Plane) (planarCoordinateBox p q r s) ≠ ∞ := by
    rw [volume_planarCoordinateBox]
    exact ENNReal.mul_ne_top (ENNReal.ofReal_ne_top) (ENNReal.ofReal_ne_top)
  have hInt (p q r s : ℝ) (hpq : p ≤ q) (hrs : r ≤ s) :
      Integrable ((planarCoordinateBox p q r s).indicator fun _ : Plane => A) volume := by
    rw [integrable_indicator_iff (measurableSet_planarCoordinateBox p q r s)]
    exact integrableOn_const (hFin p q r s hpq hrs)
  have hSₗ : MeasurableSet Sₗ := measurableSet_planarCoordinateBox _ _ _ _
  have hSᵣ : MeasurableSet Sᵣ := measurableSet_planarCoordinateBox _ _ _ _
  have hSᵦ : MeasurableSet Sᵦ := measurableSet_planarCoordinateBox _ _ _ _
  have hSₜ : MeasurableSet Sₜ := measurableSet_planarCoordinateBox _ _ _ _
  have hIntL : Integrable (Sₗ.indicator fun _ : Plane => A) volume :=
    hInt _ _ _ _ (by exact le_add_of_nonneg_right (inv_nonneg.mpr hk.le)) hcd.le
  have hIntR : Integrable (Sᵣ.indicator fun _ : Plane => A) volume :=
    hInt _ _ _ _ (by exact sub_le_self _ (inv_nonneg.mpr hk.le)) hcd.le
  have hIntB : Integrable (Sᵦ.indicator fun _ : Plane => A) volume :=
    hInt _ _ _ _ hab.le (by exact le_add_of_nonneg_right (inv_nonneg.mpr hk.le))
  have hIntT : Integrable (Sₜ.indicator fun _ : Plane => A) volume :=
    hInt _ _ _ _ hab.le (by exact sub_le_self _ (inv_nonneg.mpr hk.le))
  have hgInt : Integrable g volume := ((hIntL.add hIntR).add hIntB).add hIntT
  have hPoint (x : Plane) : ‖fderiv ℝ (planarBoxCutoff a b c d n) x‖ ≤ g x := by
    have hTerms := planarBoxCutoff_term_majorants hab hcd hM hDeriv n x
    exact (norm_fderiv_planarBoxCutoff_le_terms a b c d n x).trans
      (add_le_add (add_le_add (add_le_add hTerms.1 hTerms.2.1) hTerms.2.2.1) hTerms.2.2.2)
  have hMainInt : Integrable (fun x => |u x| * ‖fderiv ℝ (planarBoxCutoff a b c d n) x‖) volume := by
    apply hgInt.mono'
    · exact (L1.integrable_coeFn u).abs.aestronglyMeasurable.mul
        ((contDiff_planarBoxCutoff a b c d n).continuous_fderiv one_ne_zero).norm.aestronglyMeasurable
    · filter_upwards [hu] with x hx
      rw [Real.norm_of_nonneg (mul_nonneg (abs_nonneg _) (norm_nonneg _))]
      exact (mul_le_of_le_one_left (norm_nonneg _) hx).trans (hPoint x)
  have hEvalL : (∫ x, Sₗ.indicator (fun _ : Plane => A) x) = A * (k⁻¹ * (d - c)) := by
    rw [integral_indicator hSₗ, setIntegral_const, smul_eq_mul]
    change (volume : Measure Plane).real (planarCoordinateBox a (a + k⁻¹) c d) * A = _
    rw [volumeReal_planarCoordinateBox (le_add_of_nonneg_right (inv_nonneg.mpr hk.le)) hcd.le]
    ring
  have hEvalR : (∫ x, Sᵣ.indicator (fun _ : Plane => A) x) = A * (k⁻¹ * (d - c)) := by
    rw [integral_indicator hSᵣ, setIntegral_const, smul_eq_mul]
    change (volume : Measure Plane).real (planarCoordinateBox (b - k⁻¹) b c d) * A = _
    rw [volumeReal_planarCoordinateBox (sub_le_self _ (inv_nonneg.mpr hk.le)) hcd.le]
    ring
  have hEvalB : (∫ x, Sᵦ.indicator (fun _ : Plane => A) x) = A * ((b - a) * k⁻¹) := by
    rw [integral_indicator hSᵦ, setIntegral_const, smul_eq_mul]
    change (volume : Measure Plane).real (planarCoordinateBox a b c (c + k⁻¹)) * A = _
    rw [volumeReal_planarCoordinateBox hab.le (le_add_of_nonneg_right (inv_nonneg.mpr hk.le))]
    ring
  have hEvalT : (∫ x, Sₜ.indicator (fun _ : Plane => A) x) = A * ((b - a) * k⁻¹) := by
    rw [integral_indicator hSₜ, setIntegral_const, smul_eq_mul]
    change (volume : Measure Plane).real (planarCoordinateBox a b (d - k⁻¹) d) * A = _
    rw [volumeReal_planarCoordinateBox hab.le (sub_le_self _ (inv_nonneg.mpr hk.le))]
    ring
  calc
    (∫ x, |u x| * ‖fderiv ℝ (planarBoxCutoff a b c d n) x‖) ≤ ∫ x, g x := by
      apply integral_mono_ae hMainInt hgInt
      filter_upwards [hu] with x hx
      exact (mul_le_of_le_one_left (norm_nonneg _) hx).trans (hPoint x)
    _ = A * (k⁻¹ * (d - c)) + A * (k⁻¹ * (d - c)) +
        A * ((b - a) * k⁻¹) + A * ((b - a) * k⁻¹) := by
      calc
        _ = (∫ x, ((Sₗ.indicator (fun _ : Plane => A) x +
            Sᵣ.indicator (fun _ : Plane => A) x) +
            Sᵦ.indicator (fun _ : Plane => A) x)) +
            ∫ x, Sₜ.indicator (fun _ : Plane => A) x :=
          integral_add ((hIntL.add hIntR).add hIntB) hIntT
        _ = ((∫ x, Sₗ.indicator (fun _ : Plane => A) x +
            Sᵣ.indicator (fun _ : Plane => A) x) +
            ∫ x, Sᵦ.indicator (fun _ : Plane => A) x) +
            ∫ x, Sₜ.indicator (fun _ : Plane => A) x := by
          exact congrArg (fun z : ℝ => z + ∫ x, Sₜ.indicator (fun _ : Plane => A) x)
            (integral_add (hIntL.add hIntR) hIntB)
        _ = (((∫ x, Sₗ.indicator (fun _ : Plane => A) x) +
            ∫ x, Sᵣ.indicator (fun _ : Plane => A) x) +
            ∫ x, Sᵦ.indicator (fun _ : Plane => A) x) +
            ∫ x, Sₜ.indicator (fun _ : Plane => A) x := by
          exact congrArg (fun z : ℝ => (z + ∫ x, Sᵦ.indicator (fun _ : Plane => A) x) +
            ∫ x, Sₜ.indicator (fun _ : Plane => A) x) (integral_add hIntL hIntR)
        _ = _ := by rw [hEvalL, hEvalR, hEvalB, hEvalT]
    _ = 2 * M * ((b - a) + (d - c)) := by
      dsimp [A]
      field_simp
      ring

/-- A universal derivative bound for the fixed smooth transition. -/
noncomputable def planarBoxTransitionDerivBound : ℝ :=
  Classical.choose exists_abs_deriv_smoothTransition_le

theorem planarBoxTransitionDerivBound_nonneg : 0 ≤ planarBoxTransitionDerivBound :=
  (Classical.choose_spec exists_abs_deriv_smoothTransition_le).1

theorem abs_deriv_smoothTransition_le_planarBoxTransitionDerivBound (t : ℝ) :
    |deriv Real.smoothTransition t| ≤ planarBoxTransitionDerivBound :=
  (Classical.choose_spec exists_abs_deriv_smoothTransition_le).2 t

/-- Universal constant in the perimeter estimate for planar box restriction. -/
noncomputable def planarBoxRestrictionConstant : ℝ := 4 * planarBoxTransitionDerivBound

theorem planarBoxRestrictionConstant_nonneg : 0 ≤ planarBoxRestrictionConstant :=
  mul_nonneg (by positivity) planarBoxTransitionDerivBound_nonneg

set_option maxHeartbeats 1000000 in
/-- Restricting a density bounded in absolute value by one to an open rectangle
adds at most a universal constant times the sum of its side lengths. -/
theorem exists_planarBoxRestrict_boundary_mass_le
    (u : Lp ℝ 1 (volume : Measure Plane)) (U : VectorMeasure Plane Plane)
    [IsFiniteMeasure U.variation] (hU : HasPlanarDensityBoundary u U)
    {a b c d : ℝ} (hab : a < b) (hcd : c < d)
    (hu : ∀ᵐ x ∂(volume : Measure Plane), |u x| ≤ 1) :
    ∃ W : VectorMeasure Plane Plane, IsFiniteMeasure W.variation ∧
      HasPlanarDensityBoundary
        (planarDensitySplice (planarOpenBox a b c d) (measurableSet_planarOpenBox a b c d) 0 u) W ∧
      W.variation.real univ ≤ U.variation.real (planarOpenBox a b c d) +
        planarBoxRestrictionConstant * ((b - a) + (d - c)) := by
  let S := planarOpenBox a b c d
  let hS := measurableSet_planarOpenBox a b c d
  let Z : VectorMeasure Plane Plane := 0
  let : IsFiniteMeasure Z.variation := by
    change IsFiniteMeasure (0 : VectorMeasure Plane Plane).variation
    rw [VectorMeasure.variation_zero]
    infer_instance
  have hZ : HasPlanarDensityBoundary (0 : Lp ℝ 1 (volume : Measure Plane)) Z := by
    intro ω _ _
    simp [Z, vectorMeasureOneFormEval_zero]
  have hErr (n : ℕ) :
      (∫ x, |u x - (0 : Lp ℝ 1 (volume : Measure Plane)) x| *
        ‖fderiv ℝ (planarBoxCutoff a b c d n) x‖) ≤
        2 * planarBoxTransitionDerivBound * ((b - a) + (d - c)) := by
    refine (integral_congr_ae ?_).trans_le
      (integral_abs_mul_norm_fderiv_planarBoxCutoff_le u hu hab hcd
        planarBoxTransitionDerivBound_nonneg
        abs_deriv_smoothTransition_le_planarBoxTransitionDerivBound n)
    filter_upwards [Lp.coeFn_zero (E := ℝ) (p := 1) (μ := (volume : Measure Plane))] with x hx
    have hx' : (0 : Lp ℝ 1 (volume : Measure Plane)) x = (0 : ℝ) := hx
    rw [hx', sub_zero]
  obtain ⟨W, hWfin, hW, hMass⟩ := exists_planarDensitySplice_boundary_mass_le
    (0 : Lp ℝ 1 (volume : Measure Plane)) u Z U hZ hU S hS
    (planarBoxCutoff a b c d) (contDiff_planarBoxCutoff a b c d)
    (planarBoxCutoff_mem_Icc a b c d)
    (fun n => ⟨4 * ((n : ℝ) + 1) * planarBoxTransitionDerivBound,
      norm_fderiv_planarBoxCutoff_le a b c d planarBoxTransitionDerivBound
        planarBoxTransitionDerivBound_nonneg
        abs_deriv_smoothTransition_le_planarBoxTransitionDerivBound n⟩)
    (tendsto_planarBoxCutoff a b c d)
    (J := 2 * planarBoxTransitionDerivBound * ((b - a) + (d - c)))
    (Filter.Frequently.of_forall hErr)
  refine ⟨W, hWfin, hW, hMass.trans ?_⟩
  have hZero : Z.variation.real Sᶜ = 0 := by
    simp [Z, VectorMeasure.variation_zero, Measure.real_def]
  rw [hZero, zero_add]
  change U.variation.real S +
      2 * (2 * planarBoxTransitionDerivBound * ((b - a) + (d - c))) ≤
    U.variation.real S + (4 * planarBoxTransitionDerivBound) * ((b - a) + (d - c))
  ring_nf
  exact le_rfl

end MinMax.FlatTorus
