import MinMax.FlatTorus.PlanarArcLengthParametrization
import Mathlib.Analysis.Calculus.BumpFunction.Normed
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Local transverse tests for planar loops

This module develops the product one-form used to detect a single transverse
passage of a Lipschitz loop through a planar chart.
-/

namespace MinMax.FlatTorus

open Filter MeasureTheory Metric Set
open scoped Interval NNReal Topology

private noncomputable abbrev planeCoordinate (i : Fin 2) : Plane →L[ℝ] ℝ :=
  PiLp.proj _ _ i

/-- An open rectangle in the standard coordinates of the plane. -/
def planarOpenRectangle (xLower xUpper yLower yUpper : ℝ) : Set Plane :=
  {p | xLower < p 0 ∧ p 0 < xUpper ∧ yLower < p 1 ∧ p 1 < yUpper}

theorem isOpen_planarOpenRectangle (xLower xUpper yLower yUpper : ℝ) :
    IsOpen (planarOpenRectangle xLower xUpper yLower yUpper) := by
  have h₁ : IsOpen {p : Plane | xLower < p 0} :=
    isOpen_lt continuous_const (planeCoordinate 0).continuous
  have h₂ : IsOpen {p : Plane | p 0 < xUpper} :=
    isOpen_lt (planeCoordinate 0).continuous continuous_const
  have h₃ : IsOpen {p : Plane | yLower < p 1} :=
    isOpen_lt continuous_const (planeCoordinate 1).continuous
  have h₄ : IsOpen {p : Plane | p 1 < yUpper} :=
    isOpen_lt (planeCoordinate 1).continuous continuous_const
  simpa only [planarOpenRectangle, Set.ofPred_and, inter_assoc] using
    h₁.inter (h₂.inter (h₃.inter h₄))

theorem nonempty_planarOpenRectangle {xLower xUpper yLower yUpper : ℝ}
    (hx : xLower < xUpper) (hy : yLower < yUpper) :
    (planarOpenRectangle xLower xUpper yLower yUpper).Nonempty := by
  let p : Plane := ((xLower + xUpper) / 2) • coordinateVector 0 +
    ((yLower + yUpper) / 2) • coordinateVector 1
  refine ⟨p, ?_⟩
  have hp₀ : p 0 = (xLower + xUpper) / 2 := by
    simp [p, coordinateVector]
  have hp₁ : p 1 = (yLower + yUpper) / 2 := by
    simp [p, coordinateVector]
  exact ⟨by rw [hp₀]; linarith, by rw [hp₀]; linarith,
    by rw [hp₁]; linarith, by rw [hp₁]; linarith⟩

theorem convex_planarOpenRectangle (xLower xUpper yLower yUpper : ℝ) :
    Convex ℝ (planarOpenRectangle xLower xUpper yLower yUpper) := by
  intro p hp q hq a b ha hb hab
  have hx := convex_Ioo xLower xUpper ⟨hp.1, hp.2.1⟩ ⟨hq.1, hq.2.1⟩ ha hb hab
  have hy := convex_Ioo yLower yUpper ⟨hp.2.2.1, hp.2.2.2⟩
    ⟨hq.2.2.1, hq.2.2.2⟩ ha hb hab
  simpa only [planarOpenRectangle, mem_ofPred_eq, PiLp.add_apply, PiLp.smul_apply] using
    And.intro hx.1 (And.intro hx.2 (And.intro hy.1 hy.2))

theorem isConnected_planarOpenRectangle {xLower xUpper yLower yUpper : ℝ}
    (hx : xLower < xUpper) (hy : yLower < yUpper) :
    IsConnected (planarOpenRectangle xLower xUpper yLower yUpper) :=
  (convex_planarOpenRectangle xLower xUpper yLower yUpper).isConnected
    (nonempty_planarOpenRectangle hx hy)

/-- At a horizontal transverse derivative, the curve is uniformly close to
its linear horizontal model on a small parameter interval. -/
theorem exists_norm_sub_horizontalLinear_le_of_hasDerivAt
    {F : ℝ → Plane} {s c : ℝ}
    (hF : HasDerivAt F (c • coordinateVector 0) s) (hc : 0 < c) :
    ∃ d > 0, ∀ t, |t - s| < d →
      ‖F t - F s - (t - s) • (c • coordinateVector 0)‖ ≤
        (c / 4) * |t - s| := by
  have hε : 0 < c / 4 := by positivity
  obtain ⟨d, hd, hbound⟩ := eventually_nhds_iff_ball.mp (hF.isLittleO.bound hε)
  refine ⟨d, hd, fun t ht => hbound t ?_⟩
  rw [mem_ball, Real.dist_eq]
  simpa only [abs_sub_comm] using ht

/-- A curve with positive horizontal derivative crosses the vertical axis
inside a strict horizontal cone. -/
theorem exists_planar_transverse_cone
    {F : ℝ → Plane} {s c : ℝ} (hzero : F s = 0)
    (hF : HasDerivAt F (c • coordinateVector 0) s) (hc : 0 < c) :
    ∃ d > 0, ∀ t, 0 < |t - s| → |t - s| < d →
      (t < s → F t 0 < 0) ∧ (s < t → 0 < F t 0) ∧
        |F t 1| < |F t 0| / 2 := by
  obtain ⟨d, hd, hbound⟩ :=
    exists_norm_sub_horizontalLinear_le_of_hasDerivAt hF hc
  refine ⟨d, hd, fun t hts ht => ?_⟩
  have herr := hbound t ht
  have he₀ := (PiLp.norm_apply_le
    (F t - F s - (t - s) • (c • coordinateVector 0)) 0).trans herr
  have he₁ := (PiLp.norm_apply_le
    (F t - F s - (t - s) • (c • coordinateVector 0)) 1).trans herr
  have hx : |F t 0 - c * (t - s)| ≤ (c / 4) * |t - s| := by
    simpa [hzero, coordinateVector, mul_comm] using he₀
  have hy : |F t 1| ≤ (c / 4) * |t - s| := by
    simpa [hzero, coordinateVector, mul_comm] using he₁
  rcases lt_or_gt_of_ne (abs_pos.mp hts) with hneg | hpos
  · have hlt : t < s := sub_neg.mp hneg
    rw [abs_of_neg hneg] at hx hy
    have hst : 0 < s - t := sub_pos.mpr hlt
    have hFt : F t 0 ≤ -(3 * c * (s - t) / 4) := by
      have hlow := (le_abs_self (F t 0 - c * (t - s))).trans hx
      nlinarith
    have hFtneg : F t 0 < 0 := by nlinarith
    have hcone : |F t 1| < |F t 0| / 2 := by
      rw [abs_of_neg hFtneg]
      nlinarith
    exact ⟨fun _ => hFtneg, fun hst' => (not_lt_of_ge hlt.le hst').elim, hcone⟩
  · have hgt : s < t := sub_pos.mp hpos
    rw [abs_of_pos hpos] at hx hy
    have hts' : 0 < t - s := sub_pos.mpr hgt
    have hFt : 3 * c * (t - s) / 4 ≤ F t 0 := by
      have hlow := (neg_le_abs (F t 0 - c * (t - s))).trans hx
      nlinarith
    have hFtpos : 0 < F t 0 := by nlinarith
    have hcone : |F t 1| < |F t 0| / 2 := by
      rw [abs_of_pos hFtpos]
      nlinarith
    exact ⟨fun hts' => (not_lt_of_ge hgt.le hts').elim, fun _ => hFtpos, hcone⟩

/-- Away from a parameter window containing the unique preimage of the
origin, a continuous loop stays a positive distance from the origin. -/
theorem exists_norm_pos_on_complementary_crossing_arcs
    {F : ℝ → Plane} (hF : Continuous F) {s d : ℝ}
    (hs : 0 < s) (hs₁ : s < 1) (hd : 0 < d)
    (hunique : ∀ t ∈ Icc (0 : ℝ) 1, F t = 0 ↔ t = s) :
    ∃ ρ > 0, ∀ t ∈ Icc 0 (s - d) ∪ Icc (s + d) 1, ρ ≤ ‖F t‖ := by
  let K : Set ℝ := Icc 0 (s - d) ∪ Icc (s + d) 1
  have hK : IsCompact K := isCompact_Icc.union isCompact_Icc
  have hKsub : K ⊆ Icc (0 : ℝ) 1 := by
    rintro t (ht | ht)
    · exact ⟨ht.1, ht.2.trans (sub_le_self s hd.le) |>.trans hs₁.le⟩
    · exact ⟨le_trans hs.le (le_add_of_nonneg_right hd.le) |>.trans ht.1, ht.2⟩
  have hzero : (0 : Plane) ∉ F '' K := by
    rintro ⟨t, htK, ht0⟩
    have hts : t = s := (hunique t (hKsub htK)).mp ht0
    subst t
    rcases htK with ht | ht
    · linarith [ht.2]
    · linarith [ht.1]
  have hclosed : IsClosed (F '' K) := (hK.image hF).isClosed
  have hnhds : (F '' K)ᶜ ∈ 𝓝 (0 : Plane) := hclosed.isOpen_compl.mem_nhds hzero
  obtain ⟨ρ, hρ, hball⟩ := Metric.mem_nhds_iff.mp hnhds
  refine ⟨ρ, hρ, fun t ht => ?_⟩
  apply le_of_not_gt
  intro hlt
  have hmem : F t ∈ ball (0 : Plane) ρ := by
    simpa only [mem_ball, dist_zero_right] using hlt
  exact (hball hmem) ⟨t, ht, rfl⟩

/-- The product one-form `φ(x) A(y) dx` in the standard oriented coordinates. -/
noncomputable def planarProductCrossingForm (φ A : ℝ → ℝ) :
    Plane → Plane →L[ℝ] ℝ :=
  fun p => ((φ ∘ planeCoordinate 0) * (A ∘ planeCoordinate 1)) p • planeCoordinate 0

theorem contDiff_planarProductCrossingForm {φ A : ℝ → ℝ}
    (hφ : ContDiff ℝ 1 φ) (hA : ContDiff ℝ 1 A) :
    ContDiff ℝ 1 (planarProductCrossingForm φ A) := by
  exact ((hφ.comp (planeCoordinate 0).contDiff).mul
    (hA.comp (planeCoordinate 1).contDiff)).smul contDiff_const

theorem hasCompactSupport_planarProductCrossingForm {φ A : ℝ → ℝ}
    (hφ : HasCompactSupport φ) (hA : HasCompactSupport A) :
    HasCompactSupport (planarProductCrossingForm φ A) := by
  let K : Set Plane := {p | p 0 ∈ tsupport φ ∧ p 1 ∈ tsupport A}
  let S : Fin 2 → Set ℝ := fun i => if i = 0 then tsupport φ else tsupport A
  have hφc : IsCompact (tsupport φ) := by simpa only [HasCompactSupport] using hφ
  have hAc : IsCompact (tsupport A) := by simpa only [HasCompactSupport] using hA
  have hK : IsCompact K := by
    have hPi : IsCompact (Set.pi univ S) := by
      apply isCompact_univ_pi
      intro i
      fin_cases i
      · simpa [S] using hφc
      · simpa [S] using hAc
    let H := PiLp.homeomorph 2 (fun _ : Fin 2 => ℝ)
    have hEq : H ⁻¹' Set.pi univ S = K := by
      ext p
      simp only [mem_preimage, Set.mem_pi, mem_univ, true_implies, K, mem_ofPred_eq]
      constructor
      · intro hp
        have hp₀ := hp 0
        have hp₁ := hp 1
        change p 0 ∈ tsupport φ at hp₀
        change p 1 ∈ tsupport A at hp₁
        exact ⟨hp₀, hp₁⟩
      · rintro ⟨hp₀, hp₁⟩ i
        fin_cases i
        · change p 0 ∈ tsupport φ
          exact hp₀
        · change p 1 ∈ tsupport A
          exact hp₁
    rw [← hEq]
    exact H.isCompact_preimage.mpr hPi
  have hsupp : Function.support (planarProductCrossingForm φ A) ⊆ K := by
    intro p hp
    have hφp : φ (p 0) ≠ 0 := by
      intro hz
      apply hp
      simp [planarProductCrossingForm, hz]
    have hAp : A (p 1) ≠ 0 := by
      intro hz
      apply hp
      simp [planarProductCrossingForm, hz]
    exact ⟨subset_tsupport φ hφp, subset_tsupport A hAp⟩
  exact hK.of_isClosed_subset isClosed_closure (closure_minimal hsupp hK.isClosed)

theorem planarProductCrossingForm_apply (φ A : ℝ → ℝ) (p v : Plane) :
    planarProductCrossingForm φ A p v = φ (p 0) * A (p 1) * v 0 := by
  simp [planarProductCrossingForm, planeCoordinate]

/-- The product crossing form has curl `-φ(x) A'(y)`. -/
theorem planarExteriorDerivativeCoefficient_planarProductCrossingForm
    {φ A : ℝ → ℝ} (hφ : ContDiff ℝ 1 φ) (hA : ContDiff ℝ 1 A) (p : Plane) :
    planarExteriorDerivativeCoefficient (planarProductCrossingForm φ A) p =
      -φ (p 0) * deriv A (p 1) := by
  have hx : HasFDerivAt (φ ∘ planeCoordinate 0)
      ((fderiv ℝ φ (p 0)).comp (planeCoordinate 0)) p := by
    exact (hφ.differentiable one_ne_zero (p 0)).hasFDerivAt.comp p
      (planeCoordinate 0).hasFDerivAt
  have hy : HasFDerivAt (A ∘ planeCoordinate 1)
      ((fderiv ℝ A (p 1)).comp (planeCoordinate 1)) p := by
    exact (hA.differentiable one_ne_zero (p 1)).hasFDerivAt.comp p
      (planeCoordinate 1).hasFDerivAt
  have hprod := hx.mul hy
  have hform : fderiv ℝ (planarProductCrossingForm φ A) p =
      (fderiv ℝ ((φ ∘ planeCoordinate 0) * (A ∘ planeCoordinate 1)) p).smulRight
        (planeCoordinate 0) := by
    rw [show planarProductCrossingForm φ A =
      (fun q => ((φ ∘ planeCoordinate 0) * (A ∘ planeCoordinate 1)) q •
        planeCoordinate 0) from rfl]
    rw [hprod.fderiv]
    exact (hprod.smul_const (planeCoordinate 0)).fderiv
  have hvertical := congrArg (fun L : Plane →L[ℝ] ℝ => L (coordinateVector 1)) hprod.fderiv
  have hvertical' :
      fderiv ℝ ((φ ∘ planeCoordinate 0) * (A ∘ planeCoordinate 1)) p
          (coordinateVector 1) = φ (p 0) * deriv A (p 1) := by
    simpa [planeCoordinate, coordinateVector, fderiv_apply_one_eq_deriv,
      mul_comm] using hvertical
  rw [planarExteriorDerivativeCoefficient, hform]
  simp only [ContinuousLinearMap.smulRight_apply]
  rw [hvertical']
  simp [planeCoordinate, coordinateVector]

theorem support_planarExteriorDerivativeCoefficient_planarProductCrossingForm_subset
    {φ A : ℝ → ℝ} (hφ : ContDiff ℝ 1 φ) (hA : ContDiff ℝ 1 A)
    {xLower xUpper yLower yUpper zLower zUpper : ℝ}
    (hφs : Function.support φ ⊆ Ioo xLower xUpper)
    (hAs : Function.support (deriv A) ⊆ Ioo yLower yUpper ∪ Ioo zLower zUpper) :
    Function.support
        (planarExteriorDerivativeCoefficient (planarProductCrossingForm φ A)) ⊆
      planarOpenRectangle xLower xUpper yLower yUpper ∪
        planarOpenRectangle xLower xUpper zLower zUpper := by
  intro p hp
  rw [Function.mem_support,
    planarExteriorDerivativeCoefficient_planarProductCrossingForm hφ hA] at hp
  have hφp : φ (p 0) ≠ 0 := fun hz => hp (by simp [hz])
  have hAp : deriv A (p 1) ≠ 0 := fun hz => hp (by simp [hz])
  have hx := hφs hφp
  rcases hAs hAp with hy | hz
  · exact Or.inl ⟨hx.1, hx.2, hy.1, hy.2⟩
  · exact Or.inr ⟨hx.1, hx.2, hz.1, hz.2⟩

/-- A product test form evaluates to one when its horizontal primitive jumps
once on a crossing window and the form vanishes on the complementary arcs. -/
theorem integral_planarProductCrossingForm_eq_one
    {F v : ℝ → Plane} {K C : ℝ≥0} (hF : LipschitzWith K F)
    (hv : ∀ᵐ t ∂(volume : Measure ℝ), HasDerivAt F (v t) t)
    (hI : IntervalIntegrable v volume 0 1)
    {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1)
    {φ A Θ : ℝ → ℝ} (hφ : ContDiff ℝ 1 φ) (hA : ContDiff ℝ 1 A)
    (hφc : HasCompactSupport φ) (hAc : HasCompactSupport A)
    (hΘ : LipschitzWith C Θ) (hΘ' : ∀ x, HasDerivAt Θ (φ x) x)
    (hlocal : ∀ t ∈ Icc a b, φ (F t 0) * A (F t 1) = φ (F t 0))
    (hleft : ∀ t ∈ Icc 0 a, φ (F t 0) * A (F t 1) = 0)
    (hright : ∀ t ∈ Icc b 1, φ (F t 0) * A (F t 1) = 0)
    (hjump : Θ (F b 0) - Θ (F a 0) = 1) :
    (∫ t in (0 : ℝ)..1, planarProductCrossingForm φ A (F t) (v t)) = 1 := by
  let ω := planarProductCrossingForm φ A
  let x : ℝ → ℝ := (planeCoordinate 0) ∘ F
  let g : ℝ → ℝ := Θ ∘ x
  have hcoord : LipschitzWith (‖planeCoordinate 0‖₊ * K) x :=
    (planeCoordinate 0).lipschitzWith.comp hF
  have hg : LipschitzWith (C * (‖planeCoordinate 0‖₊ * K)) g := hΘ.comp hcoord
  have hgd : ∀ᵐ t ∂(volume : Measure ℝ),
      HasDerivAt g (φ (F t 0) * v t 0) t := by
    filter_upwards [hv] with t ht
    have hxt : HasDerivAt x (v t 0) t := by
      exact (planeCoordinate 0).hasFDerivAt.comp_hasDerivAt t ht
    simpa only [g, x, Function.comp_apply, smul_eq_mul, mul_comm] using
      (hΘ' (F t 0)).scomp t hxt
  have hsub (s t : ℝ) (hs : 0 ≤ s) (hst : s ≤ t) (ht : t ≤ 1) :
      IntervalIntegrable v volume s t := by
    apply hI.mono_set
    rw [uIcc_of_le hst, uIcc_of_le (zero_le_one : (0 : ℝ) ≤ 1)]
    exact Icc_subset_Icc hs ht
  have hωdiff : ContDiff ℝ 1 ω := contDiff_planarProductCrossingForm hφ hA
  have hωcompact : HasCompactSupport ω :=
    hasCompactSupport_planarProductCrossingForm hφc hAc
  obtain ⟨M, hM⟩ := hωcompact.exists_bound_of_continuous hωdiff.continuous
  have hformInt (s t : ℝ) (hs : 0 ≤ s) (hst : s ≤ t) (ht : t ≤ 1) :
      IntervalIntegrable (fun r => ω (F r) (v r)) volume s t :=
    intervalIntegrable_form_velocity hF.continuous hωdiff.continuous hM
      (hsub s t hs hst ht)
  have hzeroLeft : (∫ t in (0 : ℝ)..a, ω (F t) (v t)) = 0 := by
    calc
      _ = ∫ _t in (0 : ℝ)..a, (0 : ℝ) := by
        apply intervalIntegral.integral_congr_ae
        filter_upwards with t ht
        rw [uIoc_of_le ha] at ht
        change planarProductCrossingForm φ A (F t) (v t) = 0
        rw [planarProductCrossingForm_apply, hleft t (Ioc_subset_Icc_self ht)]
        ring
      _ = 0 := intervalIntegral.integral_zero
  have hzeroRight : (∫ t in b..1, ω (F t) (v t)) = 0 := by
    calc
      _ = ∫ _t in b..(1 : ℝ), (0 : ℝ) := by
        apply intervalIntegral.integral_congr_ae
        filter_upwards with t ht
        rw [uIoc_of_le hb] at ht
        change planarProductCrossingForm φ A (F t) (v t) = 0
        rw [planarProductCrossingForm_apply, hright t (Ioc_subset_Icc_self ht)]
        ring
      _ = 0 := intervalIntegral.integral_zero
  have hlocalIntegral : (∫ t in a..b, ω (F t) (v t)) = 1 := by
    calc
      _ = ∫ t in a..b, deriv g t := by
        apply intervalIntegral.integral_congr_ae
        filter_upwards [hgd] with t ht htab
        rw [uIoc_of_le hab] at htab
        rw [planarProductCrossingForm_apply, hlocal t (Ioc_subset_Icc_self htab), ht.deriv]
      _ = g b - g a := integral_velocity_eq_endpoint_sub hg
        ((hg.ae_differentiableAt (μ := volume)).mono fun _ ht => ht.hasDerivAt)
        (intervalIntegrable_deriv_of_lipschitz hg a b)
      _ = 1 := by simpa only [g, x, Function.comp_apply, planeCoordinate, PiLp.proj_apply] using hjump
  have hsplit₁ := intervalIntegral.integral_add_adjacent_intervals
    (hformInt 0 a le_rfl ha (hab.trans hb)) (hformInt a b ha hab hb)
  have hsplit₂ := intervalIntegral.integral_add_adjacent_intervals
    (hformInt 0 b le_rfl (ha.trans hab) hb) (hformInt b 1 (ha.trans hab) hb le_rfl)
  calc
    _ = ((∫ t in (0 : ℝ)..a, ω (F t) (v t)) +
        ∫ t in a..b, ω (F t) (v t)) + ∫ t in b..1, ω (F t) (v t) := by
      rw [hsplit₁, hsplit₂]
    _ = 1 := by rw [hzeroLeft, hzeroRight, hlocalIntegral]; norm_num

private theorem norm_plane_le_abs_coordinates (x : Plane) : ‖x‖ ≤ |x 0| + |x 1| := by
  have hx : x 0 • coordinateVector 0 + x 1 • coordinateVector 1 = x := by
    ext i
    fin_cases i <;> simp [coordinateVector, PiLp.smul_apply, PiLp.add_apply]
  nth_rw 1 [← hx]
  calc
    _ ≤ ‖x 0 • coordinateVector 0‖ + ‖x 1 • coordinateVector 1‖ := norm_add_le _ _
    _ = _ := by simp [norm_smul, coordinateVector, Real.norm_eq_abs]

/-- One transverse passage provides a small rectangular window with
opposite endpoints, slope bound inside, and norm separation outside. -/
theorem exists_planar_crossing_window {F : ℝ → Plane} (hF : Continuous F) {s c : ℝ}
    (hs : 0 < s) (hs₁ : s < 1) (hc : 0 < c) (hZero : F s = 0)
    (hUnique : ∀ t ∈ Icc (0 : ℝ) 1, F t = 0 ↔ t = s)
    (hDeriv : HasDerivAt F (c • coordinateVector 0) s) :
    ∃ a b r : ℝ, 0 ≤ a ∧ a ≤ b ∧ b ≤ 1 ∧ 0 < r ∧ F a 0 < -r ∧ r < F b 0 ∧
      (∀ t ∈ Icc a b, |F t 1| ≤ |F t 0| / 2) ∧
      (∀ t ∈ Icc 0 a ∪ Icc b 1, 4 * r < ‖F t‖) := by
  obtain ⟨D, hD, hCone⟩ := exists_planar_transverse_cone hZero hDeriv hc
  let d := min (D / 2) (min (s / 2) ((1 - s) / 2))
  have hd : 0 < d := lt_min (by positivity) (lt_min (by positivity) (by linarith))
  have hdD : d < D := (min_le_left _ _).trans_lt (by linarith)
  have hds : d ≤ s / 2 := (min_le_right _ _).trans (min_le_left _ _)
  have hds' : d ≤ (1 - s) / 2 := (min_le_right _ _).trans (min_le_right _ _)
  let a := s - d
  let b := s + d
  have ha : 0 ≤ a := by dsimp [a]; linarith
  have hb : b ≤ 1 := by dsimp [b]; linarith
  have hab : a ≤ b := by dsimp [a, b]; linarith
  have hAbsA : |a - s| = d := by
    rw [show a - s = -d by dsimp [a]; ring, abs_neg, abs_of_pos hd]
  have hAbsB : |b - s| = d := by
    rw [show b - s = d by dsimp [b]; ring, abs_of_pos hd]
  have hxA : F a 0 < 0 := (hCone a (hAbsA ▸ hd) (hAbsA ▸ hdD)).1 (by dsimp [a]; linarith)
  have hxB : 0 < F b 0 := (hCone b (hAbsB ▸ hd) (hAbsB ▸ hdD)).2.1 (by dsimp [b]; linarith)
  obtain ⟨ρ, hρ, hSep⟩ := exists_norm_pos_on_complementary_crossing_arcs hF hs hs₁ hd hUnique
  let r := min (-F a 0 / 2) (min (F b 0 / 2) (ρ / 5))
  have hr : 0 < r := lt_min (by linarith) (lt_min (by linarith) (by positivity))
  have h₁ : r ≤ -F a 0 / 2 := min_le_left _ _
  have h₂ : r ≤ F b 0 / 2 := (min_le_right _ _).trans (min_le_left _ _)
  have h₃ : r ≤ ρ / 5 := (min_le_right _ _).trans (min_le_right _ _)
  refine ⟨a, b, r, ha, hab, hb, hr, by linarith, by linarith, ?_, ?_⟩
  · intro t ht
    by_cases he : t = s
    · subst t
      simp [hZero]
    have htD : |t - s| < D := (abs_le.mpr ⟨by have := ht.1; dsimp [a] at this; linarith,
      by have := ht.2; dsimp [b] at this; linarith⟩).trans_lt hdD
    exact (hCone t (abs_pos.mpr (sub_ne_zero.mpr he)) htD).2.2.le
  · intro t ht
    have hT := hSep t ht
    linarith

private theorem integral_planarProductCurl_rectangle {φ A : ℝ → ℝ}
    (hφ : ContDiff ℝ 1 φ) (hA : ContDiff ℝ 1 A) (x₀ x₁ y₀ y₁ : ℝ) :
    (∫ p in planarOpenRectangle x₀ x₁ y₀ y₁, planarExteriorDerivativeCoefficient
        (planarProductCrossingForm φ A) p) =
      -(∫ x in Ioo x₀ x₁, φ x) * ∫ y in Ioo y₀ y₁, deriv A y := by
  let e : (ℝ × ℝ) ≃ᵐ Plane :=
    (MeasurableEquiv.piFinTwo (fun _ => ℝ)).symm.trans (MeasurableEquiv.toLp 2 (Fin 2 → ℝ))
  have hE : MeasurePreserving e (volume : Measure (ℝ × ℝ)) volume :=
    (PiLp.volume_preserving_toLp (ι := Fin 2)).comp (volume_preserving_piFinTwo (fun _ => ℝ)).symm
  rw [← hE.setIntegral_preimage_emb e.measurableEmbedding]
  have hPre : e ⁻¹' planarOpenRectangle x₀ x₁ y₀ y₁ = Ioo x₀ x₁ ×ˢ Ioo y₀ y₁ := by
    ext p
    change (x₀ < p.1 ∧ p.1 < x₁ ∧ y₀ < p.2 ∧ p.2 < y₁) ↔
      (x₀ < p.1 ∧ p.1 < x₁) ∧ y₀ < p.2 ∧ p.2 < y₁
    tauto
  rw [hPre]
  simp_rw [planarExteriorDerivativeCoefficient_planarProductCrossingForm hφ hA]
  change (∫ p in Ioo x₀ x₁ ×ˢ Ioo y₀ y₁, -φ p.1 * deriv A p.2) = _
  calc
    _ = (∫ x in Ioo x₀ x₁, -φ x) * ∫ y in Ioo y₀ y₁, deriv A y :=
      setIntegral_prod_mul (μ := (volume : Measure ℝ)) (ν := (volume : Measure ℝ))
        (fun x => -φ x) (deriv A) (Ioo x₀ x₁) (Ioo y₀ y₁)
    _ = _ := by rw [integral_neg]

set_option maxHeartbeats 900000 in
/-- A regular transverse passage with unique preimage produces a unit
crossing test with two connected off-trace supports and opposite unit
curl integrals. -/
theorem exists_planar_unit_crossing_test
    {F v : ℝ → Plane} {K : ℝ≥0} (hF : LipschitzWith K F)
    (hv : ∀ᵐ t ∂(volume : Measure ℝ), HasDerivAt F (v t) t)
    (hInt : IntervalIntegrable v volume 0 1)
    {s c : ℝ} (hs : 0 < s) (hs₁ : s < 1) (hc : 0 < c) (hZero : F s = 0)
    (hUnique : ∀ t ∈ Icc (0 : ℝ) 1, F t = 0 ↔ t = s)
    (hDeriv : HasDerivAt F (c • coordinateVector 0) s) :
    ∃ (A B : Set Plane) (ω : Plane → Plane →L[ℝ] ℝ),
      IsOpen A ∧ IsOpen B ∧ IsConnected A ∧ IsConnected B ∧ Disjoint A B ∧
      A ⊆ (F '' Icc 0 1)ᶜ ∧ B ⊆ (F '' Icc 0 1)ᶜ ∧
      ContDiff ℝ 1 ω ∧ HasCompactSupport ω ∧
      (∫ t in (0 : ℝ)..1, ω (F t) (v t)) = 1 ∧
      Function.support (planarExteriorDerivativeCoefficient ω) ⊆ A ∪ B ∧
      (∫ x in A, planarExteriorDerivativeCoefficient ω x) = 1 ∧
      (∫ x in B, planarExteriorDerivativeCoefficient ω x) = -1 := by
  obtain ⟨a, b, r, ha, hab, hb, hr, hxa, hxb, hCone, hSep⟩ :=
    exists_planar_crossing_window hF.continuous hs hs₁ hc hZero hUnique hDeriv
  let ψ : ContDiffBump (0 : ℝ) := ⟨r / 2, r, by positivity, by linarith⟩
  let φ := ψ.normed (volume : Measure ℝ)
  let α : ContDiffBump (0 : ℝ) := ⟨r, 2 * r, hr, by linarith⟩
  let A₀ : ℝ → ℝ := α
  have hφ : ContDiff ℝ 1 φ := ψ.contDiff_normed
  have hφc : HasCompactSupport φ := ψ.hasCompactSupport_normed
  have hA : ContDiff ℝ 1 A₀ := α.contDiff
  have hAc : HasCompactSupport A₀ := α.hasCompactSupport
  have hφS : Function.support φ ⊆ Ioo (-r) r := by
    rw [show Function.support φ = Metric.ball (0 : ℝ) r from ψ.support_normed_eq]
    intro x hx
    rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs, abs_lt] at hx
    exact hx
  have hφ0 (x : ℝ) (hx : x ∉ Ioo (-r) r) : φ x = 0 :=
    Function.notMem_support.mp (fun h => hx (hφS h))
  have hA1 (y : ℝ) (hy : |y| ≤ r) : A₀ y = 1 := α.one_of_mem_closedBall (by
    simpa only [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs] using hy)
  have hA0 (y : ℝ) (hy : 2 * r ≤ |y|) : A₀ y = 0 := α.zero_of_le_dist (by
    simpa only [dist_zero_right, Real.norm_eq_abs] using hy)
  have hAS : Function.support (deriv A₀) ⊆ Ioo (r / 2) (3 * r) ∪ Ioo (-3 * r) (-r / 2) := by
    intro y hy
    by_contra h
    have hCases : |y| ≤ r / 2 ∨ 3 * r ≤ |y| := by
      by_cases hy0 : 0 ≤ y
      · rw [abs_of_nonneg hy0]
        by_contra! hc'
        exact h (Or.inl ⟨hc'.1, hc'.2⟩)
      · rw [abs_of_neg (lt_of_not_ge hy0)]
        by_contra! hc'
        exact h (Or.inr ⟨by linarith [hc'.2], by linarith [hc'.1]⟩)
    apply hy
    rcases hCases with hy₁ | hy₁
    · have hSmall : |y| < r := hy₁.trans_lt (by linarith)
      have hEq : A₀ =ᶠ[𝓝 y] (fun _ => (1 : ℝ)) :=
        ((isOpen_lt continuous_abs continuous_const).eventually_mem hSmall).mono fun x hx => hA1 x hx.le
      rw [hEq.deriv_eq, deriv_const]
    · have hBig : 2 * r < |y| := (by linarith : 2 * r < 3 * r).trans_le hy₁
      have hEq : A₀ =ᶠ[𝓝 y] (fun _ => (0 : ℝ)) :=
        ((isOpen_lt continuous_const continuous_abs).eventually_mem hBig).mono fun x hx => hA0 x hx.le
      rw [hEq.deriv_eq, deriv_const]
  let A := planarOpenRectangle (-r) r (r / 2) (3 * r)
  let B := planarOpenRectangle (-r) r (-3 * r) (-r / 2)
  have hAB : Disjoint A B := by
    refine disjoint_left.mpr fun x hxA hxB => ?_
    linarith [hxA.2.2.1, hxB.2.2.2]
  have hOff (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1)
      (hx : |F t 0| < r) (hy₁ : r / 2 < |F t 1|) (hy₂ : |F t 1| < 3 * r) : False := by
    by_cases hLoc : t ∈ Icc a b
    · linarith [hCone t hLoc]
    have hOut : t ∈ Icc 0 a ∪ Icc b 1 := by
      by_cases hlt : t < a
      · exact Or.inl ⟨ht.1, hlt.le⟩
      exact Or.inr ⟨(lt_of_not_ge (fun hh => hLoc ⟨le_of_not_gt hlt, hh⟩)).le, ht.2⟩
    have hNorm := norm_plane_le_abs_coordinates (F t)
    linarith [hSep t hOut]
  have hAOff : A ⊆ (F '' Icc 0 1)ᶜ := by
    rintro x hx ⟨t, ht, rfl⟩
    have hx₀ : |F t 0| < r := abs_lt.mpr ⟨hx.1, hx.2.1⟩
    have hy₀ : 0 < F t 1 := (by positivity : 0 < r / 2).trans hx.2.2.1
    exact hOff t ht hx₀ (by rw [abs_of_pos hy₀]; exact hx.2.2.1) (by rw [abs_of_pos hy₀]; exact hx.2.2.2)
  have hBOff : B ⊆ (F '' Icc 0 1)ᶜ := by
    rintro x hx ⟨t, ht, rfl⟩
    have hx₀ : |F t 0| < r := abs_lt.mpr ⟨hx.1, hx.2.1⟩
    have hy₀ : F t 1 < 0 := hx.2.2.2.trans (by linarith)
    exact hOff t ht hx₀ (by rw [abs_of_neg hy₀]; linarith [hx.2.2.2])
      (by rw [abs_of_neg hy₀]; linarith [hx.2.2.1])
  let Θ (x : ℝ) := ∫ t in (0 : ℝ)..x, φ t
  have hΘ' (x : ℝ) : HasDerivAt Θ (φ x) x :=
    intervalIntegral.integral_hasDerivAt_right (hφ.continuous.intervalIntegrable _ _)
      hφ.continuous.stronglyMeasurable.stronglyMeasurableAtFilter hφ.continuous.continuousAt
  obtain ⟨M, hM⟩ := hφc.exists_bound_of_continuous hφ.continuous
  have hM₀ : 0 ≤ M := (norm_nonneg (φ 0)).trans (hM 0)
  have hΘ : LipschitzWith M.toNNReal Θ := by
    apply lipschitzWith_of_nnnorm_deriv_le (fun x => (hΘ' x).differentiableAt)
    intro x
    apply NNReal.coe_le_coe.mp
    rw [coe_nnnorm, Real.coe_toNNReal _ hM₀, (hΘ' x).deriv]
    exact hM x
  have hφInt : (∫ x in Ioo (-r) r, φ x) = 1 := by
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero hφ0]
    exact ψ.integral_normed
  have hJump : Θ (F b 0) - Θ (F a 0) = 1 := by
    have hEq := intervalIntegral.integral_add_adjacent_intervals
      (hφ.continuous.intervalIntegrable (μ := (volume : Measure ℝ)) (0 : ℝ) (F a 0))
      (hφ.continuous.intervalIntegrable (μ := (volume : Measure ℝ)) (F a 0) (F b 0))
    have hFull : (∫ x in F a 0..F b 0, φ x) = 1 := by
      rw [intervalIntegral.integral_of_le (by linarith : F a 0 ≤ F b 0),
        setIntegral_eq_integral_of_forall_compl_eq_zero]
      · exact ψ.integral_normed
      · intro x hx
        exact hφ0 x (fun hh => hx ⟨hxa.trans hh.1, hh.2.le.trans hxb.le⟩)
    change (∫ t in (0 : ℝ)..F b 0, φ t) - (∫ t in (0 : ℝ)..F a 0, φ t) = 1
    linarith [hEq, hFull]
  have hLocal (t : ℝ) (ht : t ∈ Icc a b) : φ (F t 0) * A₀ (F t 1) = φ (F t 0) := by
    by_cases he : φ (F t 0) = 0
    · simp [he]
    have hX := hφS he
    have hY : |F t 1| ≤ r := by linarith [hCone t ht, abs_lt.mpr hX]
    rw [hA1 _ hY, mul_one]
  have hOuter (t : ℝ) (ht : t ∈ Icc 0 a ∪ Icc b 1) : φ (F t 0) * A₀ (F t 1) = 0 := by
    by_contra he
    have hX := hφS (left_ne_zero_of_mul he)
    have hY : |F t 1| < 2 * r := lt_of_not_ge (fun hy => right_ne_zero_of_mul he (hA0 _ hy))
    have hNorm := norm_plane_le_abs_coordinates (F t)
    linarith [hSep t ht, abs_lt.mpr hX]
  let ω := planarProductCrossingForm φ A₀
  have hDerivInt (l u : ℝ) (hlu : l ≤ u) : (∫ y in Ioo l u, deriv A₀ y) = A₀ u - A₀ l := by
    rw [restrict_Ioo_eq_restrict_Ioc, ← intervalIntegral.integral_of_le hlu]
    exact intervalIntegral.integral_deriv_eq_sub (fun y _ => hA.differentiable one_ne_zero y)
      ((hA.continuous_deriv le_rfl).intervalIntegrable _ _)
  refine ⟨A, B, ω, isOpen_planarOpenRectangle _ _ _ _, isOpen_planarOpenRectangle _ _ _ _,
    isConnected_planarOpenRectangle (by linarith) (by linarith), isConnected_planarOpenRectangle (by linarith) (by linarith),
    hAB, hAOff, hBOff, contDiff_planarProductCrossingForm hφ hA,
    hasCompactSupport_planarProductCrossingForm hφc hAc, ?_, ?_, ?_, ?_⟩
  · exact integral_planarProductCrossingForm_eq_one hF hv hInt ha hab hb hφ hA hφc hAc hΘ hΘ'
      hLocal (fun t ht => hOuter t (Or.inl ht)) (fun t ht => hOuter t (Or.inr ht)) hJump
  · exact support_planarExteriorDerivativeCoefficient_planarProductCrossingForm_subset hφ hA hφS hAS
  · rw [show A = planarOpenRectangle (-r) r (r / 2) (3 * r) from rfl,
      integral_planarProductCurl_rectangle hφ hA, hφInt, hDerivInt _ _ (by linarith),
      hA0 (3 * r) (by rw [abs_of_pos (by positivity)]; linarith),
      hA1 (r / 2) (by rw [abs_of_pos (by positivity)]; linarith)]
    norm_num
  · rw [show B = planarOpenRectangle (-r) r (-3 * r) (-r / 2) from rfl,
      integral_planarProductCurl_rectangle hφ hA, hφInt, hDerivInt _ _ (by linarith),
      hA0 (-3 * r) (by rw [abs_of_neg (by linarith)]; linarith),
      hA1 (-r / 2) (by rw [abs_of_neg (by linarith)]; linarith)]
    norm_num

end MinMax.FlatTorus
