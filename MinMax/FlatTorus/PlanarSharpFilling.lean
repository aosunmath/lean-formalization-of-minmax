import MinMax.FlatTorus.PlanarCurlPrimitive
import MinMax.FlatTorus.PlanarLipschitzEnergy
import MinMax.FlatTorus.PlanarPolygonApproximation
import Mathlib.Analysis.Normed.Lp.SmoothApprox
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# Sharp mass bounds for planar integer fillings

Bounded smooth scalar tests recover the mass of an integrable density.
A curl primitive turns the sharp line-integral estimate into a mass
bound for the integer filling with that boundary.
-/

namespace MinMax.FlatTorus

open Filter MeasureTheory Real Set
open scoped ENNReal Interval NNReal

set_option maxHeartbeats 650000 in
/-- Bounded compactly supported smooth tests detect the full mass of a
real planar density. -/
theorem norm_planarDensity_le_of_compact_smooth_tests (U : Lp ℝ 1 (volume : Measure Plane)) {B : ℝ}
    (hB : ∀ φ : Plane → ℝ, ContDiff ℝ 1 φ → HasCompactSupport φ → (∀ x, |φ x| ≤ 1) →
      |∫ x, U x * φ x| ≤ B) : ‖U‖ ≤ B := by
  let V : Measure Plane := volume
  let ρ (x : Plane) := ‖U x‖ₑ
  let μ := V.withDensity ρ
  have hU : Integrable U V := L1.integrable_coeFn U
  have : IsFiniteMeasure μ := isFiniteMeasure_withDensity ((hasFiniteIntegral_iff_enorm.mp hU.2).ne)
  have hρ : AEMeasurable ρ V := hU.aestronglyMeasurable.enorm
  have hInt (f : Plane → ℝ) : (∫ x, f x ∂μ) = ∫ x, |U x| * f x := by
    have h := integral_withDensity_eq_integral_toReal_smul₀ hρ
      (Eventually.of_forall fun _ => enorm_lt_top) f
    simpa only [μ, ρ, toReal_enorm, Real.norm_eq_abs, smul_eq_mul] using h
  let q (x : Plane) : ℝ := if 0 ≤ U x then 1 else -1
  have hUμ : AEStronglyMeasurable U μ := hU.aestronglyMeasurable.mono_ac (withDensity_absolutelyContinuous _ _)
  have hqMeas {ν : Measure Plane} (h : AEMeasurable U ν) : AEStronglyMeasurable q ν := by
    let q' (x : Plane) : ℝ := if 0 ≤ h.mk U x then 1 else -1
    have hq' : Measurable q' := Measurable.ite
      (measurableSet_le measurable_const h.measurable_mk) measurable_const measurable_const
    apply hq'.aestronglyMeasurable.congr
    filter_upwards [h.ae_eq_mk] with x hx
    change U x = h.mk U x at hx
    simp only [q, q', hx]
  have hqμ : AEStronglyMeasurable q μ := hqMeas hUμ.aemeasurable
  have hq (x : Plane) : |q x| = 1 := by unfold q; split <;> norm_num
  have hadd (x : Plane) : U x * q x = |U x| := by
    unfold q
    split_ifs with h
    · rw [mul_one, abs_of_nonneg h]
    · rw [mul_neg_one, abs_of_neg (lt_of_not_ge h)]
  have hsin (x : Plane) : sin ((π / 2) * q x) = q x := by
    unfold q
    split <;> simp [sin_pi_div_two]
  have hqLp : MemLp q 1 μ :=
    (memLp_top_of_bound hqμ 1 (Eventually.of_forall fun x => by rw [Real.norm_eq_abs, hq])).mono_exponent le_top
  let Q := hqLp.toLp q
  apply le_of_forall_pos_le_add
  intro δ hδ
  have hπ : 0 < π / 2 := by positivity
  have hε : 0 < δ / (π / 2) := div_pos hδ hπ
  obtain ⟨G, ⟨g, hg, hgS, hgc⟩, hdist⟩ :=
    (Lp.dense_hasCompactSupport_contDiff (E := Plane) (F := ℝ) (μ := μ) (p := 1) (by simp)).exists_dist_lt Q hε
  have herr : (∫ x, |q x - g x| ∂μ) < δ / (π / 2) := by
    have hcoe : (⇑(Q - G) : Plane → ℝ) =ᵐ[μ] fun x => q x - g x :=
      (Lp.coeFn_sub _ _).trans (hqLp.coeFn_toLp.sub hg)
    have he : (∫ x, |q x - g x| ∂μ) = dist Q G := by
      rw [dist_eq_norm, L1.norm_eq_integral_norm]
      apply integral_congr_ae
      filter_upwards [hcoe.symm] with x hx
      change q x - g x = (Q - G) x at hx
      exact (congrArg abs hx).trans (Real.norm_eq_abs _).symm
    rwa [he]
  let φ (x : Plane) := sin ((π / 2) * g x)
  have hg₁ : ContDiff ℝ 1 g := hgc.of_le (by simp)
  have hφ : ContDiff ℝ 1 φ := contDiff_sin.comp (contDiff_const.mul hg₁)
  have hφS : HasCompactSupport φ := hgS.comp_left (g := fun t => sin ((π / 2) * t)) (by simp)
  have hφ₁ (x : Plane) : |φ x| ≤ 1 := abs_sin_le_one _
  have hφerr (x : Plane) : |q x - φ x| ≤ (π / 2) * |q x - g x| := by
    calc
      _ = |sin ((π / 2) * q x) - φ x| := by rw [hsin]
      _ ≤ |(π / 2) * q x - (π / 2) * g x| := abs_sin_sub_sin_le _ _
      _ = _ := by rw [← mul_sub, abs_mul, abs_of_pos hπ]
  have hgI : Integrable g μ := (L1.integrable_coeFn G).congr hg
  have hBound (f : Plane → ℝ) (hf : AEStronglyMeasurable f V) (hf₁ : ∀ x, |f x| ≤ 1) :
      Integrable (fun x => U x * f x) V := by
    apply hU.norm.mono' (hU.aestronglyMeasurable.mul hf)
    exact Eventually.of_forall fun x => by
      change ‖U x * f x‖ ≤ ‖U x‖
      rw [norm_mul, Real.norm_eq_abs (f x)]
      exact mul_le_of_le_one_right (norm_nonneg _) (hf₁ x)
  have hqI : Integrable (fun x => U x * q x) V := hBound q (hqMeas hU.aemeasurable) (fun x => (hq x).le)
  have hφI := hBound φ hφ.continuous.aestronglyMeasurable hφ₁
  have hdiff : ‖U‖ - (∫ x, U x * φ x) = ∫ x, U x * (q x - φ x) := by
    rw [L1.norm_eq_integral_norm]
    simp_rw [mul_sub]
    rw [integral_sub hqI hφI]
    simp only [hadd, Real.norm_eq_abs]
    rfl
  have hnorm : (∫ x, |U x * (q x - φ x)|) ≤ δ := by
    simp_rw [abs_mul]
    rw [← hInt (fun x => |q x - φ x|)]
    calc
      _ ≤ ∫ x, (π / 2) * |q x - g x| ∂μ := by
        apply integral_mono_of_nonneg (Eventually.of_forall fun _ => abs_nonneg _)
          (((memLp_one_iff_integrable.mp hqLp).sub hgI).abs.const_mul _)
        exact Eventually.of_forall hφerr
      _ ≤ δ := by
        rw [integral_const_mul, ← le_div_iff₀' hπ]
        exact herr.le
  have hsmall : ‖U‖ - (∫ x, U x * φ x) ≤ δ := by
    rw [hdiff]
    have h := norm_integral_le_integral_norm (μ := V) (fun x => U x * (q x - φ x))
    simp only [Real.norm_eq_abs] at h
    exact (le_abs_self _).trans (h.trans hnorm)
  have htest := (le_abs_self (∫ x, U x * φ x)).trans (hB φ hφ hφS hφ₁)
  linarith

/-- Bounded smooth tests detect the full mass of a real planar density. -/
theorem norm_planarDensity_le_of_smooth_tests (U : Lp ℝ 1 (volume : Measure Plane)) {B : ℝ}
    (hB : ∀ φ : Plane → ℝ, ContDiff ℝ 1 φ → (∀ x, |φ x| ≤ 1) →
      |∫ x, U x * φ x| ≤ B) : ‖U‖ ≤ B :=
  norm_planarDensity_le_of_compact_smooth_tests U fun φ hφ _ hφ₁ => hB φ hφ hφ₁

/-- The mass of any integrable planar density with a Lipschitz loop as
distributional boundary satisfies the sharp squared Lipschitz bound. -/
theorem norm_planarDensity_le_sq_lipschitz_of_boundary {F v : ℝ → Plane} {K : ℝ≥0}
    (hF : LipschitzWith K F) (hclosed : F 0 = F 1)
    (hv : ∀ᵐ t ∂(volume : Measure ℝ), HasDerivAt F (v t) t)
    (hI : IntervalIntegrable v volume 0 1) (U : Lp ℝ 1 (volume : Measure Plane))
    (hbd : ∀ ω : Plane → Plane →L[ℝ] ℝ, ContDiff ℝ 1 ω →
      (∫ x, U x * planarExteriorDerivativeCoefficient ω x) = ∫ t in (0 : ℝ)..1, ω (F t) (v t)) :
    ‖U‖ ≤ (K : ℝ)^2 / (4 * π) := by
  apply norm_planarDensity_le_of_smooth_tests U
  intro φ hφ hφ₁
  obtain ⟨ω, hω, hcurl⟩ := exists_planarForm_curl_eq hφ
  calc
    _ = |∫ t in (0 : ℝ)..1, ω (F t) (v t)| := by rw [← hcurl, hbd _ hω]
    _ ≤ (1 : ℝ) / (4 * π) * (K : ℝ)^2 :=
      abs_lipschitzLoop_eval_le_sq_lipschitz hF hclosed.symm hv hI hω (by simpa only [hcurl] using hφ₁)
    _ = _ := by ring

/-- Every closed Lipschitz planar path has an integer filling with the
sharp squared Lipschitz bound on the unit parameter interval. -/
theorem exists_integral_planar_filling_of_closed_lipschitz_sharp {F v : ℝ → Plane} {K : ℝ≥0}
    (hF : LipschitzWith K F) (hclosed : F 0 = F 1)
    (hv : ∀ᵐ t ∂(volume : Measure ℝ), HasDerivAt F (v t) t)
    (hI : IntervalIntegrable v volume 0 1) :
    ∃ U : Lp ℝ 1 (volume : Measure Plane), (∀ᵐ x ∂(volume : Measure Plane), ∃ k : ℤ, U x = k) ∧
      ‖U‖ ≤ (K : ℝ)^2 / (4 * π) ∧
      (∀ᵐ x ∂(volume : Measure Plane), x ∉ Metric.closedBall (F 0) K → U x = 0) ∧
      ∀ ω : Plane → Plane →L[ℝ] ℝ, ContDiff ℝ 1 ω →
        (∫ x, U x * planarExteriorDerivativeCoefficient ω x) = ∫ t in (0 : ℝ)..1, ω (F t) (v t) := by
  obtain ⟨U, hU, _, hs, hbd⟩ := exists_integral_planar_filling_of_closed_lipschitz hF hclosed hv hI
  exact ⟨U, hU, norm_planarDensity_le_sq_lipschitz_of_boundary hF hclosed hv hI U hbd, hs, hbd⟩

end MinMax.FlatTorus
