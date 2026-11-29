import MinMax.FlatTorus.TorusIntegerThresholdCoarea
import Mathlib.MeasureTheory.Function.LpSpace.InfiniteSum

/-!
# Layer-cake expansion of integral densities in L¹

Subtract the threshold of zero at each level. The terms then have the
sign of the density and the sum of their absolute values is its absolute
value. The centered terms converge in L¹ and have the same boundary as
the corresponding superlevel indicators.
-/

namespace MinMax.FlatTorus

open Filter MeasureTheory Set
open scoped ENNReal Topology

variable {basis : LatticeBasis}

private theorem monotone_thresholdIndicator (t : ℝ) : Monotone (fun x => thresholdIndicator x t) := by
  intro x y hxy
  by_cases hx : t < x
  · simp [thresholdIndicator, hx, hx.trans_le hxy]
  · by_cases hy : t < y <;> simp [thresholdIndicator, hx, hy]

private theorem tsum_enorm_thresholdIndicator_sub_zero (k : ℤ) :
    (∑' i : ℤ, ‖thresholdIndicator (k : ℝ) i - thresholdIndicator 0 i‖ₑ) = ‖(k : ℝ)‖ₑ := by
  rw [← lintegral_intFloor (fun i => ‖thresholdIndicator (k : ℝ) i - thresholdIndicator 0 i‖ₑ)]
  calc
    _ = ∫⁻ t : ℝ, ‖thresholdIndicator (k : ℝ) t - thresholdIndicator 0 t‖ₑ := by
      apply lintegral_congr
      intro t
      have hZero : thresholdIndicator 0 (⌊t⌋ : ℤ) = thresholdIndicator 0 t := by
        simpa only [Int.cast_zero] using thresholdIndicator_intCast_floor 0 t
      rw [thresholdIndicator_intCast_floor, hZero]
    _ = _ := by simpa only [sub_zero] using lintegral_enorm_thresholdIndicator_sub (k : ℝ) 0

private theorem tsum_thresholdIndicator_sub_zero (k : ℤ) :
    (∑' i : ℤ, (thresholdIndicator (k : ℝ) i - thresholdIndicator 0 i)) = (k : ℝ) := by
  let f (i : ℤ) := thresholdIndicator (k : ℝ) i - thresholdIndicator 0 i
  have hE : (∑' i, ‖f i‖ₑ) = ‖(k : ℝ)‖ₑ := tsum_enorm_thresholdIndicator_sub_zero k
  have hReal : (∑' i, |f i|) = |(k : ℝ)| := by
    have h := congrArg ENNReal.toReal hE
    rw [ENNReal.tsum_toReal_eq (fun _ => enorm_ne_top)] at h
    simpa only [toReal_enorm, Real.norm_eq_abs] using h
  by_cases h : (0 : ℝ) ≤ k
  · have hN (i : ℤ) : 0 ≤ f i := sub_nonneg.mpr (monotone_thresholdIndicator i h)
    simpa only [abs_of_nonneg h, abs_of_nonneg (hN _)] using hReal
  · have h' : (k : ℝ) ≤ 0 := (lt_of_not_ge h).le
    have hN (i : ℤ) : f i ≤ 0 := sub_nonpos.mpr (monotone_thresholdIndicator i h')
    simp only [abs_of_nonpos h', abs_of_nonpos (hN _), tsum_neg] at hReal
    exact neg_injective hReal

/-- The threshold indicator centered at the threshold of the zero density. -/
noncomputable def centeredDensityThreshold (u : Lp ℝ 1 (latticeProbability basis)) (k : ℤ) :
    Lp ℝ 1 (latticeProbability basis) :=
  (densityThresholdFilling u k).val - Lp.const 1 (latticeProbability basis) (thresholdIndicator 0 k)

theorem coeFn_centeredDensityThreshold (u : Lp ℝ 1 (latticeProbability basis)) (k : ℤ) :
    (⇑(centeredDensityThreshold u k) : Torus basis → ℝ) =ᵐ[latticeProbability basis]
      fun x => thresholdIndicator (u x) k - thresholdIndicator 0 k := by
  let c := thresholdIndicator 0 k
  let v := (densityThresholdFilling u k).val
  filter_upwards [Lp.coeFn_sub v (Lp.const 1 (latticeProbability basis) c),
    coeFn_densityThresholdFilling u (k : ℝ), Lp.coeFn_const (p := 1) (μ := latticeProbability basis) c]
    with x hx hv hc
  change centeredDensityThreshold u k x = _ at hx
  rw [hx]
  change v x - Lp.const 1 (latticeProbability basis) c x = _
  exact congrArg₂ (· - ·) hv hc

set_option maxHeartbeats 700000 in
/-- The centered layer-cake series converges absolutely in `L¹` to the integer density. -/
theorem hasSum_centeredDensityThreshold (u : Lp ℝ 1 (latticeProbability basis))
    (hu : ∀ᵐ x ∂latticeProbability basis, ∃ k : ℤ, u x = k) :
    HasSum (centeredDensityThreshold u) u := by
  let μ := latticeProbability basis
  let f := centeredDensityThreshold u
  have hAe : ∀ᵐ x ∂μ, ∀ i : ℤ, f i x = thresholdIndicator (u x) i - thresholdIndicator 0 i :=
    ae_all_iff.mpr (coeFn_centeredDensityThreshold u)
  have hI (i : ℤ) : ‖f i‖ₑ = ∫⁻ x, ‖f i x‖ₑ ∂μ := by
    rw [Lp.enorm_def, eLpNorm_one_eq_lintegral_enorm (Lp.aestronglyMeasurable (f i))]
  have hNorm : (∑' i, ‖f i‖ₑ) ≠ ⊤ := by
    simp_rw [hI]
    rw [← lintegral_tsum (fun i => (Lp.aestronglyMeasurable (f i)).enorm)]
    have he : (∫⁻ x, ∑' i, ‖f i x‖ₑ ∂μ) = ∫⁻ x, ‖u x‖ₑ ∂μ := by
      apply lintegral_congr_ae
      filter_upwards [hAe, hu] with x hx ⟨k, hk⟩
      simp only [hx, hk, tsum_enorm_thresholdIndicator_sub_zero]
    rw [he]
    exact (L1.integrable_coeFn u).2.ne
  have hFund : (∑' i, f i) = u := by
    apply Lp.ext
    filter_upwards [Lp.coeFn_tsum hNorm, hAe, hu] with x hsum hx ⟨k, hk⟩
    rw [hsum]
    simp only [hx, hk, tsum_thresholdIndicator_sub_zero]
  change HasSum f u
  rw [← hFund]
  exact (Summable.of_enorm hNorm).hasSum

/-- Centering a threshold by a constant preserves its boundary functional. -/
theorem densityBoundaryTrace_centeredDensityThreshold (u : Lp ℝ 1 (latticeProbability basis)) (k : ℤ) :
    densityBoundaryTrace basis (centeredDensityThreshold u k) =
      densityBoundaryTrace basis (densityThresholdFilling u k).val :=
  densityBoundaryTrace_sub_const _ _

end MinMax.FlatTorus
