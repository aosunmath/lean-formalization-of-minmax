import MinMax.FlatTorus.AffineThresholdIntegral
import MinMax.FlatTorus.TorusAffineHeight
import Mathlib.MeasureTheory.Function.Floor

/-!
# Integer thresholds for an affine lift on the torus

The affine height has integer increments along the lattice. Subtracting
it from the rounded lift therefore leaves a periodic real density. Its
difference from the reference sawtooth is integer-valued.
-/

namespace MinMax.FlatTorus

open Filter MeasureTheory Set
open scoped ENNReal

variable {basis : LatticeBasis}

/-- Round the lifted height with phase `s`, then remove its linear part.
The constant makes the rounding exact for integer heights at phases in `(0,1)`. -/
noncomputable def affineThresholdValue (z : lattice basis) (f : C(Torus basis, ℝ)) (s : ℝ)
    (q : Torus basis) : ℝ :=
  let w := latticeSawtoothFunction basis (z : Plane) q
  (⌊f q - w - s⌋ : ℝ) + 1 + w

theorem measurable_affineThresholdValue (z : lattice basis) (f : C(Torus basis, ℝ)) (s : ℝ) :
    Measurable (affineThresholdValue z f s) := by
  have h := measurable_latticeSawtoothFunction basis (z : Plane)
  exact (((measurable_of_countable (fun k : ℤ => (k : ℝ))).comp
    (((f.continuous.measurable.sub h).sub measurable_const).floor)).add measurable_const).add h

theorem measurable_affineThresholdValue_uncurry (z : lattice basis) (f : C(Torus basis, ℝ)) :
    Measurable (Function.uncurry (affineThresholdValue z f)) := by
  have hw := (measurable_latticeSawtoothFunction basis (z : Plane)).comp
    (measurable_snd : Measurable (Prod.snd : ℝ × Torus basis → Torus basis))
  have hf := f.continuous.measurable.comp (measurable_snd : Measurable (Prod.snd : ℝ × Torus basis → Torus basis))
  exact (((measurable_of_countable (fun k : ℤ => (k : ℝ))).comp
    ((hf.sub hw).sub measurable_fst).floor).add measurable_const).add hw

/-- The threshold has the expected lift at every point of the covering plane. -/
theorem affineThresholdValue_coe (z : lattice basis) (f : C(Torus basis, ℝ)) (s : ℝ) (p : Plane) :
    affineThresholdValue z f s (p : Torus basis) =
      (⌊f (p : Torus basis) + latticeHeight z p - s⌋ : ℝ) + 1 - latticeHeight z p := by
  obtain ⟨k, hk⟩ := exists_integer_latticeSawtoothFunction_add_latticeHeight z p
  let w := latticeSawtoothFunction basis (z : Plane) (p : Torus basis)
  change w + latticeHeight z p = k at hk
  change (⌊f (p : Torus basis) - w - s⌋ : ℝ) + 1 + w = _
  have he : f (p : Torus basis) - w - s = f (p : Torus basis) + latticeHeight z p - s - (k : ℝ) := by
    linarith only [hk]
  rw [he, Int.floor_sub_intCast, Int.cast_sub]
  linarith only [hk]

/-- The reference correction turns every threshold into an integer density. -/
theorem exists_integer_affineThresholdValue_sub_sawtooth (z : lattice basis) (f : C(Torus basis, ℝ))
    (s : ℝ) (q : Torus basis) :
    ∃ k : ℤ, affineThresholdValue z f s q - latticeSawtoothFunction basis (z : Plane) q = k := by
  let w := latticeSawtoothFunction basis (z : Plane) q
  refine ⟨⌊f q - w - s⌋ + 1, ?_⟩
  change (⌊f q - w - s⌋ : ℝ) + 1 + w - w = _
  push_cast
  ring

theorem abs_affineThresholdValue_sub_le (z : lattice basis) (f : C(Torus basis, ℝ)) (s : ℝ) (q : Torus basis) :
    |affineThresholdValue z f s q - f q| ≤ |s| + 1 := by
  let w := latticeSawtoothFunction basis (z : Plane) q
  have h₁ := Int.floor_le (f q - w - s)
  have h₂ := Int.lt_floor_add_one (f q - w - s)
  apply abs_le.mpr
  change -(|s| + 1) ≤ (⌊f q - w - s⌋ : ℝ) + 1 + w - f q ∧
    (⌊f q - w - s⌋ : ℝ) + 1 + w - f q ≤ |s| + 1
  constructor
  · linarith only [h₂, le_abs_self s]
  · linarith only [h₁, neg_le_abs s]

/-- The rounded affine lift viewed as an integrable torus density. -/
noncomputable def affineThresholdDensity (z : lattice basis) (f : C(Torus basis, ℝ)) (s : ℝ) :
    Lp ℝ 1 (latticeArea basis) := by
  apply MemLp.toLp (f := affineThresholdValue z f s)
  apply (memLp_one_iff_integrable).mpr
  refine Integrable.of_bound (measurable_affineThresholdValue z f s).aestronglyMeasurable (|s| + 1 + ‖f‖) ?_
  refine Filter.Eventually.of_forall fun q => ?_
  calc
    ‖affineThresholdValue z f s q‖ ≤ ‖affineThresholdValue z f s q - f q‖ + ‖f q‖ :=
      by simpa only [sub_add_cancel] using norm_add_le (affineThresholdValue z f s q - f q) (f q)
    _ ≤ |s| + 1 + ‖f‖ := add_le_add (by rw [Real.norm_eq_abs]; exact abs_affineThresholdValue_sub_le z f s q)
      (f.norm_coe_le_norm q)

theorem ae_affineThresholdDensity (z : lattice basis) (f : C(Torus basis, ℝ)) (s : ℝ) :
    affineThresholdDensity z f s =ᵐ[latticeArea basis] affineThresholdValue z f s :=
  MemLp.coeFn_toLp _

/-- A common integer correction cancels from the averaged difference of two affine thresholds. -/
theorem integral_abs_affineThresholdValue_difference (z : lattice basis) (f g : C(Torus basis, ℝ))
    (q : Torus basis) :
    (∫ s in (0 : ℝ)..1, |affineThresholdValue z f s q - affineThresholdValue z g s q|) = |f q - g q| := by
  let w := latticeSawtoothFunction basis (z : Plane) q
  have hCancel (s : ℝ) : affineThresholdValue z f s q - affineThresholdValue z g s q =
      (⌊(f q - w) - s⌋ : ℝ) - (⌊(g q - w) - s⌋ : ℝ) := by
    change (⌊f q - w - s⌋ : ℝ) + 1 + w - ((⌊g q - w - s⌋ : ℝ) + 1 + w) = _
    ring
  simp_rw [hCancel]
  rw [integral_abs_floor_sub_difference_unit, sub_sub_sub_cancel_right]

private theorem floor_intCast_sub_of_mem_Ioc (k : ℤ) {s : ℝ} (hs : s ∈ Ioc 0 1) :
    ⌊(k : ℝ) - s⌋ = k - 1 := by
  apply Int.floor_eq_iff.mpr
  push_cast
  exact ⟨by linarith [hs.2], by linarith [hs.1]⟩

private theorem lintegral_affineThresholdValue_sub_integer (z : lattice basis) (f : C(Torus basis, ℝ))
    (q : Torus basis) (a : ℝ) (ha : ∃ k : ℤ, a - latticeSawtoothFunction basis (z : Plane) q = k) :
    (∫⁻ s, ENNReal.ofReal |affineThresholdValue z f s q - a| ∂(volume.restrict (Ioc 0 1))) =
      ENNReal.ofReal |f q - a| := by
  let w := latticeSawtoothFunction basis (z : Plane) q
  let μ : Measure ℝ := volume.restrict (Ioc 0 1)
  obtain ⟨k, hk⟩ := ha
  have he (s : ℝ) (hs : s ∈ Ioc 0 1) : |affineThresholdValue z f s q - a| =
      |(⌊f q - w - s⌋ : ℝ) - (⌊a - w - s⌋ : ℝ)| := by
    change |(⌊f q - w - s⌋ : ℝ) + 1 + w - a| = _
    change a - w = (k : ℝ) at hk
    rw [hk, floor_intCast_sub_of_mem_Ioc k hs, Int.cast_sub, Int.cast_one]
    congr 1
    linarith only [hk]
  have hAe : ∀ᵐ s ∂μ, |affineThresholdValue z f s q - a| =
      |(⌊f q - w - s⌋ : ℝ) - (⌊a - w - s⌋ : ℝ)| :=
    (ae_restrict_mem measurableSet_Ioc).mono he
  rw [lintegral_congr_ae (hAe.mono fun _ h => congrArg ENNReal.ofReal h),
    ← ofReal_integral_eq_lintegral_ofReal (intervalIntegrable_abs_floor_sub_difference _ _ 0 1).1
      (Eventually.of_forall fun _ => abs_nonneg _), ← intervalIntegral.integral_of_le zero_le_one,
    integral_abs_floor_sub_difference_unit, sub_sub_sub_cancel_right]

/-- The mean `L¹` rounding error is the pre-rounding distance from an
integral density corrected by the reference sawtooth. -/
theorem lintegral_affineThresholdDensity_dist (z : lattice basis) (f : C(Torus basis, ℝ))
    (u : Lp ℝ 1 (latticeArea basis))
    (hu : ∀ᵐ q ∂latticeArea basis, ∃ k : ℤ, u q - latticeSawtoothFunction basis (z : Plane) q = k) :
    (∫⁻ s, ENNReal.ofReal ‖affineThresholdDensity z f s - u‖ ∂(volume.restrict (Ioc 0 1))) =
      ENNReal.ofReal ‖ContinuousMap.toLp 1 (latticeArea basis) ℝ f - u‖ := by
  let μ := latticeArea basis
  let ν : Measure ℝ := volume.restrict (Ioc 0 1)
  let D (s : ℝ) (q : Torus basis) := ENNReal.ofReal |affineThresholdValue z f s q - u q|
  have hD : Measurable (Function.uncurry D) := by
    change Measurable (fun p : ℝ × Torus basis => ENNReal.ofReal |affineThresholdValue z f p.1 p.2 - u p.2|)
    have h := ((measurable_affineThresholdValue_uncurry z f).sub
      ((Lp.stronglyMeasurable u).measurable.comp measurable_snd)).norm.ennreal_ofReal
    simpa only [D, Function.uncurry, Pi.sub_apply, Function.comp_apply, Real.norm_eq_abs] using h
  have hNorm (s : ℝ) : ENNReal.ofReal ‖affineThresholdDensity z f s - u‖ = ∫⁻ q, D s q ∂μ := by
    rw [L1.ofReal_norm_eq_lintegral]
    apply lintegral_congr_ae
    filter_upwards [Lp.coeFn_sub (affineThresholdDensity z f s) u, ae_affineThresholdDensity z f s] with q h₁ h₂
    rw [h₁, Pi.sub_apply, h₂, ← ofReal_norm, Real.norm_eq_abs]
  have hNorm₂ : ENNReal.ofReal ‖ContinuousMap.toLp 1 (latticeArea basis) ℝ f - u‖ =
      ∫⁻ q, ENNReal.ofReal |f q - u q| ∂μ := by
    rw [L1.ofReal_norm_eq_lintegral]
    apply lintegral_congr_ae
    filter_upwards [Lp.coeFn_sub (ContinuousMap.toLp 1 μ ℝ f) u,
      ContinuousMap.coeFn_toLp (p := 1) (𝕜 := ℝ) μ f] with q h₁ h₂
    rw [h₁, Pi.sub_apply, h₂, ← ofReal_norm, Real.norm_eq_abs]
  simp only [hNorm, hNorm₂]
  rw [lintegral_lintegral_swap (μ := ν) (ν := μ) hD.aemeasurable]
  exact lintegral_congr_ae (hu.mono fun q hq => lintegral_affineThresholdValue_sub_integer z f q (u q) hq)

end MinMax.FlatTorus
