import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.Rademacher
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import Mathlib.Topology.EMetricSpace.VariationOnFromTo

/-!
# Arc length of a Lipschitz path

The cumulative variation of a Lipschitz path is Lipschitz. The derivative
of cumulative variation dominates the speed by taking limits of forward
secant slopes. Integrating and comparing with partition sums identifies
arc length with integrated speed.
-/

namespace MinMax

open Filter MeasureTheory Set Topology
open scoped ENNReal NNReal Interval

section Metric

variable {X : Type*} [PseudoMetricSpace X] {f : ℝ → X} {K : ℝ≥0}

/-- On an interval the total variation of a Lipschitz map is bounded by
the Lipschitz constant times the parameter length. -/
theorem eVariationOn_Icc_le_of_lipschitz (hf : LipschitzWith K f) (x y : ℝ) :
    eVariationOn f (Icc x y) ≤ (K : ℝ≥0∞) * ENNReal.ofReal (y - x) := by
  have h := hf.lipschitzOnWith.comp_eVariationOn_le (g := id) (s := Icc x y)
    (mapsTo_id (Icc x y))
  simpa only [Function.comp_id, eVariationOn_id_Icc] using h

private theorem variation_diff_of_le (hf : LipschitzWith K f) (a : ℝ) {x y : ℝ} (hxy : x ≤ y) :
    variationOnFromTo f univ a y - variationOnFromTo f univ a x =
      (eVariationOn f (Icc x y)).toReal := by
  rw [variationOnFromTo.sub_right (hf.locallyBoundedVariationOn univ) (mem_univ a) (mem_univ y) (mem_univ x),
    variationOnFromTo.eq_of_le f univ hxy, univ_inter]

/-- The cumulative variation inherits the original Lipschitz constant. -/
theorem lipschitzWith_cumulativeVariation (hf : LipschitzWith K f) (a : ℝ) :
    LipschitzWith K (variationOnFromTo f univ a) := by
  apply LipschitzWith.of_dist_le_mul
  suffices H : ∀ x y : ℝ, x ≤ y →
      dist (variationOnFromTo f univ a x) (variationOnFromTo f univ a y) ≤ (K : ℝ) * dist x y by
    intro x y
    rcases le_total x y with h | h
    · exact H x y h
    · simpa only [dist_comm] using H y x h
  intro x y hxy
  rw [dist_comm (variationOnFromTo f univ a x), Real.dist_eq, variation_diff_of_le hf a hxy,
    abs_of_nonneg ENNReal.toReal_nonneg, dist_comm x y, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hxy)]
  have hfin : (K : ℝ≥0∞) * ENNReal.ofReal (y - x) ≠ ∞ :=
    ENNReal.mul_ne_top ENNReal.coe_ne_top ENNReal.ofReal_ne_top
  have h := ENNReal.toReal_mono hfin (eVariationOn_Icc_le_of_lipschitz hf x y)
  simpa only [ENNReal.toReal_mul, ENNReal.coe_toReal, ENNReal.toReal_ofReal (sub_nonneg.mpr hxy)] using h

/-- The chord length is bounded by the increment of cumulative variation. -/
theorem dist_le_cumulativeVariation_diff (hf : LipschitzWith K f) (a : ℝ) {x y : ℝ} (hxy : x ≤ y) :
    dist (f x) (f y) ≤ variationOnFromTo f univ a y - variationOnFromTo f univ a x := by
  rw [variation_diff_of_le hf a hxy]
  have hfin : eVariationOn f (Icc x y) ≠ ∞ :=
    ((eVariationOn_Icc_le_of_lipschitz hf x y).trans_lt
      (lt_top_iff_ne_top.mpr (ENNReal.mul_ne_top ENNReal.coe_ne_top ENNReal.ofReal_ne_top))).ne
  have h := ENNReal.toReal_mono hfin (eVariationOn.edist_le f (left_mem_Icc.mpr hxy) (right_mem_Icc.mpr hxy))
  simpa only [edist_dist, ENNReal.toReal_ofReal dist_nonneg] using h

end Metric

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {f : ℝ → E} {K : ℝ≥0}

private theorem speed_le_cumulativeVariation_deriv (hf : LipschitzWith K f) (a : ℝ)
    {x : ℝ} {u : E} {w : ℝ} (hu : HasDerivAt f u x) (hw : HasDerivAt (variationOnFromTo f univ a) w x) :
    ‖u‖ ≤ w := by
  have h₁ := (hasDerivAt_iff_tendsto_slope_left_right.mp hu).2.norm
  have h₂ := (hasDerivAt_iff_tendsto_slope_left_right.mp hw).2
  apply le_of_tendsto_of_tendsto h₁ h₂
  filter_upwards [self_mem_nhdsWithin] with y hy
  have hpos : 0 < y - x := sub_pos.mpr (show x < y from hy)
  have hdist := dist_le_cumulativeVariation_diff hf a (show x ≤ y from le_of_lt hy)
  rw [dist_comm, dist_eq_norm] at hdist
  change ‖slope f x y‖ ≤ slope (variationOnFromTo f univ a) x y
  rw [slope_def_module, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hpos.le),
    slope_def_module, smul_eq_mul]
  exact mul_le_mul_of_nonneg_left hdist (inv_nonneg.mpr hpos.le)

/-- Integrated speed is bounded by total variation. -/
theorem integral_speed_le_variation (hf : LipschitzWith K f) {a b : ℝ} (hab : a ≤ b) {v : ℝ → E}
    (hv : ∀ᵐ x ∂(volume : Measure ℝ), HasDerivAt f (v x) x)
    (hvi : IntervalIntegrable (fun x => ‖v x‖) volume a b) :
    (∫ x in a..b, ‖v x‖) ≤ (eVariationOn f (Icc a b)).toReal := by
  let V := variationOnFromTo f univ a
  have hLip : LipschitzWith K V := lipschitzWith_cumulativeVariation hf a
  have hAC := hLip.lipschitzOnWith.absolutelyContinuousOnInterval (a := a) (b := b)
  have hV : ∀ᵐ x ∂(volume : Measure ℝ), DifferentiableAt ℝ V x := hLip.ae_differentiableAt (μ := volume)
  have hbound : ∀ᵐ x ∂(volume.restrict (Ioc a b)), ‖v x‖ ≤ deriv V x := ae_restrict_of_ae (by
    filter_upwards [hv, hV] with x hx hVx
    exact speed_le_cumulativeVariation_deriv hf a hx hVx.hasDerivAt)
  have hi := integral_mono_ae hvi.1 hAC.intervalIntegrable_deriv.1 hbound
  rw [← intervalIntegral.integral_of_le hab, ← intervalIntegral.integral_of_le hab,
    hAC.integral_deriv_eq_sub] at hi
  simpa only [V, variationOnFromTo.self, sub_zero, variationOnFromTo.eq_of_le f univ hab, univ_inter] using hi

private theorem absolutelyContinuousOnInterval_vector_integral {v : ℝ → E} {a b : ℝ}
    (hvi : IntervalIntegrable v volume a b) :
    AbsolutelyContinuousOnInterval (fun x => ∫ t in a..x, v t) a b := by
  let f (x : ℝ) := ∫ t in a..x, v t
  let g (x : ℝ) := ∫ t in a..x, ‖v t‖
  have hg : AbsolutelyContinuousOnInterval g a b :=
    hvi.norm.absolutelyContinuousOnInterval_intervalIntegral (c := a) left_mem_uIcc
  have hdist (x y : ℝ) (hx : x ∈ uIcc a b) (hy : y ∈ uIcc a b) :
      dist (f x) (f y) ≤ dist (g x) (g y) := by
    suffices H : ∀ x y : ℝ, x ∈ uIcc a b → y ∈ uIcc a b → x ≤ y →
        dist (f x) (f y) ≤ dist (g x) (g y) by
      rcases le_total x y with hxy | hyx
      · exact H x y hx hy hxy
      · simpa only [dist_comm] using H y x hy hx hyx
    intro x y hx hy hxy
    have hax := hvi.mono_set (uIcc_subset_uIcc left_mem_uIcc hx)
    have hay := hvi.mono_set (uIcc_subset_uIcc left_mem_uIcc hy)
    rw [dist_comm (f x), dist_comm (g x), dist_eq_norm, Real.dist_eq]
    change ‖(∫ t in a..y, v t) - ∫ t in a..x, v t‖ ≤ |(∫ t in a..y, ‖v t‖) - ∫ t in a..x, ‖v t‖|
    rw [intervalIntegral.integral_interval_sub_left hay hax,
      intervalIntegral.integral_interval_sub_left hay.norm hax.norm,
      abs_of_nonneg (intervalIntegral.integral_nonneg hxy (fun _ _ => norm_nonneg _))]
    exact intervalIntegral.norm_integral_le_integral_norm hxy
  apply (absolutelyContinuousOnInterval_iff f a b).mpr
  intro ε hε
  obtain ⟨δ, hδ, hgδ⟩ := (absolutelyContinuousOnInterval_iff g a b).mp hg ε hε
  refine ⟨δ, hδ, fun I hI hlen => ?_⟩
  refine (Finset.sum_le_sum (fun j hj => ?_)).trans_lt (hgδ I hI hlen)
  exact hdist _ _ (hI.1 j hj).1 (hI.1 j hj).2

set_option maxHeartbeats 500000 in
variable [CompleteSpace E] in
/-- Integrating an almost-everywhere velocity gives the endpoint displacement. -/
theorem integral_velocity_eq_endpoint_sub (hf : LipschitzWith K f) {a b : ℝ} {v : ℝ → E}
    (hv : ∀ᵐ x ∂(volume : Measure ℝ), HasDerivAt f (v x) x) (hvi : IntervalIntegrable v volume a b) :
    (∫ x in a..b, v x) = f b - f a := by
  let g (x : ℝ) := f x - ∫ t in a..x, v t
  have hAC : AbsolutelyContinuousOnInterval g a b :=
    (hf.lipschitzOnWith.absolutelyContinuousOnInterval (a := a) (b := b)).sub
      (absolutelyContinuousOnInterval_vector_integral hvi)
  have hd : ∀ᵐ x ∂(volume : Measure ℝ), x ∈ uIcc a b → HasDerivAt g 0 x := by
    filter_upwards [hv, hvi.ae_hasDerivAt_integral] with x hx hd hxmem
    change HasDerivAt (f - fun x => ∫ t in a..x, v t) 0 x
    simpa only [sub_self] using hx.sub (hd hxmem a left_mem_uIcc)
  obtain ⟨c, hc⟩ := hAC.const_of_ae_hasDerivAt_zero hd
  have he := (hc a (left_mem_uIcc)).trans (hc b right_mem_uIcc).symm
  change f a - (∫ x in a..a, v x) = f b - ∫ x in a..b, v x at he
  rw [intervalIntegral.integral_same, sub_zero] at he
  calc
    (∫ x in a..b, v x) = f b - (f b - ∫ x in a..b, v x) := (sub_sub_cancel (f b) _).symm
    _ = f b - f a := by rw [← he]

/-- The arc length of a Lipschitz path is the integral of its almost
everywhere speed. -/
theorem ofReal_integral_speed_eq_variation [CompleteSpace E] (hf : LipschitzWith K f)
    {a b : ℝ} (hab : a ≤ b) {v : ℝ → E} (hv : ∀ᵐ x ∂(volume : Measure ℝ), HasDerivAt f (v x) x)
    (hvi : IntervalIntegrable v volume a b) :
    ENNReal.ofReal (∫ x in a..b, ‖v x‖) = eVariationOn f (Icc a b) := by
  have hfinite : eVariationOn f (Icc a b) ≠ ∞ :=
    ((eVariationOn_Icc_le_of_lipschitz hf a b).trans_lt
      (lt_top_iff_ne_top.mpr (ENNReal.mul_ne_top ENNReal.coe_ne_top ENNReal.ofReal_ne_top))).ne
  apply le_antisymm
  · rw [← ENNReal.ofReal_toReal hfinite]
    exact ENNReal.ofReal_mono (integral_speed_le_variation hf hab hv hvi.norm)
  · apply iSup_le
    rintro ⟨n, ⟨t, hmono, ht⟩⟩
    have hint (j : ℕ) : IntervalIntegrable v volume (t j) (t (j + 1)) := by
      apply hvi.mono_set
      rw [uIcc_of_le (hmono (Nat.le_succ j)), uIcc_of_le hab]
      exact Icc_subset_Icc (ht j).1 (ht (j + 1)).2
    calc
      _ ≤ ∑ j ∈ Finset.range n, ENNReal.ofReal (∫ x in (t j)..(t (j + 1)), ‖v x‖) := by
        apply Finset.sum_le_sum
        intro j _
        rw [edist_dist, dist_eq_norm, ← integral_velocity_eq_endpoint_sub hf hv (hint j)]
        apply ENNReal.ofReal_mono
        exact intervalIntegral.norm_integral_le_integral_norm (hmono (Nat.le_succ _))
      _ = ENNReal.ofReal (∫ x in (t 0)..(t n), ‖v x‖) := by
        rw [← ENNReal.ofReal_sum_of_nonneg, intervalIntegral.sum_integral_adjacent_intervals]
        · exact fun j _ => (hint j).norm
        · exact fun j _ => intervalIntegral.integral_nonneg (hmono (Nat.le_succ _)) (fun _ _ => norm_nonneg _)
      _ ≤ _ := ENNReal.ofReal_mono (intervalIntegral.integral_mono_interval (ht 0).1
        (hmono (Nat.zero_le _)) (ht n).2 (Eventually.of_forall (fun _ => norm_nonneg _)) hvi.norm)

end MinMax
