import MinMax.FlatTorus.PlanarSharpFilling
import MinMax.VolumeSpectrum.MonotoneSubstitution

/-!
# Arc-length parametrization of planar loops

A Lipschitz curve factors through its cumulative length. Monotone
substitution identifies the one-form evaluations of the two parameters.
-/

namespace MinMax.FlatTorus

open Asymptotics Filter Function MeasureTheory Metric Set
open scoped ENNReal Interval NNReal Topology

private theorem hasDerivAt_comp_of_inner_zero {g : ℝ → Plane} {K : ℝ≥0} {W : ℝ → ℝ} {t : ℝ}
    (hg : LipschitzWith K g) (hW : HasDerivAt W 0 t) : HasDerivAt (g ∘ W) 0 t := by
  have h₁ : (fun r => g (W r) - g (W t)) =O[𝓝 t] (fun r => W r - W t) := by
    apply IsBigO.of_bound (K : ℝ)
    exact Eventually.of_forall fun r => by simpa only [dist_eq_norm] using hg.dist_le_mul (W r) (W t)
  have h₂ : (fun r => W r - W t) =o[𝓝 t] (fun r => r - t) := by
    simpa only [smul_zero, sub_zero] using hW.isLittleO
  apply hasDerivAt_iff_isLittleO.mpr
  simpa only [Function.comp_apply, smul_zero, sub_zero] using h₁.trans_isLittleO h₂

set_option maxHeartbeats 580000 in
/-- A monotone Lipschitz reparametrization preserves evaluation on continuous one-forms. -/
theorem integral_formVelocity_eq_of_monotone_reparam {f v g : ℝ → Plane} {W : ℝ → ℝ} {G K : ℝ≥0}
    (hg : LipschitzWith G g) (hW : LipschitzWith K W) (hMono : Monotone W)
    (hf : EqOn f (g ∘ W) (Icc (0 : ℝ) 1)) (hv : ∀ᵐ t ∂(volume : Measure ℝ), HasDerivAt f (v t) t)
    {ω : Plane → Plane →L[ℝ] ℝ} (hω : Continuous ω) :
    (∫ t in (0 : ℝ)..1, ω (f t) (v t)) = ∫ s in W 0..W 1, ω (g s) (deriv g s) := by
  let μ := (volume : Measure ℝ).restrict (Ioc 0 1)
  let ν := μ.withDensity (fun t => ‖deriv W t‖ₑ)
  have hMap : ν.map W = (volume : Measure ℝ).restrict (Ioc (W 0) (W 1)) :=
    map_withDensity_deriv_of_monotone_lipschitz hW hMono zero_le_one
  have hWA := hW.continuous.measurable.aemeasurable (μ := ν)
  have hGood : ∀ᵐ t ∂ν, DifferentiableAt ℝ g (W t) := by
    apply ae_of_ae_map hWA
    rw [hMap]
    exact ae_restrict_of_ae (hg.ae_differentiableAt (μ := volume))
  have hρ : AEMeasurable (fun t => ‖deriv W t‖ₑ) μ := (stronglyMeasurable_deriv W).aestronglyMeasurable.enorm
  have hGood' := (ae_withDensity_iff' hρ).mp hGood
  have hInt : ∀ᵐ t ∂μ, t ∈ Ioo (0 : ℝ) 1 := by
    change ∀ᵐ t ∂(volume.restrict (Ioc (0 : ℝ) 1)), t ∈ Ioo (0 : ℝ) 1
    rw [← restrict_Ioo_eq_restrict_Ioc]
    exact ae_restrict_mem measurableSet_Ioo
  have hVel : ∀ᵐ t ∂μ, v t = deriv W t • deriv g (W t) := by
    filter_upwards [hGood', ae_restrict_of_ae hv, ae_restrict_of_ae (hW.ae_differentiableAt (μ := volume)), hInt]
      with t ht hvt hWt hti
    have hnear : ∀ᶠ x in 𝓝 t, x ∈ Ioo (0 : ℝ) 1 := Ioo_mem_nhds hti.1 hti.2
    have heq : f =ᶠ[𝓝 t] g ∘ W := hnear.mono fun _ hx => hf (Ioo_subset_Icc_self hx)
    apply hvt.unique
    apply HasDerivAt.congr_of_eventuallyEq _ heq
    by_cases hz : deriv W t = 0
    · rw [hz, zero_smul]
      exact hasDerivAt_comp_of_inner_zero hg (hz ▸ hWt.hasDerivAt)
    · have hgt : DifferentiableAt ℝ g (W t) := ht (fun he => hz (by simpa using he))
      exact hgt.hasDerivAt.scomp t hWt.hasDerivAt
  let q (s : ℝ) := ω (g s) (deriv g s)
  have hq : Measurable q := (continuous_fst.clm_apply continuous_snd).measurable.comp
    ((hω.comp hg.continuous).measurable.prodMk (measurable_deriv g))
  have he : (∫ t, q (W t) ∂ν) = ∫ t, deriv W t * q (W t) ∂μ := by
    rw [show ν = μ.withDensity (fun t => ‖deriv W t‖ₑ) from rfl,
      integral_withDensity_eq_integral_toReal_smul₀ hρ (Eventually.of_forall fun _ => enorm_lt_top)]
    simp_rw [toReal_enorm, Real.norm_eq_abs, abs_of_nonneg hMono.deriv_nonneg, smul_eq_mul]
  rw [intervalIntegral.integral_of_le zero_le_one, intervalIntegral.integral_of_le (hMono zero_le_one)]
  calc
    _ = ∫ t, deriv W t * q (W t) ∂μ := by
      apply integral_congr_ae
      filter_upwards [hInt, hVel] with t ht ht'
      have hft : f t = g (W t) := hf (Ioo_subset_Icc_self ht)
      rw [hft, ht', map_smul]
      rfl
    _ = ∫ t, q (W t) ∂ν := he.symm
    _ = ∫ s, q s ∂ν.map W := (integral_map hWA hq.aestronglyMeasurable).symm
    _ = _ := by rw [hMap]

private theorem dist_le_dist_cumulativeVariation {f : ℝ → Plane} {K : ℝ≥0}
    (hf : LipschitzWith K f) {a x y : ℝ} :
    dist (f x) (f y) ≤ dist (variationOnFromTo f univ a x) (variationOnFromTo f univ a y) := by
  let V := variationOnFromTo f univ a
  have hV : Monotone V := monotoneOn_univ.mp
    (variationOnFromTo.monotoneOn (hf.locallyBoundedVariationOn univ) (mem_univ a))
  have hd (u v : ℝ) (huv : u ≤ v) : dist (f u) (f v) ≤ dist (V u) (V v) := by
    rw [dist_comm (V u), Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr (hV huv))]
    exact dist_le_cumulativeVariation_diff hf a huv
  rcases le_total x y with hxy | hyx
  · exact hd x y hxy
  · simpa only [dist_comm] using hd y x hyx

set_option maxHeartbeats 550000 in
/-- A planar curve on the unit interval admits a parametrization with Lipschitz
constant its length, the same image, and the same action on continuous forms. -/
theorem exists_planar_arcLength_parametrization_with_range {f v : ℝ → Plane} {K : ℝ≥0}
    (hf : LipschitzWith K f) (hv : ∀ᵐ t ∂(volume : Measure ℝ), HasDerivAt f (v t) t) :
    let L := (eVariationOn f (Icc (0 : ℝ) 1)).toReal
    ∃ g : ℝ → Plane, LipschitzWith L.toNNReal g ∧ g 0 = f 0 ∧ g 1 = f 1 ∧
      g '' Icc 0 1 = f '' Icc 0 1 ∧ ∀ ω : Plane → Plane →L[ℝ] ℝ, Continuous ω →
        (∫ t in (0 : ℝ)..1, ω (f t) (v t)) = ∫ t in (0 : ℝ)..1, ω (g t) (deriv g t) := by
  dsimp only
  let L := (eVariationOn f (Icc (0 : ℝ) 1)).toReal
  have hL : 0 ≤ L := ENNReal.toReal_nonneg
  let V := variationOnFromTo f univ 0
  let q := invFunOn V (Icc 0 1)
  have hV : Monotone V := monotoneOn_univ.mp
    (variationOnFromTo.monotoneOn (hf.locallyBoundedVariationOn univ) (mem_univ 0))
  have hVLip : LipschitzWith K V := lipschitzWith_cumulativeVariation hf 0
  have hV0 : V 0 = 0 := variationOnFromTo.self f univ 0
  have hV1 : V 1 = L := by simp only [V, L, variationOnFromTo.eq_of_le f univ zero_le_one, univ_inter]
  have hImage : V '' (Icc (0 : ℝ) 1) = Icc 0 L := by
    rw [hVLip.continuous.continuousOn.image_Icc_of_monotoneOn zero_le_one (hV.monotoneOn _), hV0, hV1]
  have hq (t : ℝ) (ht : t ∈ Icc 0 L) : V (q t) = t := by
    rw [← hImage] at ht
    obtain ⟨x, hx, rfl⟩ := ht
    exact invFunOn_apply_eq hx
  let r (t : ℝ) := f (q (projIcc 0 L hL t))
  have hrLip : LipschitzWith 1 r := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    let x' := projIcc 0 L hL x
    let y' := projIcc 0 L hL y
    calc
      _ ≤ dist (V (q x')) (V (q y')) := dist_le_dist_cumulativeVariation hf
      _ = dist x' y' := by rw [hq _ x'.property, hq _ y'.property]; rfl
      _ ≤ _ := (LipschitzWith.projIcc hL).dist_le_mul x y
  have hfV : EqOn f (r ∘ V) (Icc (0 : ℝ) 1) := by
    intro t ht
    have hm : V t ∈ Icc 0 L := hImage ▸ mem_image_of_mem V ht
    apply dist_eq_zero.mp
    change dist (f t) (f (q (projIcc 0 L hL (V t)))) = 0
    rw [projIcc_of_mem hL hm]
    apply le_antisymm _ dist_nonneg
    calc
      _ ≤ dist (V t) (V (q (V t))) := dist_le_dist_cumulativeVariation hf
      _ = 0 := by rw [hq _ hm, dist_self]
  let W (t : ℝ) := L * t
  have hW : LipschitzWith L.toNNReal W := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    simp only [W, Real.coe_toNNReal _ hL, Real.dist_eq, ← mul_sub, abs_mul, abs_of_nonneg hL, le_refl]
  have hWm : Monotone W := fun _ _ hxy => mul_le_mul_of_nonneg_left hxy hL
  let g := r ∘ W
  have hg : LipschitzWith L.toNNReal g := by simpa only [one_mul] using hrLip.comp hW
  have hG0 : g 0 = f 0 := by
    have h := hfV (left_mem_Icc.mpr (zero_le_one : (0 : ℝ) ≤ 1))
    simpa only [g, Function.comp_apply, W, mul_zero, hV0] using h.symm
  have hG1 : g 1 = f 1 := by
    have h := hfV (right_mem_Icc.mpr (zero_le_one : (0 : ℝ) ≤ 1))
    simpa only [g, Function.comp_apply, W, mul_one, hV1] using h.symm
  have hWImage : W '' Icc 0 1 = Icc 0 L := by
    rw [hW.continuous.continuousOn.image_Icc_of_monotoneOn zero_le_one (hWm.monotoneOn _)]
    simp [W]
  have hrImage : r '' Icc 0 L ⊆ f '' Icc 0 1 := by
    rintro _ ⟨t, ht, rfl⟩
    have ht' : t ∈ V '' Icc 0 1 := hImage.symm ▸ ht
    obtain ⟨a, ha, hVa⟩ := ht'
    refine ⟨q t, invFunOn_mem ⟨a, ha, hVa⟩, ?_⟩
    change f (q t) = f (q (projIcc 0 L hL t))
    rw [projIcc_of_mem hL ht]
  have hgImage : g '' Icc 0 1 = f '' Icc 0 1 := by
    change (r ∘ W) '' Icc 0 1 = f '' Icc 0 1
    rw [Set.image_comp, hWImage]
    refine subset_antisymm hrImage ?_
    rintro _ ⟨t, ht, rfl⟩
    exact ⟨V t, hImage ▸ mem_image_of_mem V ht, (hfV ht).symm⟩
  refine ⟨g, hg, hG0, hG1, hgImage, fun ω hω => ?_⟩
  have hOriginal := integral_formVelocity_eq_of_monotone_reparam hrLip hVLip hV hfV hv hω
  have hNew := integral_formVelocity_eq_of_monotone_reparam (f := g) hrLip hW hWm (fun _ _ => rfl)
    ((hg.ae_differentiableAt (μ := volume)).mono fun _ ht => ht.hasDerivAt) hω
  rw [hOriginal, hNew, hV0, hV1]
  simp only [W, mul_zero, mul_one]

/-- A planar curve on the unit interval admits a parametrization with
Lipschitz constant its length and the same evaluations on continuous forms. -/
theorem exists_planar_arcLength_parametrization {f v : ℝ → Plane} {K : ℝ≥0}
    (hf : LipschitzWith K f) (hv : ∀ᵐ t ∂(volume : Measure ℝ), HasDerivAt f (v t) t) :
    let L := (eVariationOn f (Icc (0 : ℝ) 1)).toReal
    ∃ g : ℝ → Plane, LipschitzWith L.toNNReal g ∧ g 0 = f 0 ∧ g 1 = f 1 ∧
      ∀ ω : Plane → Plane →L[ℝ] ℝ, Continuous ω →
        (∫ t in (0 : ℝ)..1, ω (f t) (v t)) = ∫ t in (0 : ℝ)..1, ω (g t) (deriv g t) := by
  obtain ⟨g, hg, h0, h1, _, hEval⟩ := exists_planar_arcLength_parametrization_with_range hf hv
  exact ⟨g, hg, h0, h1, hEval⟩

/-- An oriented path minus its endpoint chord bounds an integer planar
density with a bound in terms of the path's arc length. -/
theorem exists_integral_planar_filling_of_path_sub_chord_length {F v : ℝ → Plane} {K : ℝ≥0}
    (hF : LipschitzWith K F)
    (hv : ∀ᵐ t ∂(volume : Measure ℝ), HasDerivAt F (v t) t) :
    let L := (eVariationOn F (Icc (0 : ℝ) 1)).toReal
    ∃ U : Lp ℝ 1 (volume : Measure Plane), (∀ᵐ x ∂(volume : Measure Plane), ∃ k : ℤ, U x = k) ∧
      ‖U‖ ≤ L ^ 2 / 4 ∧
      (∀ᵐ x ∂(volume : Measure Plane), x ∉ closedBall (F 0) L → U x = 0) ∧
      ∀ ω : Plane → Plane →L[ℝ] ℝ, ContDiff ℝ 1 ω →
        (∫ x, U x * planarExteriorDerivativeCoefficient ω x) =
          (∫ t in (0 : ℝ)..1, ω (F t) (v t)) - planeSegmentEval (F 0) (F 1) ω := by
  obtain ⟨g, hg, h₀, h₁, he⟩ := exists_planar_arcLength_parametrization hF hv
  have hgd : ∀ᵐ t ∂(volume : Measure ℝ), HasDerivAt g (deriv g t) t :=
    (hg.ae_differentiableAt (μ := volume)).mono fun _ ht => ht.hasDerivAt
  obtain ⟨U, hInt, hMass, hSupport, hBoundary⟩ := exists_integral_planar_filling_of_path_sub_chord hg hgd
    (intervalIntegrable_deriv_of_lipschitz hg 0 1)
  refine ⟨U, hInt, ?_, ?_, fun ω hω => ?_⟩
  · simpa only [Real.coe_toNNReal _ ENNReal.toReal_nonneg] using hMass
  · simpa only [Real.coe_toNNReal _ ENNReal.toReal_nonneg, h₀] using hSupport
  · rw [hBoundary ω hω, h₀, h₁, he ω hω.continuous]

/-- The mass of a planar density with a closed Lipschitz loop as boundary
is at most the square of the loop length divided by `4π`. -/
theorem norm_planarDensity_le_sq_length_of_boundary {F v : ℝ → Plane} {K : ℝ≥0}
    (hF : LipschitzWith K F) (hclosed : F 0 = F 1)
    (hv : ∀ᵐ t ∂(volume : Measure ℝ), HasDerivAt F (v t) t) (U : Lp ℝ 1 (volume : Measure Plane))
    (hbd : ∀ ω : Plane → Plane →L[ℝ] ℝ, ContDiff ℝ 1 ω →
      (∫ x, U x * planarExteriorDerivativeCoefficient ω x) = ∫ t in (0 : ℝ)..1, ω (F t) (v t)) :
    ‖U‖ ≤ (eVariationOn F (Icc (0 : ℝ) 1)).toReal ^ 2 / (4 * Real.pi) := by
  obtain ⟨g, hg, h₀, h₁, he⟩ := exists_planar_arcLength_parametrization hF hv
  have hc : g 0 = g 1 := h₀.trans (hclosed.trans h₁.symm)
  have hgd : ∀ᵐ t ∂(volume : Measure ℝ), HasDerivAt g (deriv g t) t :=
    (hg.ae_differentiableAt (μ := volume)).mono fun _ ht => ht.hasDerivAt
  have hMass := norm_planarDensity_le_sq_lipschitz_of_boundary hg hc hgd
    (intervalIntegrable_deriv_of_lipschitz hg 0 1) U (fun ω hω => (hbd ω hω).trans (he ω hω.continuous))
  simpa only [Real.coe_toNNReal _ ENNReal.toReal_nonneg] using hMass

/-- The integer filling of a closed Lipschitz planar path satisfies the
sharp isoperimetric bound in terms of its arc length. -/
theorem exists_integral_planar_filling_of_closed_lipschitz_length {F v : ℝ → Plane} {K : ℝ≥0}
    (hF : LipschitzWith K F) (hclosed : F 0 = F 1)
    (hv : ∀ᵐ t ∂(volume : Measure ℝ), HasDerivAt F (v t) t) :
    let L := (eVariationOn F (Icc (0 : ℝ) 1)).toReal
    ∃ U : Lp ℝ 1 (volume : Measure Plane), (∀ᵐ x ∂(volume : Measure Plane), ∃ k : ℤ, U x = k) ∧
      ‖U‖ ≤ L^2 / (4 * Real.pi) ∧
      (∀ᵐ x ∂(volume : Measure Plane), x ∉ closedBall (F 0) L → U x = 0) ∧
      ∀ ω : Plane → Plane →L[ℝ] ℝ, ContDiff ℝ 1 ω →
        (∫ x, U x * planarExteriorDerivativeCoefficient ω x) = ∫ t in (0 : ℝ)..1, ω (F t) (v t) := by
  obtain ⟨g, hg, h₀, h₁, he⟩ := exists_planar_arcLength_parametrization hF hv
  have hc : g 0 = g 1 := h₀.trans (hclosed.trans h₁.symm)
  have hgd : ∀ᵐ t ∂(volume : Measure ℝ), HasDerivAt g (deriv g t) t :=
    (hg.ae_differentiableAt (μ := volume)).mono fun _ ht => ht.hasDerivAt
  obtain ⟨U, hU, hMass, hSupport, hBoundary⟩ := exists_integral_planar_filling_of_closed_lipschitz_sharp hg hc hgd
    (intervalIntegrable_deriv_of_lipschitz hg 0 1)
  refine ⟨U, hU, ?_, ?_, fun ω hω => (hBoundary ω hω).trans (he ω hω.continuous).symm⟩
  · simpa only [Real.coe_toNNReal _ ENNReal.toReal_nonneg] using hMass
  · simpa only [Real.coe_toNNReal _ ENNReal.toReal_nonneg, h₀] using hSupport

end MinMax.FlatTorus
