import MinMax.FlatTorus.PlanarSharpFilling

/-!
# Planar bounded variation

A bound on distributional directional derivatives controls translations
of a planar density in `L¹`.
-/

namespace MinMax.FlatTorus

open Filter MeasureTheory Set

/-- An upper bound on the distributional directional variation of a
planar density, tested by smooth compactly supported functions. -/
def PlanarVariationBound (u : Plane → ℝ) (B : ℝ) : Prop :=
  ∀ ψ : Plane → ℝ, ContDiff ℝ 1 ψ → HasCompactSupport ψ → (∀ x, |ψ x| ≤ 1) → ∀ v : Plane,
    |∫ x, u x * fderiv ℝ ψ x v| ≤ B * ‖v‖

private theorem integrable_mul_planarTest {u : Plane → ℝ} (hu : Integrable u volume)
    {ψ : Plane → ℝ} (hψ : Continuous ψ) (hψ₁ : ∀ x, |ψ x| ≤ 1) :
    Integrable (fun x => u x * ψ x) volume :=
  hu.mul_bdd hψ.aestronglyMeasurable (Eventually.of_forall fun x => by simpa only [Real.norm_eq_abs] using hψ₁ x)

private theorem abs_integral_planarTest_translate_sub_le {u : Plane → ℝ} (hu : Integrable u volume)
    {B : ℝ} (hV : PlanarVariationBound u B) (v : Plane) {ψ : Plane → ℝ}
    (hψ : ContDiff ℝ 1 ψ) (hψS : HasCompactSupport ψ) (hψ₁ : ∀ x, |ψ x| ≤ 1) :
    |(∫ x, u x * ψ (x + v)) - ∫ x, u x * ψ x| ≤ B * ‖v‖ := by
  have hd (t : ℝ) := hasDerivAt_integral_mul_translate_plane hu ψ hψ hψS v t
  have hD (t : ℝ) : ‖∫ x, u x * fderiv ℝ ψ (x + t • v) v‖ ≤ B * ‖v‖ := by
    simpa only [fderiv_comp_add_right, Real.norm_eq_abs] using
      hV (fun x => ψ (x + t • v)) (hψ.comp (contDiff_id.add contDiff_const))
        (hψS.comp_homeomorph (Homeomorph.addRight (t • v))) (fun x => hψ₁ _) v
  have h := norm_image_sub_le_of_norm_deriv_le_segment_01'
    (fun t _ => (hd t).hasDerivWithinAt) (fun t _ => hD t)
  simpa only [zero_smul, one_smul, add_zero, Real.norm_eq_abs] using h

/-- Translation by a vector changes an integrable planar density in
`L¹` by at most its variation bound times the vector length. -/
theorem integral_norm_sub_translate_le_of_planarVariation {u : Plane → ℝ} (hu : Integrable u volume)
    {B : ℝ} (hV : PlanarVariationBound u B) (v : Plane) :
    (∫ x, ‖u (x - v) - u x‖) ≤ B * ‖v‖ := by
  let w (x : Plane) := u (x - v) - u x
  have hUt : Integrable (fun x => u (x - v)) volume := hu.comp_sub_right v
  have hw : Integrable w volume := hUt.sub hu
  let W := (memLp_one_iff_integrable.mpr hw).toLp w
  have hW : (⇑W : Plane → ℝ) =ᵐ[(volume : Measure Plane)] w := MemLp.coeFn_toLp _
  have hnorm : ‖W‖ = ∫ x, ‖w x‖ := by
    rw [L1.norm_eq_integral_norm]
    exact integral_congr_ae (hW.mono fun _ hx => congrArg norm hx)
  rw [← hnorm]
  apply norm_planarDensity_le_of_compact_smooth_tests W
  intro ψ hψ hψS hψ₁
  rw [integral_congr_ae (hW.mono fun x hx => congrArg (· * ψ x) hx)]
  simp only [w, sub_mul]
  rw [integral_sub (integrable_mul_planarTest hUt hψ.continuous hψ₁)
    (integrable_mul_planarTest hu hψ.continuous hψ₁)]
  have hShift := integral_add_right_eq_self (μ := (volume : Measure Plane)) (fun x => u (x - v) * ψ x) v
  simp only [add_sub_cancel_right] at hShift
  rw [← hShift]
  exact abs_integral_planarTest_translate_sub_le hu hV v hψ hψS hψ₁

/-- The distributional planar variation bound is closed in `L¹`. -/
theorem isClosed_planarVariationBound (B : ℝ) :
    IsClosed {u : Lp ℝ 1 (volume : Measure Plane) | PlanarVariationBound u B} := by
  let T := {ψ : Plane → ℝ | ContDiff ℝ 1 ψ ∧ HasCompactSupport ψ ∧ ∀ x, |ψ x| ≤ 1}
  let S (ψ : T) (v : Plane) := {u : Lp ℝ 1 (volume : Measure Plane) |
    |∫ x, u x * fderiv ℝ ψ.val x v| ≤ B * ‖v‖}
  have hClosed (ψ : T) (v : Plane) : IsClosed (S ψ v) := by
    let d (x : Plane) := fderiv ℝ ψ.val x v
    have hd : Continuous d := (ψ.property.1.continuous_fderiv one_ne_zero).clm_apply continuous_const
    obtain ⟨C, hC⟩ := (ψ.property.2.1.fderiv_apply (𝕜 := ℝ) v).exists_bound_of_continuous hd
    let Λ := integralAgainstBoundedTest (volume : Measure Plane) d hd.aestronglyMeasurable
      (Eventually.of_forall hC)
    exact isClosed_le Λ.continuous.abs continuous_const
  suffices he : {u : Lp ℝ 1 (volume : Measure Plane) | PlanarVariationBound u B} =
      ⋂ ψ : T, ⋂ v : Plane, S ψ v by
    rw [he]
    exact isClosed_iInter fun ψ => isClosed_iInter (hClosed ψ)
  ext u
  simp only [mem_ofPred_eq, mem_iInter, Subtype.forall]
  constructor
  · intro h ψ hψ v
    exact h ψ hψ.1 hψ.2.1 hψ.2.2 v
  · intro h ψ hψ hψS hψ₁ v
    exact h ψ ⟨hψ, hψS, hψ₁⟩ v

end MinMax.FlatTorus
