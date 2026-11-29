import MinMax.FlatTorus.TorusLoopCurrent
import Mathlib.MeasureTheory.Function.JacobianOneDim

/-!
# Projecting a derivative measure along an injective coordinate

The one-dimensional area formula identifies the variation of the
projected derivative with Lebesgue measure on the image of the domain.
-/

namespace MinMax.FlatTorus

open Filter Function MeasureTheory Set Topology
open scoped ENNReal

private theorem variation_map_withDensityVec_of_injOn
    (E : Set ℝ) (hE : MeasurableSet E) (f d : ℝ → ℝ) (hf : Measurable f)
    (hInj : InjOn f E) (hd : IntegrableOn d E volume) :
    (((volume : Measure ℝ).restrict E).withDensityᵥ d |>.map f).variation =
      (((volume : Measure ℝ).restrict E).withDensity (fun t => ‖d t‖ₑ)).map f := by
  let _ : StandardBorelSpace E := hE.standardBorel
  let c : E → ℝ := Subtype.val
  let μ := Measure.comap c (volume : Measure ℝ)
  have hc : MeasurableEmbedding c := MeasurableEmbedding.subtype_coe hE
  have hpres : MeasurePreserving c μ ((volume : Measure ℝ).restrict E) := measurePreserving_subtype_coe hE
  have he : MeasurableEmbedding (f ∘ c) := (hf.comp hc.measurable).measurableEmbedding
    (fun x y hxy => Subtype.ext (hInj x.property y.property hxy))
  let D := μ.withDensityᵥ (d ∘ c)
  have hMap : D.map c = ((volume : Measure ℝ).restrict E).withDensityᵥ d := by
    apply VectorMeasure.ext
    intro s hs
    rw [VectorMeasure.map_apply _ hc.measurable hs,
      withDensityᵥ_apply (hpres.integrable_comp_of_integrable hd) (hc.measurable hs),
      withDensityᵥ_apply hd hs, ← integral_indicator (hc.measurable hs), ← integral_indicator hs]
    simpa only [← indicator_comp_right, Function.comp_def] using hpres.integral_comp hc (s.indicator d)
  have hComp : (D.map c).map f = D.map (f ∘ c) := by
    apply VectorMeasure.ext
    intro s hs
    rw [VectorMeasure.map_apply _ hf hs, VectorMeasure.map_apply _ hc.measurable (hf hs),
      VectorMeasure.map_apply _ he.measurable hs]
    rfl
  rw [← Measure.variation_withDensityᵥ hd, ← hMap, hComp, he.variation_map, hc.variation_map,
    Measure.map_map hf hc.measurable]

set_option maxHeartbeats 1100000 in
/-- An injective Lipschitz coordinate projects its derivative measure on
a measurable domain to Lebesgue measure in variation. -/
theorem variation_map_derivative_eq_volume_restrict_image
    {f : ℝ → ℝ} {L : NNReal} (hf : LipschitzWith L f)
    (E : Set ℝ) (hE : MeasurableSet E) (hInj : InjOn f E) (hInt : IntegrableOn (deriv f) E volume) :
    (((volume : Measure ℝ).restrict E).withDensityᵥ (deriv f) |>.map f).variation =
      (volume : Measure ℝ).restrict (f '' E) := by
  let μ : Measure ℝ := volume
  have hDiff := hf.ae_differentiableAt (μ := μ)
  obtain ⟨N, hN, hNm, hNull⟩ := exists_measurable_superset_of_null (ae_iff.mp hDiff)
  let E' := E \ N
  have hE'm : MeasurableSet E' := hE.diff hNm
  have hE'S : E' ⊆ E := sdiff_subset
  have hAE : E' =ᵐ[μ] E := by
    filter_upwards [show ∀ᵐ t ∂μ, t ∉ N from ae_iff.mpr (by simpa using hNull)] with t ht
    simp [E', ht]
  have hImgNull : μ (f '' N) = 0 := by
    have h := hf.hausdorffMeasure_image_le (d := 1) zero_le_one N
    rw [hausdorffMeasure_real, hNull, mul_zero] at h
    exact le_antisymm h bot_le
  have hImgNullAE : ∀ᵐ x ∂μ, x ∉ f '' N := by
    rw [ae_iff]
    rw [show {x | ¬ x ∉ f '' N} = f '' N from by
      ext x
      simp only [mem_ofPred_eq, not_not]]
    exact hImgNull
  have hImgAE : f '' E' =ᵐ[μ] f '' E := by
    filter_upwards [hImgNullAE] with x hx
    apply propext
    refine ⟨fun h => (image_mono (f := f) hE'S) h, ?_⟩
    rintro ⟨y, hy, rfl⟩
    exact ⟨y, ⟨hy, fun hyN => hx (mem_image_of_mem f hyN)⟩, rfl⟩
  rw [← Measure.restrict_congr_set hAE, ← Measure.restrict_congr_set hImgAE]
  have hInt' : IntegrableOn (deriv f) E' μ := hInt.mono_set hE'S
  rw [variation_map_withDensityVec_of_injOn E' hE'm f (deriv f) hf.continuous.measurable
    (hInj.mono hE'S) hInt']
  apply Measure.ext
  intro B hB
  have hfB : MeasurableSet (f ⁻¹' B) := hB.preimage hf.continuous.measurable
  rw [Measure.map_apply hf.continuous.measurable hB, withDensity_apply _ hfB,
    Measure.restrict_restrict hfB, Measure.restrict_apply hB, ← image_preimage_inter]
  have h := lintegral_image_eq_lintegral_abs_deriv_mul (hfB.inter hE'm)
    (f := f) (f' := deriv f) (fun t ht => by
      have hDiffAt : DifferentiableAt ℝ f t := by
        by_contra hb
        exact ht.2.2 (hN hb)
      exact hDiffAt.hasDerivAt.hasDerivWithinAt)
    (hInj.mono (inter_subset_right.trans hE'S)) (fun _ => 1)
  simpa only [Real.enorm_eq_ofReal_abs, mul_one, lintegral_const, one_mul, Measure.restrict_apply_univ] using h.symm

end MinMax.FlatTorus
