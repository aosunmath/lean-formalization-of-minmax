import MinMax.FlatTorus.ProjectedDerivativeVariation
import MinMax.FlatTorus.LoopMeasureEvaluation

/-!
# Coordinate measure of a simple path on a planar graph

On a graph, the projected coordinate uniquely determines the point.
For a simple path this makes the base coordinate injective on the
relevant parameter set, where the one-dimensional area formula applies.
-/

namespace MinMax.FlatTorus

open Function MeasureTheory Set Topology unitInterval
open scoped NNReal ENNReal

set_option maxHeartbeats 1500000 in
/-- On a measurable subset of a graph, the coordinate flux of a simple
Lipschitz path has projected variation equal to the length of the base image. -/
theorem variation_projected_simplePlanePath_coordinate_on_graph
    (F : C(I, Plane)) {K : ℝ≥0} (hF : LipschitzWith K F)
    (hInj : InjOn (pathExtension F) (Ioo (0 : ℝ) 1))
    (i : Fin 2) (g : ℝ → ℝ) (A : Set Plane) (hA : MeasurableSet A)
    (hGraph : ∀ p ∈ A, p (1 - i) = g (p i)) :
    (((vectorMeasureCoordinate (planePathVectorMeasure F) i).restrict A).map
      (fun p => p i)).variation =
      (volume : Measure ℝ).restrict ((fun p : Plane => p i) ''
        (A ∩ pathExtension F '' Ioo (0 : ℝ) 1)) := by
  let π : Plane →L[ℝ] ℝ := PiLp.proj 2 (fun _ : Fin 2 => ℝ) i
  let p := pathExtension F
  let q := π ∘ p
  let E := Ioo (0 : ℝ) 1 ∩ p ⁻¹' A
  have hp := lipschitzWith_pathExtension hF
  have hq : LipschitzWith (‖π‖₊ * K) q := π.lipschitzWith.comp hp
  have hE : MeasurableSet E := measurableSet_Ioo.inter (hA.preimage hp.continuous.measurable)
  have hInjOn : InjOn q E := by
    intro t ht s hs he
    have htA : p t ∈ A := ht.2
    have hsA : p s ∈ A := hs.2
    have h₁ : p t i = p s i := he
    have h₂ : p t (1 - i) = p s (1 - i) := by rw [hGraph _ htA, hGraph _ hsA, h₁]
    apply hInj ht.1 hs.1
    ext j
    have hj : j = i ∨ j = 1 - i := by fin_cases i <;> fin_cases j <;> decide
    rcases hj with rfl | h
    · exact h₁
    · rw [h]
      exact h₂
  let ν := (volume : Measure ℝ).restrict (Ioo (0 : ℝ) 1)
  have hVF : Integrable (planePathVelocity F) ν := by
    rw [show ν = volume.restrict (Ioc (0 : ℝ) 1) from restrict_Ioo_eq_restrict_Ioc]
    exact integrable_planePathVelocity hF
  have hDeriv (t : ℝ) : deriv q t = planePathVelocity F t i := rfl
  have hIntν : Integrable (deriv q) ν := by
    rw [show deriv q = (fun t => planePathVelocity F t i) from funext hDeriv]
    exact hVF.eval_piLp i
  have hInt : IntegrableOn (deriv q) E volume := by
    exact hIntν.mono_measure (Measure.restrict_mono_set _ inter_subset_left)
  have hMeasure : ((vectorMeasureCoordinate (planePathVectorMeasure F) i).restrict A).map
      (fun x : Plane => x i) = (((volume : Measure ℝ).restrict E).withDensityᵥ (deriv q)).map q := by
    apply VectorMeasure.ext
    intro B hB
    have hπB : MeasurableSet (π ⁻¹' B) := hB.preimage π.continuous.measurable
    have hPB := (hπB.inter hA).preimage hp.continuous.measurable
    change ((vectorMeasureCoordinate (planePathVectorMeasure F) i).restrict A).map π B = _
    rw [VectorMeasure.map_apply _ π.continuous.measurable hB,
      VectorMeasure.restrict_apply _ hA hπB, vectorMeasureCoordinate_apply, planePathVectorMeasure,
      VectorMeasure.map_apply _ hp.continuous.measurable (hπB.inter hA),
      VectorMeasure.map_apply _ hq.continuous.measurable hB,
      withDensityᵥ_apply hInt (hB.preimage hq.continuous.measurable)]
    change π (((volume : Measure ℝ).restrict (Ioc 0 1) |>.withDensityᵥ (planePathVelocity F))
      (p ⁻¹' (π ⁻¹' B ∩ A))) = _
    rw [← restrict_Ioo_eq_restrict_Ioc]
    change π ((ν.withDensityᵥ (planePathVelocity F)) (p ⁻¹' (π ⁻¹' B ∩ A))) = _
    rw [withDensityᵥ_apply hVF hPB, ← π.integral_comp_comm hVF.integrableOn]
    rw [Measure.restrict_restrict hPB, Measure.restrict_restrict (hB.preimage hq.continuous.measurable)]
    have hSets : p ⁻¹' (π ⁻¹' B ∩ A) ∩ Ioo 0 1 = q ⁻¹' B ∩ E := by
      ext t
      change (q t ∈ B ∧ p t ∈ A) ∧ t ∈ Ioo 0 1 ↔ q t ∈ B ∧ t ∈ Ioo 0 1 ∧ p t ∈ A
      tauto
    rw [hSets]
    rfl
  rw [hMeasure, variation_map_derivative_eq_volume_restrict_image hq E hE hInjOn hInt]
  congr 1
  ext y
  change y ∈ q '' E ↔ y ∈ π '' (A ∩ p '' Ioo 0 1)
  constructor
  · rintro ⟨t, ⟨ht, hAt⟩, rfl⟩
    exact ⟨p t, ⟨hAt, mem_image_of_mem p ht⟩, rfl⟩
  · rintro ⟨x, ⟨hx, t, ht, rfl⟩, rfl⟩
    exact ⟨t, ⟨ht, hx⟩, rfl⟩

end MinMax.FlatTorus
