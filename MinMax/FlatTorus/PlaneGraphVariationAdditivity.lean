import MinMax.FlatTorus.PlaneGraphFlux
import MinMax.FlatTorus.ProjectedPathGraphMeasure

/-!
# Adding aligned coordinate fluxes on a graph

Projection to the base preserves the signed variation of measures
restricted to a graph. A common vector density then gives an additive
lower bound for the projected variation of aligned currents.
-/

namespace MinMax.FlatTorus

open Function MeasureTheory Set Topology
open scoped ENNReal NNReal

private noncomputable def planeGraphPoint (i : Fin 2) (g : ℝ → ℝ) (x : ℝ) : Plane :=
  WithLp.toLp 2 fun j => if j = i then x else g x

private theorem measurable_planeGraphPoint (i : Fin 2) {g : ℝ → ℝ} (hg : Measurable g) :
    Measurable (planeGraphPoint i g) := by
  refine (PiLp.continuous_toLp 2 (fun _ : Fin 2 => ℝ)).measurable.comp (Measurable.of_eval fun j => ?_)
  by_cases h : j = i
  · rw [show (fun x : ℝ => if j = i then x else g x) = id from funext fun x => ite_eq_left h]
    exact measurable_id
  · simpa only [ite_eq_right h] using hg

private theorem planeGraphPoint_base (i : Fin 2) (g : ℝ → ℝ) (x : ℝ) :
    planeGraphPoint i g x i = x := by simp [planeGraphPoint]

private theorem planeGraphPoint_eq (i : Fin 2) (g : ℝ → ℝ) {p : Plane}
    (hp : p (1 - i) = g (p i)) : planeGraphPoint i g (p i) = p := by
  ext j
  by_cases h : j = i
  · subst j
    exact planeGraphPoint_base i g (p i)
  · have hj : j = 1 - i := by fin_cases i <;> fin_cases j <;> simp_all
    change (if j = i then p i else g (p i)) = p j
    rw [ite_eq_right h, hj, hp]

/-- Projection preserves the variation of a signed measure restricted to
a measurable subset of a measurable planar graph. -/
theorem variation_map_restrict_planeGraph (m : SignedMeasure Plane) (i : Fin 2) (g : ℝ → ℝ)
    (hg : Measurable g) (A : Set Plane) (hA : MeasurableSet A)
    (hGraph : ∀ p ∈ A, p (1 - i) = g (p i)) :
    ((m.restrict A).map (fun p : Plane => p i)).variation =
      (m.variation.restrict A).map (fun p : Plane => p i) := by
  let L : Plane →L[ℝ] ℝ := PiLp.proj 2 (fun _ : Fin 2 => ℝ) i
  let f (p : Plane) := L p
  let e := planeGraphPoint i g
  have hf : Measurable f := L.continuous.measurable
  have he : Measurable e := measurable_planeGraphPoint i hg
  have hRight : f ∘ e = id := funext (planeGraphPoint_base i g)
  have hEmbed : MeasurableEmbedding e := he.measurableEmbedding fun x y hxy =>
    (planeGraphPoint_base i g x).symm.trans ((congrArg f hxy).trans (planeGraphPoint_base i g y))
  change ((m.restrict A).map f).variation = (m.variation.restrict A).map f
  have hMap : ((m.restrict A).map f).map e = m.restrict A := by
    apply VectorMeasure.ext
    intro s hs
    rw [VectorMeasure.map_apply _ he hs, VectorMeasure.map_apply _ hf (he hs),
      VectorMeasure.restrict_apply _ hA (hf (he hs)), VectorMeasure.restrict_apply _ hA hs]
    congr 1
    ext p
    change (e (f p) ∈ s ∧ p ∈ A) ↔ (p ∈ s ∧ p ∈ A)
    constructor
    · rintro ⟨hp, hAp⟩
      have hEq : e (f p) = p := planeGraphPoint_eq i g (hGraph p hAp)
      exact ⟨by simpa only [hEq] using hp, hAp⟩
    · rintro ⟨hp, hAp⟩
      have hEq : e (f p) = p := planeGraphPoint_eq i g (hGraph p hAp)
      exact ⟨by simpa only [hEq] using hp, hAp⟩
  calc
    ((m.restrict A).map f).variation = (((m.restrict A).map f).variation.map e).map f := by
      rw [Measure.map_map hf he, hRight, Measure.map_id]
    _ = (m.variation.restrict A).map f := by
      rw [← hEmbed.variation_map, hMap, VectorMeasure.variation_restrict hA]

private theorem variation_coordinate_of_density (ν : Measure Plane) (v : Plane → Plane)
    (hv : Integrable v ν) (i : Fin 2) : (vectorMeasureCoordinate (ν.withDensityᵥ v) i).variation =
      ν.withDensity (fun p => ‖v p i‖ₑ) := by
  have h : vectorMeasureCoordinate (ν.withDensityᵥ v) i = ν.withDensityᵥ (fun p => v p i) := by
    apply VectorMeasure.ext
    intro s hs
    rw [vectorMeasureCoordinate_apply, withDensityᵥ_apply hv hs, withDensityᵥ_apply (hv.eval_piLp i) hs,
      eval_integral_piLp (fun j => (hv.eval_piLp j).integrableOn)]
  rw [h, Measure.variation_withDensityᵥ (hv.eval_piLp i)]

set_option maxHeartbeats 1200000 in
/-- If two vector densities use the same direction as the total measure,
their projected coordinate variations on a graph add within the total variation. -/
theorem add_variation_projected_planeGraph_coordinate_le
    (ν ν₁ ν₂ : Measure Plane) (hLe : ν₁ + ν₂ ≤ ν) (v : Plane → Plane)
    (hv : Integrable v ν) (i : Fin 2) (g : ℝ → ℝ) (hg : Measurable g)
    (A : Set Plane) (hA : MeasurableSet A) (hGraph : ∀ p ∈ A, p (1 - i) = g (p i)) :
    let flux (μ : Measure Plane) := (((vectorMeasureCoordinate (μ.withDensityᵥ v) i).restrict A).map
      (fun p : Plane => p i)).variation
    flux ν₁ + flux ν₂ ≤ flux ν := by
  let L : Plane →L[ℝ] ℝ := PiLp.proj 2 (fun _ : Fin 2 => ℝ) i
  let p (x : Plane) := L x
  have hp : Measurable p := L.continuous.measurable
  let d (x : Plane) := ‖v x i‖ₑ
  let flux (μ : Measure Plane) := (((vectorMeasureCoordinate (μ.withDensityᵥ v) i).restrict A).map p).variation
  change flux ν₁ + flux ν₂ ≤ flux ν
  have hν₁ : ν₁ ≤ ν := (Measure.le_add_right le_rfl).trans hLe
  have hν₂ : ν₂ ≤ ν := (Measure.le_add_left le_rfl).trans hLe
  have hF (μ : Measure Plane) (hμ : μ ≤ ν) : flux μ = ((μ.withDensity d).restrict A).map p := by
    calc
      flux μ = ((vectorMeasureCoordinate (μ.withDensityᵥ v) i).variation.restrict A).map p :=
        variation_map_restrict_planeGraph _ i g hg A hA hGraph
      _ = ((μ.withDensity d).restrict A).map p := by
        rw [variation_coordinate_of_density μ v (hv.mono_measure hμ)]
  rw [hF ν₁ hν₁, hF ν₂ hν₂, hF ν le_rfl, ← Measure.map_add _ _ hp,
    ← Measure.restrict_add, ← withDensity_add_measure]
  apply Measure.map_mono _ hp
  apply Measure.restrict_mono le_rfl
  apply Measure.le_iff.mpr
  intro S hS
  rw [withDensity_apply _ hS, withDensity_apply _ hS]
  exact lintegral_mono' (Measure.restrict_mono le_rfl hLe) le_rfl

end MinMax.FlatTorus
