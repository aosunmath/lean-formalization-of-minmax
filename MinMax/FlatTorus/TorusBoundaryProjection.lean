import MinMax.FlatTorus.PlaneVectorMeasurePolar
import MinMax.FlatTorus.ProjectionIntegral

/-!
# Scalar projections of plane-valued measures

The scalar projection onto a direction has variation density given by
the absolute projection of any vector density of the original measure.
Its total variation therefore has the angular integral of projected mass.
-/

namespace MinMax.FlatTorus

open Filter MeasureTheory Set
open scoped ENNReal InnerProductSpace

variable {X : Type*} [MeasurableSpace X]

/-- Project a plane-valued vector measure onto a fixed covector. -/
noncomputable def vectorMeasureProjection (a : Plane) :
    VectorMeasure X Plane →ₗ[ℝ] VectorMeasure X ℝ :=
  VectorMeasure.mapRangeL (innerSL ℝ a)

@[simp] theorem vectorMeasureProjection_apply (a : Plane) (U : VectorMeasure X Plane) (s : Set X) :
    vectorMeasureProjection a U s = ⟪a, U s⟫_ℝ := rfl

theorem vectorMeasureProjection_withDensity {μ : Measure X} {g : X → Plane}
    (hg : Integrable g μ) (a : Plane) :
    vectorMeasureProjection a (μ.withDensityᵥ g) = μ.withDensityᵥ (fun x => ⟪a, g x⟫_ℝ) := by
  let D := innerSL ℝ a
  ext s hs
  change D (μ.withDensityᵥ g s) = μ.withDensityᵥ (fun x => D (g x)) s
  rw [withDensityᵥ_apply hg hs, withDensityᵥ_apply (D.integrable_comp hg) hs,
    D.integral_comp_comm hg.integrableOn]

theorem variation_vectorMeasureProjection_withDensity {μ : Measure X} {g : X → Plane}
    (gInt : Integrable g μ) (a : Plane) :
    (vectorMeasureProjection a (μ.withDensityᵥ g)).variation =
      μ.withDensity (fun x => ENNReal.ofReal |⟪a, g x⟫_ℝ|) := by
  have hInt : Integrable (fun x => ⟪a, g x⟫_ℝ) μ := (innerSL ℝ a).integrable_comp gInt
  rw [vectorMeasureProjection_withDensity gInt a, Measure.variation_withDensityᵥ hInt]
  simp only [← ofReal_norm, Real.norm_eq_abs]

instance (U : VectorMeasure X Plane) [IsFiniteMeasure U.variation] (a : Plane) :
    IsFiniteMeasure (vectorMeasureProjection a U).variation := by
  obtain ⟨g, -, hg, hD, -⟩ := exists_planeVectorMeasure_polar U
  rw [← hD, variation_vectorMeasureProjection_withDensity hg]
  exact isFiniteMeasure_withDensity_ofReal ((innerSL ℝ a).integrable_comp hg).abs.2

/-- Restricting the projection is the same as projecting the restriction. -/
theorem vectorMeasureProjection_restrict (a : Plane) (U : VectorMeasure X Plane) {s : Set X}
    (hs : MeasurableSet s) :
    vectorMeasureProjection a (U.restrict s) = (vectorMeasureProjection a U).restrict s := by
  ext E hE
  rw [vectorMeasureProjection_apply, VectorMeasure.restrict_apply _ hs hE,
    VectorMeasure.restrict_apply _ hs hE, vectorMeasureProjection_apply]

/-- The total variation of a scalar projection is its absolute projected mass. -/
theorem variation_vectorMeasureProjection_real_univ {U : VectorMeasure X Plane}
    {μ : Measure X} {g : X → Plane} (hD : μ.withDensityᵥ g = U)
    (hInt : Integrable g μ) (a : Plane) :
    (vectorMeasureProjection a U).variation.real univ = projectionMass μ g a := by
  have hAbs : Integrable (fun x => |⟪a, g x⟫_ℝ|) μ := ((innerSL ℝ a).integrable_comp hInt).abs
  have hNonneg : ∀ x, 0 ≤ |⟪a, g x⟫_ℝ| := fun _ => abs_nonneg _
  rw [← hD, variation_vectorMeasureProjection_withDensity hInt a, measureReal_def,
    withDensity_apply _ MeasurableSet.univ,
    Measure.restrict_univ, ← ofReal_integral_eq_lintegral_ofReal hAbs (Eventually.of_forall hNonneg),
    ENNReal.toReal_ofReal (integral_nonneg hNonneg)]
  rfl

end MinMax.FlatTorus
