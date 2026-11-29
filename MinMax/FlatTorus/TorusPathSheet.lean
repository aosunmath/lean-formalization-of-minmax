import MinMax.FlatTorus.TorusBoundarySheetMeasure
import MinMax.FlatTorus.LiftedBoundaryLength

/-!
# Restricting a lifted simple torus path to one sheet

Away from the parameter endpoints, injectivity ensures that projection
of a restricted planar path measure equals restriction of the torus path
measure to the projected region.
-/

namespace MinMax.FlatTorus

open Function MeasureTheory Set Topology unitInterval
open scoped ENNReal NNReal

variable {basis : LatticeBasis}

/-- A covering lift of the interior of a simple torus path is injective. -/
theorem injOn_pathExtension_liftTorusPath (x : Plane) {a b : Torus basis} (γ : Path a b)
    (hx : (x : Torus basis) = a) (hSimple : InjOn γ {t : I | 0 < t.val ∧ t.val < 1}) :
    InjOn (pathExtension (liftTorusPath basis x γ hx)) (Ioo (0 : ℝ) 1) := by
  intro s hs t ht h
  let c (r : ℝ) := projIcc 0 1 zero_le_one r
  have hs' : c s = ⟨s, Ioo_subset_Icc_self hs⟩ := projIcc_of_mem zero_le_one (Ioo_subset_Icc_self hs)
  have ht' : c t = ⟨t, Ioo_subset_Icc_self ht⟩ := projIcc_of_mem zero_le_one (Ioo_subset_Icc_self ht)
  have hh := congrArg (fun p : Plane => (p : Torus basis)) h
  change ((liftTorusPath basis x γ hx (c s) : Plane) : Torus basis) =
    (liftTorusPath basis x γ hx (c t) : Torus basis) at hh
  rw [congrFun (liftTorusPath_lifts basis x γ hx) (c s),
    congrFun (liftTorusPath_lifts basis x γ hx) (c t), hs', ht'] at hh
  exact congrArg Subtype.val (hSimple hs ht hh)

set_option maxHeartbeats 1250000 in
/-- For a measurable subset of the interior image of a simple lifted path,
the restricted planar path measure projects exactly to the restricted
torus path measure. -/
theorem torusPathVectorMeasure_restrict_image_eq_projected_lift_restrict
    (x : Plane) {a b : Torus basis} (γ : Path a b) (hx : (x : Torus basis) = a)
    {K : ℝ≥0} (hLip : LipschitzWith K γ)
    (hSimple : InjOn γ {t : I | 0 < t.val ∧ t.val < 1})
    (A : Set Plane) (hA : MeasurableSet A)
    (hInside : A ⊆ pathExtension (liftTorusPath basis x γ hx) '' Ioo (0 : ℝ) 1) :
    let π (p : Plane) := (p : Torus basis)
    (torusPathVectorMeasure x γ hx).restrict (π '' A) =
      ((planePathVectorMeasure (liftTorusPath basis x γ hx)).restrict A).map π := by
  let π (p : Plane) := (p : Torus basis)
  let F := liftTorusPath basis x γ hx
  let p := pathExtension F
  let ν := (volume : Measure ℝ).restrict (Ioo (0 : ℝ) 1)
  have hLift (t : ℝ) : π (p t) = γ.extend t :=
    congrFun (liftTorusPath_lifts basis x γ hx) (projIcc 0 1 zero_le_one t)
  have hπ : Measurable π := QuotientAddGroup.continuous_mk.measurable
  have hp : Measurable p := (lipschitzWith_pathExtension (lipschitzWith_liftTorusPath basis x γ hx hLip)).continuous.measurable
  have hImg : MeasurableSet (π '' A) := measurableSet_image_torusProjection hA
  have hInt : Integrable (planePathVelocity F) ν := by
    change Integrable (planePathVelocity F) ((volume : Measure ℝ).restrict (Ioo (0 : ℝ) 1))
    rw [restrict_Ioo_eq_restrict_Ioc]
    exact integrable_planePathVelocity (lipschitzWith_liftTorusPath basis x γ hx hLip)
  have hPre (t : ℝ) (ht : t ∈ Ioo (0 : ℝ) 1) : π (p t) ∈ π '' A ↔ p t ∈ A := by
    refine ⟨?_, mem_image_of_mem π⟩
    rintro ⟨y, hy, hEq⟩
    obtain ⟨s, hs, rfl⟩ := hInside hy
    have hEq' : γ.extend s = γ.extend t := (hLift s).symm.trans (hEq.trans (hLift t))
    have hs' := projIcc_of_mem zero_le_one (Ioo_subset_Icc_self hs)
    have ht' := projIcc_of_mem zero_le_one (Ioo_subset_Icc_self ht)
    change γ (projIcc 0 1 zero_le_one s) = γ (projIcc 0 1 zero_le_one t) at hEq'
    rw [hs', ht'] at hEq'
    have he : s = t := congrArg Subtype.val (hSimple hs ht hEq')
    rwa [← he]
  change (torusPathVectorMeasure x γ hx).restrict (π '' A) = ((planePathVectorMeasure F).restrict A).map π
  have hProj : (planePathVectorMeasure F).map π = torusPathVectorMeasure x γ hx :=
    map_planePathVectorMeasure_liftTorusPath x γ hx
  rw [← hProj, VectorMeasure.restrict_map _ hπ hImg]
  apply VectorMeasure.ext
  intro B hB
  have hπB : MeasurableSet (π ⁻¹' B) := hπ hB
  have hLeft : MeasurableSet (π ⁻¹' B ∩ π ⁻¹' (π '' A)) := hπB.inter (hπ hImg)
  have hRight : MeasurableSet (π ⁻¹' B ∩ A) := hπB.inter hA
  rw [VectorMeasure.map_apply _ hπ hB, VectorMeasure.map_apply _ hπ hB,
    VectorMeasure.restrict_apply _ (hπ hImg) hπB, VectorMeasure.restrict_apply _ hA hπB,
    planePathVectorMeasure, VectorMeasure.map_apply _ hp hLeft, VectorMeasure.map_apply _ hp hRight]
  change (((volume : Measure ℝ).restrict (Ioc 0 1)).withDensityᵥ (planePathVelocity F))
      (p ⁻¹' (π ⁻¹' B ∩ π ⁻¹' (π '' A))) =
    (((volume : Measure ℝ).restrict (Ioc 0 1)).withDensityᵥ (planePathVelocity F))
      (p ⁻¹' (π ⁻¹' B ∩ A))
  rw [← restrict_Ioo_eq_restrict_Ioc]
  change (ν.withDensityᵥ (planePathVelocity F)) (p ⁻¹' (π ⁻¹' B ∩ π ⁻¹' (π '' A))) =
    (ν.withDensityᵥ (planePathVelocity F)) (p ⁻¹' (π ⁻¹' B ∩ A))
  rw [withDensityᵥ_apply hInt (hp hLeft), withDensityᵥ_apply hInt (hp hRight)]
  change (∫ t in p ⁻¹' (π ⁻¹' B ∩ π ⁻¹' (π '' A)), planePathVelocity F t ∂(
    (volume : Measure ℝ).restrict (Ioo 0 1))) =
    ∫ t in p ⁻¹' (π ⁻¹' B ∩ A), planePathVelocity F t ∂((volume : Measure ℝ).restrict (Ioo 0 1))
  rw [Measure.restrict_restrict (hp hLeft), Measure.restrict_restrict (hp hRight)]
  congr 2
  ext t
  change (π (p t) ∈ B ∧ π (p t) ∈ π '' A) ∧ t ∈ Ioo 0 1 ↔
    (π (p t) ∈ B ∧ p t ∈ A) ∧ t ∈ Ioo 0 1
  constructor
  · rintro ⟨⟨hB', hImg'⟩, ht⟩
    exact ⟨⟨hB', (hPre t ht).mp hImg'⟩, ht⟩
  · rintro ⟨⟨hB', hA'⟩, ht⟩
    exact ⟨⟨hB', (hPre t ht).mpr hA'⟩, ht⟩

end MinMax.FlatTorus
