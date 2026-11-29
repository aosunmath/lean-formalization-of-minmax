import MinMax.FlatTorus.TorusExactLocalBoundary
import MinMax.FlatTorus.LiftedBoundaryLength

/-!
# Boundary measures and polar densities on injective covering sheets

Projection preserves variation on an injective sheet. A direction field
for the projected measure therefore pulls back to the original boundary.
-/

namespace MinMax.FlatTorus

open Filter Function MeasureTheory Set Topology
open scoped ENNReal

variable {basis : LatticeBasis}

private theorem measurableEmbedding_sheet_projection (O : Set Plane) (hO : MeasurableSet O)
    (hInj : InjOn (fun p : Plane => (p : Torus basis)) O) :
    MeasurableEmbedding (fun p : O => (p.val : Torus basis)) := by
  let _ : StandardBorelSpace O := hO.standardBorel
  have hπ : Measurable (fun p : Plane => (p : Torus basis)) := QuotientAddGroup.continuous_mk.measurable
  exact (hπ.comp measurable_subtype_coe).measurableEmbedding
    (fun x y h => Subtype.ext (hInj x.property y.property h))

/-- The variation of a projected sheet restriction is the pushforward of
the restriction of its variation. -/
theorem variation_map_restrict_torusProjection_of_injOn
    (W : VectorMeasure Plane Plane) (O : Set Plane) (hO : MeasurableSet O)
    (hInj : InjOn (fun p : Plane => (p : Torus basis)) O) :
    ((W.restrict O).map (fun p : Plane => (p : Torus basis))).variation =
      (W.variation.restrict O).map (fun p : Plane => (p : Torus basis)) := by
  rcases eq_empty_or_nonempty O with h | h
  · subst O
    simp [VectorMeasure.map_zero, VectorMeasure.variation_zero]
  let π (p : Plane) := (p : Torus basis)
  let c : O → Plane := Subtype.val
  have hπ : Measurable π := QuotientAddGroup.continuous_mk.measurable
  have hc : MeasurableEmbedding c := MeasurableEmbedding.subtype_coe hO
  have he : MeasurableEmbedding (π ∘ c) := measurableEmbedding_sheet_projection O hO hInj
  obtain ⟨r, hr, hrc⟩ := hO.exists_measurable_proj h
  let V := (W.restrict O).map r
  have hV : V.map c = W.restrict O := by
    apply VectorMeasure.ext
    intro B hB
    change ((W.restrict O).map r).map c B = _
    rw [VectorMeasure.map_apply _ hc.measurable hB, VectorMeasure.map_apply _ hr (hc.measurable hB),
      VectorMeasure.restrict_apply _ hO (hr (hc.measurable hB)), VectorMeasure.restrict_apply _ hO hB]
    congr 1
    ext p
    change (c (r p) ∈ B ∧ p ∈ O) ↔ (p ∈ B ∧ p ∈ O)
    constructor
    · rintro ⟨hp, hO'⟩
      have hEq : c (r p) = p := congrArg c (hrc ⟨p, hO'⟩)
      exact ⟨by simpa only [hEq] using hp, hO'⟩
    · rintro ⟨hp, hO'⟩
      have hEq : c (r p) = p := congrArg c (hrc ⟨p, hO'⟩)
      exact ⟨by simpa only [hEq] using hp, hO'⟩
  have hMap : (V.map c).map π = V.map (π ∘ c) := by
    apply VectorMeasure.ext
    intro B hB
    rw [VectorMeasure.map_apply _ hπ hB, VectorMeasure.map_apply _ hc.measurable (hπ hB),
      VectorMeasure.map_apply _ he.measurable hB]
    rfl
  change ((W.restrict O).map π).variation = (W.variation.restrict O).map π
  rw [← hV, hMap, he.variation_map, ← Measure.map_map hπ hc.measurable,
    ← hc.variation_map, hV, VectorMeasure.variation_restrict hO]

/-- Equality of projected boundary measures on a sheet gives exact
agreement of their variations on the images of its Borel subsets. -/
theorem variation_apply_image_of_local_boundary_projection
    (W : VectorMeasure Plane Plane) (U : VectorMeasure (Torus basis) Plane)
    (O : Set Plane) (hO : MeasurableSet O)
    (hInj : InjOn (fun p : Plane => (p : Torus basis)) O)
    (hEq : U.restrict ((fun p : Plane => (p : Torus basis)) '' O) =
      (W.restrict O).map (fun p : Plane => (p : Torus basis)))
    (A : Set Plane) (hA : MeasurableSet A) (hAO : A ⊆ O) :
    U.variation ((fun p : Plane => (p : Torus basis)) '' A) = W.variation A := by
  let π (p : Plane) := (p : Torus basis)
  have hπ : Measurable π := QuotientAddGroup.continuous_mk.measurable
  have hImageO := measurableSet_image_torusProjection (basis := basis) hO
  have hImageA := measurableSet_image_torusProjection (basis := basis) hA
  have hVar := congrArg VectorMeasure.variation hEq
  rw [VectorMeasure.variation_restrict hImageO, variation_map_restrict_torusProjection_of_injOn W O hO hInj]
    at hVar
  change U.variation (π '' A) = W.variation A
  change U.variation.restrict (π '' O) = (W.variation.restrict O).map π at hVar
  have hPre : π ⁻¹' (π '' A) ∩ O = A := by
    apply subset_antisymm ?_ (fun p hp => ⟨mem_image_of_mem π hp, hAO hp⟩)
    rintro p ⟨⟨x, hx, he⟩, hp⟩
    exact (hInj (hAO hx) hp he) ▸ hx
  have h := congrArg (fun m : Measure (Torus basis) => m (π '' A)) hVar
  rwa [Measure.restrict_apply hImageA, inter_eq_self_of_subset_left (image_mono hAO),
    Measure.map_apply hπ hImageA, Measure.restrict_apply (hImageA.preimage hπ), hPre] at h

set_option maxHeartbeats 1450000 in
/-- A vector density for a boundary measure lifts to the same vector density
in the flat trivialization on an injective covering sheet. -/
theorem withDensity_restrict_eq_of_local_boundary_projection
    (W : VectorMeasure Plane Plane) (U : VectorMeasure (Torus basis) Plane)
    (O : Set Plane) (hO : MeasurableSet O)
    (hInj : InjOn (fun p : Plane => (p : Torus basis)) O)
    (hEq : U.restrict ((fun p : Plane => (p : Torus basis)) '' O) =
      (W.restrict O).map (fun p : Plane => (p : Torus basis)))
    (g : Torus basis → Plane) (hg : Measurable g) (hInt : Integrable g U.variation)
    (hPol : U.variation.withDensityᵥ g = U) :
    (W.variation.restrict O).withDensityᵥ (fun p : Plane => g (p : Torus basis)) = W.restrict O := by
  let π (p : Plane) := (p : Torus basis)
  let Q := π '' O
  have hπ : Measurable π := QuotientAddGroup.continuous_mk.measurable
  have hQ : MeasurableSet Q := measurableSet_image_torusProjection hO
  let μ := W.variation.restrict O
  let ν := U.variation.restrict Q
  have hVar := congrArg VectorMeasure.variation hEq
  change (U.restrict Q).variation = ((W.restrict O).map π).variation at hVar
  have hVMap := variation_map_restrict_torusProjection_of_injOn W O hO hInj
  change ((W.restrict O).map π).variation = μ.map π at hVMap
  rw [VectorMeasure.variation_restrict hQ, hVMap] at hVar
  change ν = μ.map π at hVar
  have hν : Integrable g ν := hInt.integrableOn
  have hμ : Integrable (g ∘ π) μ := by
    apply (integrable_map_measure hg.aestronglyMeasurable hπ.aemeasurable).mp
    exact hVar ▸ hν
  have hRes : ν.withDensityᵥ g = U.restrict Q := by
    apply VectorMeasure.ext
    intro B hB
    rw [withDensityᵥ_apply hν hB, VectorMeasure.restrict_apply _ hQ hB]
    change (∫ q in B, g q ∂U.variation.restrict Q) = U (B ∩ Q)
    rw [Measure.restrict_restrict hB]
    exact ((withDensityᵥ_apply hInt (hB.inter hQ)).symm.trans (congrArg (fun M => M (B ∩ Q)) hPol))
  have hMap : (μ.withDensityᵥ (g ∘ π)).map π = U.restrict Q := by
    rw [← hRes]
    apply VectorMeasure.ext
    intro B hB
    rw [VectorMeasure.map_apply _ hπ hB, withDensityᵥ_apply hμ (hπ hB), withDensityᵥ_apply hν hB]
    change (∫ p in π ⁻¹' B, g (π p) ∂μ) = ∫ q in B, g q ∂ν
    rw [hVar]
    exact (setIntegral_map hB hg.aestronglyMeasurable hπ.aemeasurable).symm
  change μ.withDensityᵥ (g ∘ π) = W.restrict O
  rw [hEq] at hMap
  apply VectorMeasure.ext
  intro B hB
  let A := B ∩ O
  have hA : MeasurableSet A := hB.inter hO
  have hQ' : MeasurableSet (π '' A) := measurableSet_image_torusProjection hA
  have hPre : π ⁻¹' (π '' A) ∩ O = A := by
    apply subset_antisymm ?_ (fun p hp => ⟨mem_image_of_mem π hp, hp.2⟩)
    rintro p ⟨⟨x, hx, he⟩, hp⟩
    exact (hInj hx.2 hp he) ▸ hx
  have h := congrArg (fun M : VectorMeasure (Torus basis) Plane => M (π '' A)) hMap
  rw [VectorMeasure.map_apply _ hπ hQ', VectorMeasure.map_apply _ hπ hQ', withDensityᵥ_apply hμ (hπ hQ'),
    VectorMeasure.restrict_apply _ hO (hπ hQ'), hPre] at h
  change (∫ p in π ⁻¹' (π '' A), g (π p) ∂W.variation.restrict O) = W A at h
  rw [Measure.restrict_restrict (hπ hQ'), hPre] at h
  rw [withDensityᵥ_apply hμ hB, VectorMeasure.restrict_apply _ hO hB]
  change (∫ p in B, g (π p) ∂W.variation.restrict O) = W A
  rw [Measure.restrict_restrict hB]
  exact h

end MinMax.FlatTorus
