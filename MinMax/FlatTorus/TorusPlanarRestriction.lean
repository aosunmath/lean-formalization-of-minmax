import MinMax.FlatTorus.SpliceParity
import MinMax.FlatTorus.TorusBoundarySheetMeasure
import MinMax.FlatTorus.TorusPlanarDensityCharts
import MinMax.FlatTorus.TorusDensityPerimeter

/-!
# Transporting restrictions through a torus chart

On an injective covering sheet a restricted planar lift periodizes to
the corresponding torus restriction. Projection does not increase
the variation of the restricted boundary.
-/

namespace MinMax.FlatTorus

open Filter MeasureTheory Metric Set
open scoped ENNReal

variable {basis : LatticeBasis}

private theorem projectPlanarDensity_indicator_lift
    (S : Set Plane) (hInj : InjOn (fun p : Plane => (p : Torus basis)) S)
    (f : Torus basis → ℝ) :
    projectPlanarDensity basis (S.indicator (fun p : Plane => f (p : Torus basis))) =
      ((fun p : Plane => (p : Torus basis)) '' S).indicator f := by
  classical
  let π (p : Plane) := (p : Torus basis)
  let g := S.indicator (f ∘ π)
  change projectPlanarDensity basis g = (π '' S).indicator f
  funext q
  by_cases h : q ∈ π '' S
  · obtain ⟨p, hp, rfl⟩ := h
    rw [indicator_of_mem (mem_image_of_mem π hp)]
    rw [projectPlanarDensity_coe_eq_of_injOn_support g S support_indicator_subset hInj hp]
    exact indicator_of_mem hp _
  · obtain ⟨p, rfl⟩ := QuotientAddGroup.mk_surjective q
    change projectPlanarDensity basis g (π p) = (π '' S).indicator f (π p)
    rw [indicator_of_notMem h, projectPlanarDensity_coe]
    have hz (z : lattice basis) : g ((z : Plane) + p) = 0 := by
      apply indicator_of_notMem
      intro hm
      apply h
      refine ⟨(z : Plane) + p, hm, ?_⟩
      change (((z : Plane) + p : Plane) : Torus basis) = (p : Torus basis)
      rw [QuotientAddGroup.mk_add, (QuotientAddGroup.eq_zero_iff _).mpr z.property, zero_add]
    simp only [hz, tsum_zero]

/-- Restriction to a Borel subset of an injective chart commutes with
periodization of an almost-everywhere lift. -/
theorem projectPlanarDensityL1_restrict_eq_torus_restrict
    (S : Set Plane) (hS : MeasurableSet S) (hImage : MeasurableSet ((fun p : Plane => (p : Torus basis)) '' S))
    (hInj : InjOn (fun p : Plane => (p : Torus basis)) S)
    (u : Lp ℝ 1 (latticeArea basis)) (v : Lp ℝ 1 (volume : Measure Plane))
    (f : Torus basis → ℝ) (hu : u =ᵐ[latticeArea basis] f)
    (hv : ∀ᵐ p ∂(volume : Measure Plane), p ∈ S → v p = f (p : Torus basis)) :
    projectPlanarDensityL1 basis (densitySplice S hS 0 v) =
      densitySplice ((fun p : Plane => (p : Torus basis)) '' S) hImage 0 u := by
  let π (p : Plane) := (p : Torus basis)
  let w := densitySplice S hS 0 v
  let w' := densitySplice (π '' S) hImage 0 u
  have hPlane : (w : Plane → ℝ) =ᵐ[(volume : Measure Plane)] S.indicator (f ∘ π) := by
    filter_upwards [ae_densitySplice_zero_eq_indicator S hS v, hv] with p hp hLift
    change w p = _ at hp
    rw [hp]
    by_cases hm : p ∈ S
    · rw [indicator_of_mem hm, indicator_of_mem hm]
      exact hLift hm
    · rw [indicator_of_notMem hm, indicator_of_notMem hm]
  have hProj := (ae_projectPlanarDensityL1 basis w).trans (ae_projectPlanarDensity_congr basis hPlane)
  rw [show projectPlanarDensity basis (S.indicator (f ∘ π)) = (π '' S).indicator f from
    projectPlanarDensity_indicator_lift S hInj f] at hProj
  change projectPlanarDensityL1 basis w = w'
  apply Lp.ext
  filter_upwards [hProj, ae_densitySplice_zero_eq_indicator (π '' S) hImage u, hu] with q hq hq' he
  change w' q = _ at hq'
  rw [hq, hq']
  by_cases hm : q ∈ π '' S
  · rw [indicator_of_mem hm, indicator_of_mem hm, he]
  · rw [indicator_of_notMem hm, indicator_of_notMem hm]

/-- A perimeter bound for the compactly supported planar restriction
transfers with the same constant to its image on the torus. -/
theorem torusAreaDensityPerimeter_restrict_le_of_planar
    (S : Set Plane) (hS : MeasurableSet S) (hImage : MeasurableSet ((fun p : Plane => (p : Torus basis)) '' S))
    (hInj : InjOn (fun p : Plane => (p : Torus basis)) S) {R : ℝ} (hR : S ⊆ closedBall (0 : Plane) R)
    (u : Lp ℝ 1 (latticeArea basis)) (v : Lp ℝ 1 (volume : Measure Plane))
    (f : Torus basis → ℝ) (hu : u =ᵐ[latticeArea basis] f)
    (hv : ∀ᵐ p ∂(volume : Measure Plane), p ∈ S → v p = f (p : Torus basis))
    (W : VectorMeasure Plane Plane) [IsFiniteMeasure W.variation]
    (hW : HasPlanarDensityBoundary (densitySplice S hS 0 v) W) :
    torusAreaDensityPerimeter (densitySplice ((fun p : Plane => (p : Torus basis)) '' S) hImage 0 u) ≤
      W.variation univ := by
  let π (p : Plane) := (p : Torus basis)
  let w := densitySplice S hS 0 v
  have hSupport : ∀ᵐ p ∂(volume : Measure Plane), p ∉ closedBall (0 : Plane) R → w p = 0 := by
    filter_upwards [ae_densitySplice_zero_eq_indicator S hS v] with p hp hOutside
    exact hp.trans (indicator_of_notMem (fun hm => hOutside (hR hm)) _)
  have hEval (ω : SmoothTorusOneForm basis) :
      areaDensityBoundary ω.val ω.property (projectPlanarDensityL1 basis w) =
        vectorMeasureOneFormEval (W.map π) ω.val := by
    rw [areaDensityBoundary_apply]
    exact hW.project_eval hSupport ω.val ω.property
  have hProj := projectPlanarDensityL1_restrict_eq_torus_restrict S hS hImage hInj u v f hu hv
  change projectPlanarDensityL1 basis w = _ at hProj
  rw [← hProj, torusAreaDensityPerimeter_eq_variation_univ _ (W.map π) hEval]
  have hπ : Measurable π := QuotientAddGroup.continuous_mk.measurable
  have hVar : (W.map π).variation ≤ W.variation.map π := VectorMeasure.variation_map_le
  exact (hVar univ).trans_eq (by rw [Measure.map_apply hπ MeasurableSet.univ, preimage_univ])

end MinMax.FlatTorus
