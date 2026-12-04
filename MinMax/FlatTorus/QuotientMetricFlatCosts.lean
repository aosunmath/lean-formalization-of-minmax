import MinMax.FlatTorus.QuotientMetricRegularCarrier
import MinMax.FlatTorus.QuotientRelativeCycleFlatAttainment

/-! # Exact flat costs from metric representatives of relative cycles -/

namespace MinMax.FlatTorus.AffineTorusAction

open MeasureTheory Set UniformSpace

variable {G : Type*} [Group G] [Fintype G] {basis : LatticeBasis} (A : AffineTorusAction G basis)

attribute [local instance] torusAmbientPolyhedralFlatGroup

/-- The norm of a finite-mass relative cycle is the minimum of the controlling
mass of a projected rectifiable metric one-current plus quotient filling area,
among the decompositions that represent the cycle in the relative completion. -/
theorem isLeast_relativeCycle_projectedMetricFlatCosts
    (hEffective : ∀ g : G, A.linear g = 1 → A.translation g = 0 → g = 1)
    (x : Completion A.RelativePolyhedralOneChains) (hx : x ∈ A.completedRelativeCycles)
    {B : ℝ} (hB : A.HasRelativePolyhedralMassBound x B) :
    letI := A.torusMulAction
    letI := A.orbitMetric
    IsLeast {c : ℝ | ∃ (R : TorusIntegerRectifiableOne basis) (v : A.QuotientFinitePerimeterFilling),
      x = A.projectRelativePolyhedralOneCompletion R.modTwoClass +
        (A.quotientRelativeFillingProjection hEffective v.val).val ∧
      c = ((A.quotientRectifiableMetricOneCurrent R).control : Measure (TorusOrbit G basis)).real univ +
        ‖v.val.val‖} ‖x‖ := by
  let _ := A.torusMulAction
  let _ := A.orbitMetric
  let Q := A.quotientRelativeFillingProjection hEffective
  refine ⟨?_, ?_⟩
  · obtain ⟨S, y, v, hS, hClass, hSplit, hCost⟩ :=
      A.exists_intrinsic_relativeCycle_flatDecomposition hEffective x hx hB
    obtain ⟨R, hR, hControl⟩ := hClass.exists_rectifiableMetricRepresentative A hS
    refine ⟨R, v, ?_, ?_⟩
    · simpa only [hR] using hSplit
    · rw [hControl, measureReal_def, Measure.restrict_apply_univ, ← measureReal_def]
      exact hCost
  · rintro _ ⟨R, v, hSplit, rfl⟩
    have hR := A.norm_le_of_hasRelativePolyhedralMassBound _
      (A.hasRelativePolyhedralMassBound_project R.hasAmbientMassBound_modTwoClass)
    have hMass : ((A.quotientRectifiableMetricOneCurrent R).control : Measure (TorusOrbit G basis)).real univ =
        R.toVectorMeasure.variation.real univ := by
      rw [A.quotientRectifiableMetricOneCurrent_control R, measureReal_def, measureReal_def,
        Measure.map_apply (continuous_torusOrbitProjection G basis).measurable MeasurableSet.univ, preimage_univ]
    change x = A.projectRelativePolyhedralOneCompletion R.modTwoClass + (Q v.val).val at hSplit
    rw [hSplit, hMass]
    exact (norm_add_le _ _).trans (add_le_add hR (A.norm_quotientRelativeFillingProjection_le_area hEffective v))

end MinMax.FlatTorus.AffineTorusAction
