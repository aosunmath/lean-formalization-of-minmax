import MinMax.FlatTorus.QuotientProjectedNormalFlatCosts
import MinMax.FlatTorus.QuotientRelativeZeroComponent

/-! # The relative completion of projected rectifiable metric actions -/

namespace MinMax.FlatTorus.AffineTorusAction

open Function Set Topology UniformSpace

variable {G : Type*} [Group G] [Fintype G] {basis : LatticeBasis} (A : AffineTorusAction G basis)

attribute [local instance] torusAmbientPolyhedralFlatGroup

/-- Formal polyhedral chains have the corresponding image in the completion
under the map defined from projected rectifiable metric classes. -/
theorem relativeProjectedRectifiableMetricToCompletion_polyhedral
    (hEffective : ∀ g : G, A.linear g = 1 → A.translation g = 0 → g = 1)
    (x : A.RelativePolyhedralOneChains) :
    letI := A.torusMulAction
    letI := A.orbitMetric
    A.relativeProjectedRectifiableMetricToCompletion hEffective
      (A.relativeSegmentMetricToProjectedRectifiable (A.relativePolyhedralToMetricCurrent x)) =
      (x : Completion A.RelativePolyhedralOneChains) := by
  let _ := A.torusMulAction
  let _ := A.orbitMetric
  obtain ⟨y, rfl⟩ := QuotientAddGroup.mk_surjective x
  obtain ⟨P, rfl⟩ := QuotientAddGroup.mk_surjective y
  obtain ⟨R, hR, hClass⟩ := exists_rectifiable_presentation_of_polyhedral P
  change A.relativeProjectedRectifiableMetricToCompletion hEffective
    (A.relativeSegmentMetricToProjectedRectifiable (A.signedPolyhedralToRelativeMetric P)) = _
  rw [A.relativeSegmentMetricToProjectedRectifiable_signedPolyhedral P R hR,
    A.relativeProjectedRectifiableMetricToCompletion_class, hClass,
    A.projectRelativePolyhedralOneCompletion_coe]
  rfl

/-- The seminorm on projected rectifiable actions is the infimum of their
projected costs with rectifiable remainders and rectifiable filling boundaries. -/
noncomputable def relativeProjectedNormalFlatSeminorm
    (hEffective : ∀ g : G, A.linear g = 1 → A.translation g = 0 → g = 1) :
    letI := A.torusMulAction
    letI := A.orbitMetric
    AddGroupSeminorm A.RelativeProjectedRectifiableMetricActions := by
  let _ := A.torusMulAction
  let _ := A.orbitMetric
  let J := A.relativeProjectedRectifiableMetricToCompletion hEffective
  have h (T : A.RelativeProjectedRectifiableMetricActions) :
      sInf (A.relativeProjectedNormalFlatCosts T) = ‖J T‖ :=
    A.sInf_relativeProjectedNormalFlatCosts_eq_completion_norm hEffective T
  refine ⟨fun T => sInf (A.relativeProjectedNormalFlatCosts T), ?_, ?_, ?_⟩
  · rw [h, map_zero, norm_zero]
  · intro T S
    rw [h, h, h, map_add]
    exact norm_add_le _ _
  · intro T
    rw [h, h, map_neg, norm_neg]

/-- The additive group topology given by the projected flat cost seminorm. -/
@[instance_reducible] noncomputable def relativeProjectedNormalFlatGroup
    (hEffective : ∀ g : G, A.linear g = 1 → A.translation g = 0 → g = 1) :
    letI := A.torusMulAction
    letI := A.orbitMetric
    SeminormedAddCommGroup A.RelativeProjectedRectifiableMetricActions :=
  letI := A.torusMulAction
  letI := A.orbitMetric
  (A.relativeProjectedNormalFlatSeminorm hEffective).toSeminormedAddCommGroup

theorem isometry_relativeProjectedRectifiableMetricToCompletion
    (hEffective : ∀ g : G, A.linear g = 1 → A.translation g = 0 → g = 1) :
    letI := A.torusMulAction
    letI := A.orbitMetric
    letI := A.relativeProjectedNormalFlatGroup hEffective
    Isometry (A.relativeProjectedRectifiableMetricToCompletion hEffective) := by
  let _ := A.torusMulAction
  let _ := A.orbitMetric
  let _ := A.relativeProjectedNormalFlatGroup hEffective
  apply Isometry.of_dist_eq
  intro T S
  rw [dist_eq_norm, dist_eq_norm, ← map_sub]
  exact (A.sInf_relativeProjectedNormalFlatCosts_eq_completion_norm hEffective (T - S)).symm

/-- Completion in the projected normal flat cost gives the formal relative
flat completion. -/
noncomputable def relativeProjectedNormalFlatCompletionEquiv
    (hEffective : ∀ g : G, A.linear g = 1 → A.translation g = 0 → g = 1) :
    letI := A.torusMulAction
    letI := A.orbitMetric
    letI := A.relativeProjectedNormalFlatGroup hEffective
    Completion A.RelativeProjectedRectifiableMetricActions ≃ᵢ Completion A.RelativePolyhedralOneChains := by
  let _ := A.torusMulAction
  let _ := A.orbitMetric
  let _ := A.relativeProjectedNormalFlatGroup hEffective
  let J := A.relativeProjectedRectifiableMetricToCompletion hEffective
  have hJ : Isometry J := A.isometry_relativeProjectedRectifiableMetricToCompletion hEffective
  let F := Completion.extension J
  have hF : Isometry F := hJ.completion_extension
  have hDense : DenseRange F := Completion.denseRange_coe.mono (by
    rintro _ ⟨x, rfl⟩
    let C := A.relativeSegmentMetricToProjectedRectifiable (A.relativePolyhedralToMetricCurrent x)
    exact ⟨(C : Completion A.RelativeProjectedRectifiableMetricActions),
      (Completion.extension_coe hJ.uniformContinuous C).trans
        (A.relativeProjectedRectifiableMetricToCompletion_polyhedral hEffective x)⟩)
  have hSurj : Surjective F := by
    intro x
    have hx := hDense x
    rwa [hF.isClosedEmbedding.isClosed_range.closure_eq] at hx
  exact ⟨Equiv.ofBijective F ⟨hF.injective, hSurj⟩, hF⟩

/-- The relative cycle space agrees with the closure of the projected
polyhedral cycles in the normal flat-cost topology. -/
theorem relativeProjectedNormalFlatCompletionEquiv_image_closure_cycles
    (hEffective : ∀ g : G, A.linear g = 1 → A.translation g = 0 → g = 1) :
    letI := A.torusMulAction
    letI := A.orbitMetric
    letI := A.relativeProjectedNormalFlatGroup hEffective
    (A.relativeProjectedNormalFlatCompletionEquiv hEffective) ''
      closure ((fun x : A.RelativePolyhedralOneChains =>
        (A.relativeSegmentMetricToProjectedRectifiable (A.relativePolyhedralToMetricCurrent x) :
          Completion A.RelativeProjectedRectifiableMetricActions)) ''
        (A.relativePolyhedralBoundaryOne.ker : Set A.RelativePolyhedralOneChains)) =
      A.completedRelativeCycles := by
  let _ := A.torusMulAction
  let _ := A.orbitMetric
  let _ := A.relativeProjectedNormalFlatGroup hEffective
  let E := A.relativeProjectedNormalFlatCompletionEquiv hEffective
  have hCycles : A.completedRelativeCycles = closure A.relativePolyhedralCyclesInCompletion := by
    ext x
    exact A.relativeEndpointCompletion_eq_zero_iff x
  rw [hCycles]
  change E.toHomeomorph '' closure _ = _
  rw [E.toHomeomorph.image_closure, image_image]
  congr 1
  exact image_congr fun x _ =>
    (Completion.extension_coe (A.isometry_relativeProjectedRectifiableMetricToCompletion hEffective).uniformContinuous
      (A.relativeSegmentMetricToProjectedRectifiable (A.relativePolyhedralToMetricCurrent x))).trans
      (A.relativeProjectedRectifiableMetricToCompletion_polyhedral hEffective x)

end MinMax.FlatTorus.AffineTorusAction
