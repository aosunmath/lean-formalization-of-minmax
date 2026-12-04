import MinMax.FlatTorus.QuotientRelativeMetricPolyhedralEquiv
import MinMax.FlatTorus.QuotientRelativeZeroComponent
import MinMax.FlatTorus.TorusMetricAreaCurrent

/-! # Flat costs of relative polyhedral metric actions -/

namespace MinMax.FlatTorus.AffineTorusAction

open MeasureTheory Set UniformSpace
open MinMax.MetricCurrent

variable {G : Type*} [Group G] [Fintype G] {basis : LatticeBasis} (A : AffineTorusAction G basis)

attribute [local instance] torusAmbientPolyhedralFlatGroup

/-- A torus polyhedral density acts on three intrinsic quotient tests by
pulling them back to the torus density action. -/
noncomputable def quotientPolyhedralMetricAreaAction (u : torusPolyhedralDensities basis) :
    letI := A.torusMulAction
    letI := A.orbitMetric
    LipschitzTest (TorusOrbit G basis) → A.QuotientMetricTestPairAction :=
  letI := A.torusMulAction
  letI := A.orbitMetric
  fun f π ρ => torusDensityCurrentAction u.val
    (f.comp (torusOrbitProjection G basis) A.lipschitzWith_orbitProjection)
    (π.comp (torusOrbitProjection G basis) A.lipschitzWith_orbitProjection)
    (ρ.comp (torusOrbitProjection G basis) A.lipschitzWith_orbitProjection)

/-- The metric boundary of a projected polyhedral density is the signed
intrinsic segment action of any signed presentation of its torus boundary. -/
theorem quotientPolyhedralMetricAreaAction_boundary (u : torusPolyhedralDensities basis)
    (W : OrientedSegmentSum) (hW : signedSegmentSumToTorusPolyhedral basis W = torusPolyhedralBoundary basis u) :
    letI := A.torusMulAction
    letI := A.orbitMetric
    A.quotientPolyhedralMetricAreaAction u (LipschitzTest.const 1) =
      A.orientedSegmentSumToMetricAction W := by
  let _ := A.torusMulAction
  let _ := A.orbitMetric
  obtain ⟨T, hT⟩ := exists_metricOneCurrent_signedSegmentSum (basis := basis) W
  have hRep : RepresentsTorusVectorMeasure T (torusPolyhedralBoundary basis u).val := by
    intro f π hπ
    rw [hT, ← hW]
    exact signedSegmentSumToTorusMetricAction_smooth W f π hπ
  funext f π
  rw [A.orientedSegmentSumToMetricAction_eq_torus_pullback W f π, ← hT]
  let q := torusOrbitProjection G basis
  let J := A.lipschitzWith_orbitProjection
  change torusDensityCurrentAction u.val ((LipschitzTest.const 1).comp q J)
    (f.comp q J) (π.comp q J) = T.action (f.comp q J) (π.comp q J)
  have hOne : (LipschitzTest.const 1).comp q J = LipschitzTest.const 1 := by
    simp only [LipschitzTest.comp, LipschitzTest.const, zero_mul, Function.comp_def]
  rw [hOne]
  exact torusDensityCurrentAction_one_eq_metricOneCurrent u.val (torusPolyhedralBoundary basis u).val
    T (torusPolyhedralBoundary_apply u) hRep _ _

private theorem quotientPolyhedralMetricAreaAction_boundary_mem (u : torusPolyhedralDensities basis) :
    letI := A.torusMulAction
    letI := A.orbitMetric
    A.quotientPolyhedralMetricAreaAction u (LipschitzTest.const 1) ∈ A.signedSegmentMetricActions := by
  let _ := A.torusMulAction
  let _ := A.orbitMetric
  obtain ⟨W, hW⟩ := surjective_signedSegmentSumToTorusPolyhedral (torusPolyhedralBoundary basis u)
  refine ⟨W, (A.quotientPolyhedralMetricAreaAction_boundary u W hW).symm⟩

/-- Take the metric boundary of a projected polyhedral density and pass to
its relative mod-two test class. -/
noncomputable def quotientPolyhedralMetricBoundary (u : torusPolyhedralDensities basis) :
    letI := A.torusMulAction
    letI := A.orbitMetric
    A.RelativeSegmentMetricCurrentClasses :=
  letI := A.torusMulAction
  letI := A.orbitMetric
  QuotientAddGroup.mk ⟨A.quotientPolyhedralMetricAreaAction u (LipschitzTest.const 1),
    A.quotientPolyhedralMetricAreaAction_boundary_mem u⟩

theorem quotientPolyhedralMetricBoundary_eq (u : torusPolyhedralDensities basis) :
    letI := A.torusMulAction
    letI := A.orbitMetric
    A.quotientPolyhedralMetricBoundary u = A.relativePolyhedralToMetricCurrent
      (A.relativePolyhedralBoundaryTwo (A.projectRelativePolyhedralTwo u)) := by
  let _ := A.torusMulAction
  let _ := A.orbitMetric
  obtain ⟨W, hW⟩ := surjective_signedSegmentSumToTorusPolyhedral (torusPolyhedralBoundary basis u)
  let B : A.SignedSegmentMetricAction := ⟨A.quotientPolyhedralMetricAreaAction u (LipschitzTest.const 1),
    A.quotientPolyhedralMetricAreaAction_boundary_mem u⟩
  change (QuotientAddGroup.mk B : A.RelativeSegmentMetricCurrentClasses) = _
  rw [A.relativePolyhedralBoundaryTwo_project]
  change (QuotientAddGroup.mk B : A.RelativeSegmentMetricCurrentClasses) =
    A.signedPolyhedralToRelativeMetric (torusPolyhedralBoundary basis u)
  rw [← hW, A.signedPolyhedralToRelativeMetric_segmentSum]
  exact congrArg QuotientAddGroup.mk (Subtype.ext (A.quotientPolyhedralMetricAreaAction_boundary u W hW))

/-- Flat decompositions given by projected polyhedral metric actions, with
length and area costs of the chosen torus lifts. -/
def relativeSegmentMetricPolyhedralFlatCosts :
    letI := A.torusMulAction
    letI := A.orbitMetric
    A.RelativeSegmentMetricCurrentClasses → Set ℝ :=
  letI := A.torusMulAction
  letI := A.orbitMetric
  fun T => {c | ∃ (R : torusPolyhedralOneChains basis) (u : torusPolyhedralDensities basis),
    T = A.signedPolyhedralToRelativeMetric R + A.quotientPolyhedralMetricBoundary u ∧
    c = R.val.variation.real univ + ‖u.val‖}

/-- Relative polyhedral chains and intrinsic segment actions have exactly
the same attainable flat costs among projected polyhedral decompositions. -/
theorem relativeSegmentMetricPolyhedralFlatCosts_eq
    (hEffective : ∀ g : G, A.linear g = 1 → A.translation g = 0 → g = 1)
    (x : A.RelativePolyhedralOneChains) :
    letI := A.torusMulAction
    letI := A.orbitMetric
    A.relativeSegmentMetricPolyhedralFlatCosts (A.relativePolyhedralToMetricCurrent x) =
      A.relativePolyhedralFlatCosts x := by
  let _ := A.torusMulAction
  let _ := A.orbitMetric
  ext c
  constructor
  · rintro ⟨R, u, h, rfl⟩
    refine ⟨R, u, A.relativePolyhedralToMetricCurrent_injective hEffective ?_, rfl⟩
    rw [map_add, ← A.quotientPolyhedralMetricBoundary_eq u]
    exact h
  · rintro ⟨R, u, h, rfl⟩
    refine ⟨R, u, ?_, rfl⟩
    rw [h, map_add, ← A.quotientPolyhedralMetricBoundary_eq u]
    rfl

/-- The infimum of the metric-action polyhedral flat costs is the relative
polyhedral flat norm. -/
theorem sInf_relativeSegmentMetricPolyhedralFlatCosts_eq_norm
    (hEffective : ∀ g : G, A.linear g = 1 → A.translation g = 0 → g = 1)
    (x : A.RelativePolyhedralOneChains) :
    letI := A.torusMulAction
    letI := A.orbitMetric
    sInf (A.relativeSegmentMetricPolyhedralFlatCosts (A.relativePolyhedralToMetricCurrent x)) = ‖x‖ := by
  let _ := A.torusMulAction
  let _ := A.orbitMetric
  rw [A.relativeSegmentMetricPolyhedralFlatCosts_eq hEffective, A.norm_relativePolyhedralOne_eq_sInf_flatCosts]

/-- The flat seminorm on the intrinsic segment action group is the infimum
of costs of its projected polyhedral metric decompositions. -/
noncomputable def relativeSegmentMetricPolyhedralSeminorm
    (hEffective : ∀ g : G, A.linear g = 1 → A.translation g = 0 → g = 1) :
    letI := A.torusMulAction
    letI := A.orbitMetric
    AddGroupSeminorm A.RelativeSegmentMetricCurrentClasses := by
  let _ := A.torusMulAction
  let _ := A.orbitMetric
  let e := A.relativePolyhedralMetricCurrentEquiv hEffective
  have h (T : A.RelativeSegmentMetricCurrentClasses) :
      sInf (A.relativeSegmentMetricPolyhedralFlatCosts T) = ‖e.symm T‖ := by
    have he : A.relativePolyhedralToMetricCurrent (e.symm T) = T := e.apply_symm_apply T
    rw [← he, A.sInf_relativeSegmentMetricPolyhedralFlatCosts_eq_norm hEffective]
    exact congrArg norm (e.symm_apply_apply (e.symm T)).symm
  refine ⟨fun T => sInf (A.relativeSegmentMetricPolyhedralFlatCosts T), ?_, ?_, ?_⟩
  · rw [h, map_zero, norm_zero]
  · intro T S
    rw [h, h, h, map_add]
    exact norm_add_le _ _
  · intro T
    rw [h, h, map_neg, norm_neg]

/-- The seminormed group of segment actions for projected polyhedral flat
costs. -/
@[instance_reducible] noncomputable def relativeSegmentMetricPolyhedralGroup
    (hEffective : ∀ g : G, A.linear g = 1 → A.translation g = 0 → g = 1) :
    letI := A.torusMulAction
    letI := A.orbitMetric
    SeminormedAddCommGroup A.RelativeSegmentMetricCurrentClasses :=
  letI := A.torusMulAction
  letI := A.orbitMetric
  (A.relativeSegmentMetricPolyhedralSeminorm hEffective).toSeminormedAddCommGroup

/-- The additive comparison is an isometry for the metric-action flat costs. -/
noncomputable def relativePolyhedralMetricCurrentIsometryEquiv
    (hEffective : ∀ g : G, A.linear g = 1 → A.translation g = 0 → g = 1) :
    letI := A.torusMulAction
    letI := A.orbitMetric
    letI := A.relativeSegmentMetricPolyhedralGroup hEffective
    A.RelativePolyhedralOneChains ≃ᵢ A.RelativeSegmentMetricCurrentClasses := by
  let _ := A.torusMulAction
  let _ := A.orbitMetric
  let _ := A.relativeSegmentMetricPolyhedralGroup hEffective
  refine ⟨(A.relativePolyhedralMetricCurrentEquiv hEffective).toEquiv, Isometry.of_dist_eq fun x y => ?_⟩
  rw [dist_eq_norm, dist_eq_norm]
  change ‖A.relativePolyhedralToMetricCurrent x - A.relativePolyhedralToMetricCurrent y‖ = ‖x - y‖
  rw [← map_sub]
  exact A.sInf_relativeSegmentMetricPolyhedralFlatCosts_eq_norm hEffective (x - y)

/-- Completion of the two relative polyhedral presentations gives the same
flat distance. -/
noncomputable def relativePolyhedralMetricCurrentCompletionEquiv
    (hEffective : ∀ g : G, A.linear g = 1 → A.translation g = 0 → g = 1) :
    letI := A.torusMulAction
    letI := A.orbitMetric
    letI := A.relativeSegmentMetricPolyhedralGroup hEffective
    Completion A.RelativePolyhedralOneChains ≃ᵢ Completion A.RelativeSegmentMetricCurrentClasses := by
  let _ := A.torusMulAction
  let _ := A.orbitMetric
  let _ := A.relativeSegmentMetricPolyhedralGroup hEffective
  let e := A.relativePolyhedralMetricCurrentIsometryEquiv hEffective
  let E := e.toEquiv.toUniformEquivOfIsUniformInducing e.isometry.isUniformInducing
  exact ⟨(Completion.mapEquiv E).toEquiv, e.isometry.completion_map⟩

@[simp] theorem relativePolyhedralMetricCurrentCompletionEquiv_coe
    (hEffective : ∀ g : G, A.linear g = 1 → A.translation g = 0 → g = 1)
    (x : A.RelativePolyhedralOneChains) :
    letI := A.torusMulAction
    letI := A.orbitMetric
    letI := A.relativeSegmentMetricPolyhedralGroup hEffective
    A.relativePolyhedralMetricCurrentCompletionEquiv hEffective (x : Completion A.RelativePolyhedralOneChains) =
      (A.relativePolyhedralToMetricCurrent x : Completion A.RelativeSegmentMetricCurrentClasses) := by
  let _ := A.torusMulAction
  let _ := A.orbitMetric
  let _ := A.relativeSegmentMetricPolyhedralGroup hEffective
  let e := A.relativePolyhedralMetricCurrentIsometryEquiv hEffective
  let E := e.toEquiv.toUniformEquivOfIsUniformInducing e.isometry.isUniformInducing
  exact Completion.mapEquiv_coe E x

/-- The completion isometry takes the formal relative cycle space onto the
flat closure of the intrinsic polyhedral metric cycles. -/
theorem image_completedRelativeCycles_eq_closure_relativeSegmentMetricCycles
    (hEffective : ∀ g : G, A.linear g = 1 → A.translation g = 0 → g = 1) :
    letI := A.torusMulAction
    letI := A.orbitMetric
    letI := A.relativeSegmentMetricPolyhedralGroup hEffective
    (A.relativePolyhedralMetricCurrentCompletionEquiv hEffective) '' A.completedRelativeCycles =
      closure (((↑) : A.RelativeSegmentMetricCurrentClasses → Completion A.RelativeSegmentMetricCurrentClasses) ''
        (A.relativeSegmentMetricEndpoint.ker : Set A.RelativeSegmentMetricCurrentClasses)) := by
  let _ := A.torusMulAction
  let _ := A.orbitMetric
  let _ := A.relativeSegmentMetricPolyhedralGroup hEffective
  let E := A.relativePolyhedralMetricCurrentCompletionEquiv hEffective
  have hComplete : A.completedRelativeCycles = closure A.relativePolyhedralCyclesInCompletion := by
    ext x
    exact A.relativeEndpointCompletion_eq_zero_iff x
  rw [hComplete]
  change E.toHomeomorph '' closure A.relativePolyhedralCyclesInCompletion = _
  rw [E.toHomeomorph.image_closure]
  congr 1
  change E '' A.relativePolyhedralCyclesInCompletion = _
  ext z
  constructor
  · rintro ⟨_, ⟨c, hc, rfl⟩, rfl⟩
    refine ⟨A.relativePolyhedralToMetricCurrent c, ?_, ?_⟩
    · exact (A.relativeSegmentMetricEndpoint_relativePolyhedralToMetricCurrent c).trans hc
    · exact (A.relativePolyhedralMetricCurrentCompletionEquiv_coe hEffective c).symm
  · rintro ⟨T, hT, rfl⟩
    obtain ⟨c, hc, he⟩ := A.exists_relativePolyhedralCycle_of_relativeSegmentMetricCycle T hT
    refine ⟨(c : Completion A.RelativePolyhedralOneChains), ⟨c, hc, rfl⟩, ?_⟩
    rw [A.relativePolyhedralMetricCurrentCompletionEquiv_coe hEffective c, he]

end MinMax.FlatTorus.AffineTorusAction
