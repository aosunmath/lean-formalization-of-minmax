import MinMax.FlatTorus.QuotientFiniteEndpointCurrentFaithfulness
import MinMax.FlatTorus.QuotientProjectedNormalFlatCompletion
import MinMax.FlatTorus.QuotientRelativeCompletedCarrier
import MinMax.FlatTorus.QuotientRelativeCurrentEndpoints
import MinMax.FlatTorus.TorusRectifiableRepresentativeEquivalence

/-! # Projected finite-mass metric cycles and formal relative cycles -/

namespace MinMax.FlatTorus.AffineTorusAction

open Filter MeasureTheory Set UniformSpace

variable {G : Type*} [Group G] [Fintype G] {basis : LatticeBasis} (A : AffineTorusAction G basis)

attribute [local instance] torusAmbientPolyhedralFlatGroup

/-- The projected metric cycle condition uses the finite signed boundary of
a rectifiable representative and tests it modulo doubles and mirrors. -/
def IsProjectedRectifiableMetricCycle
    (T : letI := A.torusMulAction; letI := A.orbitMetric; A.RelativeProjectedRectifiableMetricActions) : Prop :=
  letI := A.torusMulAction
  letI := A.orbitMetric
  ∃ (R : TorusIntegerRectifiableOne basis) (d : Torus basis →₀ ℤ),
    A.relativeProjectedRectifiableMetricClass R = T ∧
    HasTorusFiniteOrientedBoundary R.toVectorMeasure d ∧
    ∃ e : TorusOrbit G basis →₀ ℤ, ∀ f : TorusOrbit G basis → ℝ,
      LipschitzWith 1 f → (∀ q ∈ A.quotientMirrorLocus, f q = 0) →
      MinMax.flatCurrentAtomEval f (d.mapDomain (torusOrbitProjection G basis)) =
        MinMax.flatCurrentAtomEval f (2 • e)

private theorem exists_rectifiable_finiteEndpoint_of_finiteMassCycle
    (hEffective : ∀ g : G, A.linear g = 1 → A.translation g = 0 → g = 1)
    (x : Completion A.RelativePolyhedralOneChains) (hx : x ∈ A.completedRelativeCycles)
    {B : ℝ} (hB : A.HasRelativePolyhedralMassBound x B) :
    ∃ (R : TorusIntegerRectifiableOne basis) (d : Torus basis →₀ ℤ),
      HasTorusFiniteOrientedBoundary R.toVectorMeasure d ∧
      A.projectRelativePolyhedralOneCompletion R.modTwoClass = x := by
  let _ := A.torusMulAction
  let _ := A.orbitMetric
  obtain ⟨p, y, _, hxy⟩ := A.exists_finitePerimeterBoundary_add_polyhedralCycle hEffective x hx (hB.transfer A)
  obtain ⟨f, hfClass⟩ := A.exists_finitePerimeterFilling_of_completedRelativeBoundary hEffective y
  obtain ⟨U, hUFin, hU⟩ := (torusAreaDensityPerimeter_ne_top_iff f.val.val).mp f.property
  let _ := hUFin
  have hInt : ∀ᵐ q ∂latticeArea basis, ∃ k : ℤ, f.val.val q = k :=
    f.val.property.mono fun _ h => h.elim
      (fun h => ⟨0, by simpa only [Int.cast_zero] using h⟩)
      (fun h => ⟨1, by simpa only [Int.cast_one] using h⟩)
  have hDensity := hasTorusRelativeDensity_of_areaIntegerDensityBoundary f.val.val hInt U hU
  obtain ⟨W, hW, hWEnd⟩ := hDensity.exists_rectifiableCycle 0
    (by simpa only [ZeroMemClass.coe_zero] using totalVector_eq_zero_of_areaIntegerDensityBoundary f.val.val U hU)
  have hWClass : A.projectRelativePolyhedralOneCompletion W.modTwoClass = y.val.val := by
    rw [W.modTwoClass_eq_integerDensityAmbientBoundary ⟨f.val.val, hInt⟩ (by simpa only [hW] using hU)]
    change A.projectRelativePolyhedralOneCompletion (torusIndicatorBoundaryInAmbientCompletion basis
      (IndicatorFilling.project (latticeArea basis) (densityParityFilling f.val.val hInt))) = y.val.val
    have hParity : densityParityFilling f.val.val hInt = f.val := Subtype.ext (densityParity_eq_of_indicator f.val)
    rw [hParity]
    exact hfClass
  obtain ⟨p₂, hp₂⟩ := QuotientAddGroup.mk_surjective p
  obtain ⟨P, hP⟩ := QuotientAddGroup.mk_surjective p₂
  obtain ⟨Q, hQ, hQClass⟩ := exists_rectifiable_presentation_of_polyhedral P
  have hQEnd : HasTorusFiniteOrientedBoundary Q.toVectorMeasure (torusPolyhedralEndpoint basis P) := by
    rw [hQ]
    exact torusPolyhedralEndpoint_spec P
  have hPClass : A.projectRelativePolyhedralOne (torusPolyhedralOneChainModTwo basis P) = p :=
    (congrArg A.projectRelativePolyhedralOne hP).trans hp₂
  obtain ⟨R, hR⟩ := (W.toRectifiableMeasure + Q.toRectifiableMeasure).property
  have hRMeasure : R.toVectorMeasure = W.toVectorMeasure + Q.toVectorMeasure := hR
  refine ⟨R, torusPolyhedralEndpoint basis P, ?_, ?_⟩
  · intro ψ hψ
    let ω : ContinuousOneForm basis := ⟨testDerivative ψ, continuous_testDerivative hψ⟩
    change vectorMeasureOneFormEval R.toVectorMeasure ω = _
    rw [hRMeasure, vectorMeasureOneFormEval_add _ _ ω.continuous.measurable ω.norm_coe_le_norm]
    change vectorMeasureOneFormEval W.toVectorMeasure (testDerivative ψ) +
      vectorMeasureOneFormEval Q.toVectorMeasure (testDerivative ψ) = _
    rw [hWEnd ψ hψ, hQEnd ψ hψ, map_zero, zero_add]
  · have hRR : R.toRectifiableMeasure = W.toRectifiableMeasure + Q.toRectifiableMeasure := Subtype.ext hR
    have hMod : R.modTwoClass = W.modTwoClass + Q.modTwoClass := by
      simpa only [map_add, torusIntegerRectifiableOneReduction_of_presentation] using
        congrArg (torusIntegerRectifiableOneReduction basis) hRR
    rw [hMod, map_add, hWClass, hQClass, A.projectRelativePolyhedralOneCompletion_coe, hPClass]
    exact hxy

/-- The intrinsic finite-endpoint projected metric cycles are isometric to
the finite-mass part of the formal relative cycle space for the projected
rectifiable flat costs. -/
noncomputable def relativeFiniteMassProjectedMetricCycleEquiv
    (hEffective : ∀ g : G, A.linear g = 1 → A.translation g = 0 → g = 1) :
    letI := A.torusMulAction
    letI := A.orbitMetric
    letI := A.relativeProjectedNormalFlatGroup hEffective
    {T : A.RelativeProjectedRectifiableMetricActions // A.IsProjectedRectifiableMetricCycle T} ≃ᵢ
      {x : Completion A.RelativePolyhedralOneChains // x ∈ A.completedRelativeCycles ∧
        ∃ B, A.HasRelativePolyhedralMassBound x B} := by
  let _ := A.torusMulAction
  let _ := A.orbitMetric
  let _ := A.relativeProjectedNormalFlatGroup hEffective
  let J := A.relativeProjectedRectifiableMetricToCompletion hEffective
  let f : {T : A.RelativeProjectedRectifiableMetricActions // A.IsProjectedRectifiableMetricCycle T} →
      {x : Completion A.RelativePolyhedralOneChains // x ∈ A.completedRelativeCycles ∧
        ∃ B, A.HasRelativePolyhedralMassBound x B} := fun T => ⟨J T.val, by
    obtain ⟨R, d, hT, hR, hCycle⟩ := T.property
    have hJ : J T.val = A.projectRelativePolyhedralOneCompletion R.modTwoClass := by
      rw [← hT]
      exact A.relativeProjectedRectifiableMetricToCompletion_class hEffective R
    rw [hJ]
    exact ⟨(A.relativeEndpointCompletion_project_eq_zero_iff_current_tests R d hR).mpr hCycle,
      _, A.hasRelativePolyhedralMassBound_project R.hasAmbientMassBound_modTwoClass⟩⟩
  have hInj : Function.Injective f := by
    intro T S he
    obtain ⟨R, d, hR, hREnd, _⟩ := T.property
    obtain ⟨Q, e, hQ, hQEnd, _⟩ := S.property
    have hEq : J T.val = J S.val := congrArg Subtype.val he
    rw [← hR, ← hQ, A.relativeProjectedRectifiableMetricToCompletion_class,
      A.relativeProjectedRectifiableMetricToCompletion_class] at hEq
    have hClasses := (A.relativeProjectedRectifiableMetricClass_eq_iff_of_finiteBoundary
      hEffective R Q d e hREnd hQEnd).mpr hEq
    exact Subtype.ext (hR.symm.trans (hClasses.trans hQ))
  have hSurj : Function.Surjective f := by
    intro x
    obtain ⟨hCycle, B, hB⟩ := x.property
    obtain ⟨R, d, hEnd, hRep⟩ := A.exists_rectifiable_finiteEndpoint_of_finiteMassCycle hEffective x.val hCycle hB
    have hTests : A.IsProjectedRectifiableMetricCycle (A.relativeProjectedRectifiableMetricClass R) := by
      refine ⟨R, d, rfl, hEnd, (A.relativeEndpointCompletion_project_eq_zero_iff_current_tests R d hEnd).mp ?_⟩
      rw [hRep]
      exact hCycle
    exact ⟨⟨A.relativeProjectedRectifiableMetricClass R, hTests⟩,
      Subtype.ext ((A.relativeProjectedRectifiableMetricToCompletion_class hEffective R).trans hRep)⟩
  refine ⟨Equiv.ofBijective f ⟨hInj, hSurj⟩, Isometry.of_dist_eq fun T S => ?_⟩
  change dist (J T.val) (J S.val) = dist T.val S.val
  exact (A.isometry_relativeProjectedRectifiableMetricToCompletion hEffective).dist_eq _ _

/-- A projected relative metric cycle admits a representative at flat
distance zero whose length control equals its relaxed mass. -/
theorem exists_projectedMetricCycle_representative_with_exact_mass
    (hEffective : ∀ g : G, A.linear g = 1 → A.translation g = 0 → g = 1) :
    letI := A.torusMulAction
    letI := A.orbitMetric
    letI := A.relativeProjectedNormalFlatGroup hEffective
    ∀ T : {T : A.RelativeProjectedRectifiableMetricActions // A.IsProjectedRectifiableMetricCycle T},
      ∃ R : TorusIntegerRectifiableOne basis,
        dist (A.relativeProjectedRectifiableMetricClass R) T.val = 0 ∧
        ∀ B : ℝ, A.HasRelativePolyhedralMassBound (A.relativeFiniteMassProjectedMetricCycleEquiv hEffective T).val B ↔
          ((A.quotientRectifiableMetricOneCurrent R).control : Measure (TorusOrbit G basis)).real univ ≤ B := by
  let _ := A.torusMulAction
  let _ := A.orbitMetric
  let _ := A.relativeProjectedNormalFlatGroup hEffective
  intro T
  let x := A.relativeFiniteMassProjectedMetricCycleEquiv hEffective T
  obtain ⟨hx, B, hB⟩ := x.property
  obtain ⟨R, hR, hMass⟩ := A.exists_relativeCycle_rectifiableMetricRepresentative hEffective x.val hx hB
  refine ⟨R, ?_, hMass⟩
  rw [← (A.isometry_relativeProjectedRectifiableMetricToCompletion hEffective).dist_eq,
    A.relativeProjectedRectifiableMetricToCompletion_class, hR]
  change dist x.val x.val = 0
  exact dist_self _

end MinMax.FlatTorus.AffineTorusAction
