import MinMax.FlatTorus.QuotientRectifiableMetricCurrent
import MinMax.FlatTorus.QuotientRelativeEndpointSegments
import MinMax.FlatTorus.TorusRectifiableMetricAction

/-! # Finite signed endpoint approximations of projected quotient currents -/

namespace MinMax.FlatTorus.AffineTorusAction

open MeasureTheory Metric Set UniformSpace
open MinMax.MetricCurrent
open scoped NNReal

variable {G : Type*} [Group G] [Fintype G] {basis : LatticeBasis} (A : AffineTorusAction G basis)

attribute [local instance] torusAmbientPolyhedralFlatGroup

/-- Variation approximation by finite weighted arcs controls both the
formal relative endpoint and the signed endpoint action uniformly over
unit-Lipschitz scalar tests. No finite-boundary assumption on the original
torus lift is needed. -/
theorem exists_finiteSignedEndpoint_approximation
    (R : TorusIntegerRectifiableOne basis) {ε : ℝ} (hε : 0 < ε) :
    letI := A.torusMulAction
    letI := A.orbitMetric
    ∃ (d : Torus basis →₀ ℤ) (P : torusPolyhedralOneChains basis),
      (HasTorusFiniteOrientedBoundary P.val d) ∧
      dist (A.relativeEndpointCompletion (A.projectRelativePolyhedralOneCompletion R.modTwoClass))
        (A.relativeEndpointCompletion (A.projectRelativePolyhedralOneCompletion
          (torusPolyhedralOneChainModTwo basis P : TorusAmbientFlatChains basis))) < ε ∧
      ∀ π : LipschitzTest (TorusOrbit G basis), π.lipschitzConstant = 1 →
        |(A.quotientRectifiableMetricOneCurrent R).action (LipschitzTest.const 1) π -
          MinMax.flatCurrentAtomEval π (d.mapDomain (torusOrbitProjection G basis))| < ε := by
  let _ := A.torusMulAction
  let _ := A.orbitMetric
  obtain ⟨V, hV, hNear⟩ := R.exists_embeddedArcMeasure_variation_approximation hε
  obtain ⟨S, hS⟩ := torusEmbeddedArcMeasures_le_integerRectifiable hV
  have hDiff : R.toVectorMeasure - S.toVectorMeasure ∈ torusIntegerRectifiableOneMeasures basis :=
    sub_mem R.toRectifiableMeasure.property S.toRectifiableMeasure.property
  obtain ⟨J, hJ⟩ := hDiff
  have hJMass : J.toVectorMeasure.variation.real univ < ε := by
    rwa [hJ, hS]
  let W : torusArcGeneratedOneChains basis := ⟨V, torusEmbeddedArcMeasures_le_arcGenerated hV⟩
  let d := torusArcGeneratedEndpoint basis W
  have hBoundary : HasTorusFiniteOrientedBoundary S.toVectorMeasure d :=
    hS.symm ▸ hasTorusFiniteOrientedBoundary_torusArcGeneratedEndpoint W
  obtain ⟨P, hP, _⟩ := hBoundary.exists_polyhedral_correction
  have hPEnd : HasTorusFiniteOrientedBoundary P.val d := hP ▸ torusPolyhedralEndpoint_spec P
  have hReduction : J.toRectifiableMeasure = R.toRectifiableMeasure - S.toRectifiableMeasure :=
    Subtype.ext hJ
  have hClass : J.modTwoClass = R.modTwoClass - S.modTwoClass := by
    rw [← torusIntegerRectifiableOneReduction_of_presentation, hReduction, map_sub,
      torusIntegerRectifiableOneReduction_of_presentation,
      torusIntegerRectifiableOneReduction_of_presentation]
  have hAction : J.metricOneCurrent.action = R.metricOneCurrent.action - S.metricOneCurrent.action := by
    rw [← torusRectifiableToMetricAction_of_presentation J, hReduction, map_sub,
      torusRectifiableToMetricAction_of_presentation, torusRectifiableToMetricAction_of_presentation]
  refine ⟨d, P, hPEnd, ?_, ?_⟩
  · have hReplace : A.relativeEndpointCompletion (A.projectRelativePolyhedralOneCompletion S.modTwoClass) =
        A.relativeEndpointCompletion (A.projectRelativePolyhedralOneCompletion
          (torusPolyhedralOneChainModTwo basis P : TorusAmbientFlatChains basis)) := by
      rw [A.relativeEndpointCompletion_project, A.relativeEndpointCompletion_project,
        torusAmbientEndpoint_rectifiable_eq_of_exact_boundary S d hBoundary P hP]
    rw [← hReplace, dist_eq_norm, ← map_sub, ← map_sub, ← hClass,
      A.norm_relativeEndpointCompletion_eq_infDist]
    have hZero : 0 ∈ A.relativePolyhedralCyclesInCompletion :=
      ⟨0, A.relativePolyhedralBoundaryOne.ker.zero_mem, Completion.coe_zero⟩
    have hEndpoint := infDist_le_dist_of_mem
      (x := A.projectRelativePolyhedralOneCompletion J.modTwoClass) hZero
    rw [dist_zero_right] at hEndpoint
    exact hEndpoint.trans_lt ((A.norm_projectRelativePolyhedralOneCompletion_le _).trans_lt
      (J.norm_modTwoClass_le_mass.trans_lt hJMass))
  · intro π hπ
    rw [← A.quotientRectifiableMetricOneCurrent_boundary S d hBoundary]
    let q := torusOrbitProjection G basis
    let hq := A.lipschitzWith_orbitProjection
    let Pπ := π.comp q hq
    let f : LipschitzTest (Torus basis) := LipschitzTest.const 1
    have hOne : (LipschitzTest.const 1).comp q hq = f := by
      simp only [LipschitzTest.comp, LipschitzTest.const, Function.comp_def, zero_mul, f]
    change |R.metricOneCurrent.action ((LipschitzTest.const 1).comp q hq) Pπ -
      S.metricOneCurrent.action ((LipschitzTest.const 1).comp q hq) Pπ| < ε
    rw [hOne]
    have hDiffAction := congrFun (congrFun hAction f) Pπ
    change J.metricOneCurrent.action f Pπ =
      R.metricOneCurrent.action f Pπ - S.metricOneCurrent.action f Pπ at hDiffAction
    rw [← hDiffAction]
    have hBound := J.metricOneCurrent.mass_le f Pπ
    have hLip : Pπ.lipschitzConstant = 1 := by simp only [Pπ, LipschitzTest.comp, hπ, mul_one]
    rw [hLip, NNReal.coe_one, one_mul, J.metricOneCurrent_control] at hBound
    change |J.metricOneCurrent.action f Pπ| ≤
      ∫ x, |(1 : ℝ)| ∂J.toVectorMeasure.variation at hBound
    have hConst : (∫ x, |(1 : ℝ)| ∂J.toVectorMeasure.variation) =
        J.toVectorMeasure.variation.real univ := by simp
    rw [hConst] at hBound
    exact hBound.trans_lt hJMass

end MinMax.FlatTorus.AffineTorusAction
