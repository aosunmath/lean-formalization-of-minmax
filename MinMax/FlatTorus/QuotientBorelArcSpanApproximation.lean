import MinMax.FlatTorus.TorusRectifiableBorelRestriction
import MinMax.FlatTorus.TorusArcSpanMetricCurrent

/-! # Arc-span approximation of Borel projected currents -/

namespace MinMax.FlatTorus

open MeasureTheory Set
open MinMax.MetricCurrent

variable {basis : LatticeBasis}

/-- An oriented torus current admits arc-span approximations whose action
errors are controlled by the variation error of the corresponding measures. -/
theorem TorusIntegerRectifiableOne.exists_arcSpan_approximation_with_action_error
    (R : TorusIntegerRectifiableOne basis) {ε : ℝ} (hε : 0 < ε) :
    ∃ (P : torusEmbeddedArcMeasures basis) (E : TorusIntegerRectifiableOne basis),
      E.toVectorMeasure.variation.real univ < ε ∧
      (arcSpanMetricOneCurrent P).action - R.metricOneCurrent.action = E.metricOneCurrent.action := by
  obtain ⟨U, hU, hNear⟩ := R.exists_embeddedArcMeasure_variation_approximation hε
  let P : torusEmbeddedArcMeasures basis := ⟨U, hU⟩
  let V : torusIntegerRectifiableOneMeasures basis := ⟨U, torusEmbeddedArcMeasures_le_integerRectifiable hU⟩
  obtain ⟨E, hE⟩ := (V - R.toRectifiableMeasure).property
  obtain ⟨Q, hQ⟩ := V.property
  have hEV : E.toVectorMeasure = V.val - R.toVectorMeasure := hE
  have hEq : E.toRectifiableMeasure = V - R.toRectifiableMeasure := Subtype.ext hE
  have hQEq : Q.toRectifiableMeasure = V := Subtype.ext hQ
  have hArc := (arcSpanMetricOneCurrent_represents P).action_eq (hQ ▸ Q.metricOneCurrent_represents)
  have hAction := congrArg (torusRectifiableToMetricAction basis) hEq
  rw [map_sub, torusRectifiableToMetricAction_of_presentation, ← hQEq,
    torusRectifiableToMetricAction_of_presentation, torusRectifiableToMetricAction_of_presentation,
    ← hArc] at hAction
  refine ⟨P, E, ?_, hAction.symm⟩
  rw [hEV, show V.val - R.toVectorMeasure = -(R.toVectorMeasure - U) by simp [V],
    VectorMeasure.variation_neg]
  exact hNear

namespace AffineTorusAction

variable {G : Type*} [Group G] [Finite G] (A : AffineTorusAction G basis)

/-- Every Borel piece of a projected rectifiable current can be approximated
by projected integer combinations of embedded arcs, with a rectifiable error
of arbitrarily small control. -/
theorem exists_arcSpan_approximation_of_projected_restrictBorel
    (R : TorusIntegerRectifiableOne basis) {ε : ℝ} (hε : 0 < ε) :
    letI := A.torusMulAction
    letI := A.orbitMetric
    ∀ (D : Set (TorusOrbit G basis)) (hD : MeasurableSet D),
    ∃ (P : torusEmbeddedArcMeasures basis) (E : TorusIntegerRectifiableOne basis),
      ((A.quotientRectifiableMetricOneCurrent E).control : Measure (TorusOrbit G basis)).real univ < ε ∧
      ((arcSpanMetricOneCurrent P).pushforward
        (torusOrbitProjection G basis) A.lipschitzWith_orbitProjection).action -
        ((A.quotientRectifiableMetricOneCurrent R).restrictBorel D hD).action =
          (A.quotientRectifiableMetricOneCurrent E).action := by
  let _ := A.torusMulAction
  let _ := A.orbitMetric
  intro D hD
  let q := torusOrbitProjection G basis
  let hq := A.lipschitzWith_orbitProjection
  let T := R.restrict (q ⁻¹' D) (hD.preimage hq.continuous.measurable)
  obtain ⟨P, E, hMass, hAct⟩ := T.exists_arcSpan_approximation_with_action_error hε
  refine ⟨P, E, ?_, ?_⟩
  · have hqM : Measurable q := hq.continuous.measurable
    rw [A.quotientRectifiableMetricOneCurrent_control, measureReal_def]
    change ((Measure.map q E.toVectorMeasure.variation) univ).toReal < ε
    rw [Measure.map_apply hqM MeasurableSet.univ, preimage_univ]
    exact hMass
  · rw [A.quotientRectifiableMetricOneCurrent_restrictBorel_action_eq R D hD]
    funext f π
    exact congrFun (congrFun hAct (f.comp q hq)) (π.comp q hq)

end AffineTorusAction

end MinMax.FlatTorus
