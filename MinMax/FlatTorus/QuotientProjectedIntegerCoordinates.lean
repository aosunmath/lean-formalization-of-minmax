import MinMax.FlatTorus.QuotientBorelArcSpanApproximation
import MinMax.FlatTorus.QuotientRectifiableControl
import MinMax.FlatTorus.RealIntervalCurrentEndpoints

/-! # Extending integer coordinate weights from arcs to rectifiable currents -/

namespace MinMax.FlatTorus

open Filter Function MeasureTheory Set Topology
open MinMax.MetricCurrent
open scoped NNReal

variable {basis : LatticeBasis}

/-- The real-coordinate image of a full embedded torus arc is the signed
interval between its image endpoints. -/
theorem EmbeddedTorusArc.hasIntegerIntervalWeight_pushforward
    (P : EmbeddedTorusArc basis) (β : LipschitzTest (Torus basis))
    (hβ : ∀ x, β x ∈ Icc (0 : ℝ) 1) :
    HasIntegerIntervalWeight (P.metricOneCurrent.pushforward β β.lipschitzWith).action := by
  let hPath := lipschitzWith_extendUnitIntervalCurve P.path P.lipschitz
  let g : ℝ → ℝ := β ∘ extendUnitIntervalCurve P.path
  let hg := β.lipschitzWith.comp hPath
  have hAction : (P.metricOneCurrent.pushforward β β.lipschitzWith).action =
      intervalCurrentAction (g 0) (g 1) := by
    funext f π
    have hS : MeasurableSet (P.path.extend ⁻¹' (univ : Set (Torus basis))) :=
      P.path.extend.continuous.measurable MeasurableSet.univ
    change (restrictedArcMetricOneCurrent P.path P.lipschitz (P.path.extend ⁻¹' univ) hS).action
      (f.comp β β.lipschitzWith) (π.comp β β.lipschitzWith) = _
    rw [restrictedArcMetricOneCurrent_action, preimage_univ, inter_univ]
    rw [← intervalCurrentAction_comp_real g hg (fun t => hβ (extendUnitIntervalCurve P.path t)) f π,
      intervalCurrentAction, intervalIntegral.integral_of_le zero_le_one]
    rfl
  rw [hAction]
  exact hasIntegerIntervalWeight_intervalCurrentAction (hβ _) (hβ _)

private theorem arcSpanMetricOneCurrent_hasIntegerIntervalWeight_of_arcs
    (β : LipschitzTest (Torus basis))
    (hArc : ∀ P : EmbeddedTorusArc basis,
      HasIntegerIntervalWeight (P.metricOneCurrent.pushforward β β.lipschitzWith).action)
    (P : torusEmbeddedArcMeasures basis) :
    HasIntegerIntervalWeight ((arcSpanMetricOneCurrent P).pushforward β β.lipschitzWith).action := by
  have hExists : ∃ T : MetricOneCurrent (Torus basis), RepresentsTorusVectorMeasure T P.val ∧
      HasIntegerIntervalWeight (T.pushforward β β.lipschitzWith).action := by
    apply AddSubgroup.closure_induction (p := fun V _ => ∃ T : MetricOneCurrent (Torus basis),
      RepresentsTorusVectorMeasure T V ∧ HasIntegerIntervalWeight (T.pushforward β β.lipschitzWith).action)
      ?_ ?_ ?_ ?_ P.property
    · rintro _ ⟨E, rfl⟩
      exact ⟨E.metricOneCurrent, E.metricOneCurrent_represents, hArc E⟩
    · exact ⟨MetricOneCurrent.zero, fun _ _ _ => (vectorMeasureOneFormEval_zero _).symm,
        hasIntegerIntervalWeight_zero⟩
    · rintro V W hV hW ⟨T, hT, ht⟩ ⟨U, hU, hu⟩
      obtain ⟨R, hR⟩ := torusEmbeddedArcMeasures_le_integerRectifiable hV
      obtain ⟨S, hS⟩ := torusEmbeddedArcMeasures_le_integerRectifiable hW
      let _ : IsFiniteMeasure V.variation := hR ▸ inferInstanceAs (IsFiniteMeasure R.toVectorMeasure.variation)
      let _ : IsFiniteMeasure W.variation := hS ▸ inferInstanceAs (IsFiniteMeasure S.toVectorMeasure.variation)
      refine ⟨T.add U, ?_, ht.add hu⟩
      intro f π hπ
      let η := smoothBoundaryOneForm ⟨f, f.lipschitzWith.continuous⟩ ⟨π, π.lipschitzWith.continuous⟩ hπ
      change T.action f π + U.action f π = vectorMeasureOneFormEval (V + W) η
      rw [hT f π hπ, hU f π hπ]
      exact (vectorMeasureOneFormEval_add V W η.continuous.measurable η.norm_coe_le_norm).symm
    · rintro V _ ⟨T, hT, ht⟩
      refine ⟨T.negate, ?_, ht.neg⟩
      intro f π hπ
      change -T.action f π = _
      rw [hT f π hπ, vectorMeasureOneFormEval_neg]
  obtain ⟨T, hT, hWeight⟩ := hExists
  have hSame := (arcSpanMetricOneCurrent_represents P).action_eq hT
  have hPush : ((arcSpanMetricOneCurrent P).pushforward β β.lipschitzWith).action =
      (T.pushforward β β.lipschitzWith).action := by
    funext f π
    exact congrFun (congrFun hSame (f.comp β β.lipschitzWith)) (π.comp β β.lipschitzWith)
  exact hPush.symm ▸ hWeight

/-- Integer coordinate weights of individual torus arcs extend to all
oriented rectifiable torus currents by variation approximation. -/
theorem TorusIntegerRectifiableOne.hasIntegerIntervalWeight_of_arcs
    (R : TorusIntegerRectifiableOne basis) (β : LipschitzTest (Torus basis))
    (hβ : ∀ x, β x ∈ Icc (0 : ℝ) 1)
    (hArc : ∀ P : EmbeddedTorusArc basis,
      HasIntegerIntervalWeight (P.metricOneCurrent.pushforward β β.lipschitzWith).action) :
    HasIntegerIntervalWeight (R.metricOneCurrent.pushforward β β.lipschitzWith).action := by
  let ε (n : ℕ) : ℝ := 1 / ((n : ℝ) + 1)
  have hε (n : ℕ) : 0 < ε n := by dsimp [ε]; positivity
  choose P E hMass hDiff using fun n => R.exists_arcSpan_approximation_with_action_error (hε n)
  let V n := (E n).metricOneCurrent
  have hSmall : Tendsto (fun n => ((V n).control : Measure (Torus basis)).real univ) atTop (𝓝 0) := by
    refine squeeze_zero (fun _ => measureReal_nonneg) (fun n => ?_) tendsto_one_div_add_atTop_nhds_zero_nat
    change ((E n).metricOneCurrent.control : Measure (Torus basis)).real univ ≤ ε n
    rw [(E n).metricOneCurrent_control]
    exact (hMass n).le
  exact R.metricOneCurrent.exists_integer_weight_of_action_approximation β hβ
    (fun n => arcSpanMetricOneCurrent (P n)) V (fun n f π => congrFun (congrFun (hDiff n) f) π)
    hSmall (fun n => arcSpanMetricOneCurrent_hasIntegerIntervalWeight_of_arcs β hArc (P n))

namespace AffineTorusAction

variable {G : Type*} [Group G] [Fintype G] (A : AffineTorusAction G basis)

/-- On the orbit quotient, real-coordinate integrality of projected arcs
implies integrality of open restrictions of every projected rectifiable current. -/
theorem quotientRectifiableMetricOneCurrent_hasIntegerIntervalCoordinates_of_arcs
    (R : TorusIntegerRectifiableOne basis) :
    letI := A.torusMulAction
    letI := A.orbitMetric
    (∀ (β : LipschitzTest (TorusOrbit G basis)), (∀ x, β x ∈ Icc (0 : ℝ) 1) →
      ∀ E : EmbeddedTorusArc basis,
        HasIntegerIntervalWeight ((E.metricOneCurrent.pushforward (torusOrbitProjection G basis)
          A.lipschitzWith_orbitProjection).pushforward β β.lipschitzWith).action) →
    (A.quotientRectifiableMetricOneCurrent R).HasIntegerIntervalCoordinates := by
  let _ := A.torusMulAction
  let _ := A.orbitMetric
  intro hArc β hβ D hD
  let q := torusOrbitProjection G basis
  let hq := A.lipschitzWith_orbitProjection
  let hM : Measurable q := hq.continuous.measurable
  let γ := β.comp q hq
  let S := R.restrict (q ⁻¹' D) (hD.measurableSet.preimage hM)
  have hSame (W : MetricOneCurrent (Torus basis)) :
      ((W.pushforward q hq).pushforward β β.lipschitzWith).action =
        (W.pushforward γ γ.lipschitzWith).action := by
    funext f π
    exact W.pushforward_pushforward_action q hq β β.lipschitzWith f π
  have hInt : HasIntegerIntervalWeight (S.metricOneCurrent.pushforward γ γ.lipschitzWith).action :=
    S.hasIntegerIntervalWeight_of_arcs γ (fun x => hβ (q x))
      (fun E => hSame E.metricOneCurrent ▸ hArc β hβ E)
  have hRestricted := A.quotientRectifiableMetricOneCurrent_restrictBorel_action_eq R D hD.measurableSet
  have hTarget : (((A.quotientRectifiableMetricOneCurrent R).restrictBorel D hD.measurableSet).pushforward
      β β.lipschitzWith).action = ((S.metricOneCurrent.pushforward q hq).pushforward β β.lipschitzWith).action := by
    funext f π
    exact congrFun (congrFun hRestricted (f.comp β β.lipschitzWith)) (π.comp β β.lipschitzWith)
  exact (hTarget.trans (hSame S.metricOneCurrent)).symm ▸ hInt

/-- Every projected torus rectifiable current satisfies the intrinsic
integer real-coordinate test on every open restriction. -/
theorem quotientRectifiableMetricOneCurrent_hasIntegerIntervalCoordinates
    (R : TorusIntegerRectifiableOne basis) :
    letI := A.torusMulAction
    letI := A.orbitMetric
    (A.quotientRectifiableMetricOneCurrent R).HasIntegerIntervalCoordinates := by
  let _ := A.torusMulAction
  let _ := A.orbitMetric
  apply A.quotientRectifiableMetricOneCurrent_hasIntegerIntervalCoordinates_of_arcs R
  intro β hβ E
  let q := torusOrbitProjection G basis
  let hq := A.lipschitzWith_orbitProjection
  let γ := β.comp q hq
  have hSame : ((E.metricOneCurrent.pushforward q hq).pushforward β β.lipschitzWith).action =
      (E.metricOneCurrent.pushforward γ γ.lipschitzWith).action := by
    funext f π
    exact E.metricOneCurrent.pushforward_pushforward_action q hq β β.lipschitzWith f π
  exact hSame.symm ▸ E.hasIntegerIntervalWeight_pushforward γ (fun x => hβ (q x))

/-- Every projected rectifiable remainder has an independently integer-
rectifiable intrinsic representative of no greater control mass. -/
theorem exists_relative_intrinsic_integerRectifiable_of_projected
    (hEffective : ∀ g : G, A.linear g = 1 → A.translation g = 0 → g = 1)
    (R : TorusIntegerRectifiableOne basis) :
    letI := A.torusMulAction
    letI := A.orbitMetric
    ∃ T : MetricOneCurrent (TorusOrbit G basis), T.IsIntegerRectifiable ∧
      (T.control : Measure (TorusOrbit G basis)).real univ ≤ R.toVectorMeasure.variation.real univ ∧
      ∀ f π, A.IsRelativeCoefficientTest f → T.action f π = (A.quotientRectifiableMetricOneCurrent R).action f π := by
  let _ := A.torusMulAction
  let _ := A.orbitMetric
  obtain ⟨W, hControl, hMass, hAction⟩ := A.exists_relative_projected_current_hasRectifiableControl hEffective R
  exact ⟨A.quotientRectifiableMetricOneCurrent W,
    ⟨hControl, A.quotientRectifiableMetricOneCurrent_hasIntegerIntervalCoordinates W⟩, hMass, hAction⟩

end AffineTorusAction

end MinMax.FlatTorus
