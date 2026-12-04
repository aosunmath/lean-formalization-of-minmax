import MinMax.FlatTorus.TorusRectifiableMetricCurrent
import MinMax.FlatTorus.TorusRectifiableMetricCurrentRestriction

/-!
# Intrinsic metric currents of measurable torus subarcs

This module identifies the intrinsic current of an arbitrary measurable
portion of an embedded torus arc with the restriction of its oriented vector
measure.  Equality is first proved on smooth coordinate tests by pulling the
restricted path measure back to the parameter interval, and then upgraded to
all Lipschitz test pairs by uniqueness of represented metric currents.
-/

namespace MinMax.FlatTorus

open MeasureTheory Set
open MinMax.MetricCurrent
open scoped ContDiff NNReal

variable {basis : LatticeBasis}

/-- The metric current obtained by selecting the parameters whose image lies
in a measurable set represents the corresponding restriction of the oriented
arc vector measure. -/
theorem restrictedTorusArcMetricOneCurrent_represents_restrict
    (P : EmbeddedTorusArc basis) (B : Set (Torus basis)) (hB : MeasurableSet B) :
    RepresentsTorusVectorMeasure
      (restrictedTorusArcMetricOneCurrent P.initialLift P.path P.projects
        P.lipschitz P.injective.injOn B hB)
      ((torusPathVectorMeasure P.initialLift P.path P.projects).restrict B) := by
  let V := torusPathVectorMeasure P.initialLift P.path P.projects
  let F := liftTorusPath basis P.initialLift P.path P.projects
  let v := planePathVelocity F
  let E := P.path.extend ⁻¹' B
  let μ := (volume : Measure ℝ).restrict (Ioc (0 : ℝ) 1)
  let ν := μ.restrict E
  have hE : MeasurableSet E := P.path.extend.continuous.measurable hB
  have hvI : Integrable v μ := by
    exact integrable_planePathVelocity
      (lipschitzWith_liftTorusPath basis P.initialLift P.path P.projects P.lipschitz)
  have hvIν : Integrable v ν := hvI.restrict
  have hvM : Measurable v := by
    dsimp only [v, planePathVelocity]
    exact (PiLp.continuous_toLp 2 (fun _ : Fin 2 => ℝ)).measurable.comp
      (Measurable.of_eval fun _ => measurable_deriv _)
  let _ : IsFiniteMeasure (ν.withDensityᵥ v).variation := by
    rw [Measure.variation_withDensityᵥ hvIν]
    exact isFiniteMeasure_withDensity hvIν.2.ne
  have hVector : (ν.withDensityᵥ v).map P.path.extend = V.restrict B := by
    rw [show V = (μ.withDensityᵥ v).map P.path.extend from rfl,
      VectorMeasure.restrict_map _ P.path.extend.continuous.measurable hB,
      ← restrict_withDensityVector hvI hE]
  intro f π hπ
  have hπ₁ : ContDiff ℝ 1 (fun p : Plane => π (p : Torus basis)) :=
    hπ.of_le (by norm_num)
  change (restrictedArcMetricOneCurrent P.path P.lipschitz E hE).action f π = _
  rw [restrictedArcMetricOneCurrent_torus_action_eq_velocity P.initialLift P.path
    P.projects P.lipschitz (P.path.extend ⁻¹' B) hE f π hπ₁]
  let form : ContinuousOneForm basis :=
    smoothBoundaryOneForm ⟨f, f.lipschitzWith.continuous⟩
      ⟨π, π.lipschitzWith.continuous⟩ hπ
  rw [← hVector, vectorMeasureOneFormEval_map (ν.withDensityᵥ v)
    P.path.extend.continuous.measurable form.continuous.measurable
    form.norm_coe_le_norm]
  rw [vectorMeasureOneFormEval_eq_integral_of_density
    hvM hvIν rfl
    (form.continuous.measurable.comp P.path.extend.continuous.measurable)
    (fun t => form.norm_coe_le_norm (P.path.extend t))]
  have hν : ν = (volume : Measure ℝ).restrict (Ioc (0 : ℝ) 1 ∩ E) := by
    rw [show ν = μ.restrict E from rfl, show μ = (volume : Measure ℝ).restrict (Ioc 0 1) from rfl,
      Measure.restrict_restrict hE, inter_comm]
  rw [hν]
  apply integral_congr_ae
  filter_upwards [] with t
  change f (P.path.extend t) *
      testDerivative π (P.path.extend t)
        (planePathVelocity (liftTorusPath basis P.initialLift P.path P.projects) t) =
    f (P.path.extend t) *
      testDerivative π (P.path.extend t)
        (planePathVelocity (liftTorusPath basis P.initialLift P.path P.projects) t)
  rfl

/-- The intrinsic metric action of a measurable part of an embedded arc is
the action of any rectifiable presentation of its restricted vector measure,
on every Lipschitz coefficient-coordinate pair. -/
theorem restrictedTorusArcMetricOneCurrent_action_eq_rectifiable
    (P : EmbeddedTorusArc basis) (B : Set (Torus basis)) (hB : MeasurableSet B)
    (R : TorusIntegerRectifiableOne basis)
    (hR : R.toVectorMeasure =
      (torusPathVectorMeasure P.initialLift P.path P.projects).restrict B) :
    (restrictedTorusArcMetricOneCurrent P.initialLift P.path P.projects
      P.lipschitz P.injective.injOn B hB).action = R.metricOneCurrent.action := by
  apply RepresentsTorusVectorMeasure.action_eq
    (restrictedTorusArcMetricOneCurrent_represents_restrict P B hB)
  simpa only [hR] using R.metricOneCurrent_represents

end MinMax.FlatTorus
