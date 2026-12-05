import MinMax.FlatTorus.MetricCurrentBorelActionCoherence
import MinMax.FlatTorus.MetricCurrentBorelPushforward
import MinMax.FlatTorus.QuotientRectifiableMetricCurrent
import MinMax.FlatTorus.TorusRectifiableMetricAction

/-! # Borel restriction of torus and projected rectifiable currents -/

namespace MinMax.MetricCurrent.MetricOneCurrent

open Filter MeasureTheory Set

variable {X : Type*} [MetricSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]

/-- Restricting to a Borel set containing the control almost everywhere
preserves the action. -/
theorem restrictBorel_action_eq_of_ae_mem (T : MetricOneCurrent X)
    [(T.control : Measure X).WeaklyRegular] {D : Set X} (hD : MeasurableSet D)
    (h : ∀ᵐ x ∂(T.control : Measure X), x ∈ D) : (T.restrictBorel D hD).action = T.action := by
  funext f π
  let u := lipschitzToL1 T.control f
  have hRestrict : l1Restriction (T.control : Measure X) D hD u = u := by
    apply Lp.ext
    filter_upwards [h, l1Restriction_coeFn (T.control : Measure X) D hD u] with x hx hr
    rw [hr, indicator_of_mem hx]
  change T.l1CoefficientAction π (l1Restriction (T.control : Measure X) D hD u) = _
  rw [hRestrict, T.l1CoefficientAction_lipschitz]

/-- Restricting to a set outside the control almost everywhere gives zero
action, independent of the test pair. -/
theorem restrictBorel_action_eq_zero_of_ae_notMem (T : MetricOneCurrent X)
    [(T.control : Measure X).WeaklyRegular] {D : Set X} (hD : MeasurableSet D)
    (h : ∀ᵐ x ∂(T.control : Measure X), x ∉ D) : (T.restrictBorel D hD).action = 0 := by
  funext f π
  let u := lipschitzToL1 T.control f
  have hRestrict : l1Restriction (T.control : Measure X) D hD u = 0 := by
    apply Lp.ext
    filter_upwards [h, l1Restriction_coeFn (T.control : Measure X) D hD u, Lp.coeFn_zero ℝ 1
      (T.control : Measure X)] with x hx hr hz
    rw [hr, indicator_of_notMem hx, hz]
    rfl
  change T.l1CoefficientAction π (l1Restriction (T.control : Measure X) D hD u) = 0
  rw [hRestrict, map_zero]

end MinMax.MetricCurrent.MetricOneCurrent

namespace MinMax.FlatTorus

open Filter MeasureTheory Set
open MinMax.MetricCurrent

variable {basis : LatticeBasis}

/-- The Borel restriction of a torus metric current is the current of the
restricted torus vector measure. -/
theorem TorusIntegerRectifiableOne.restrictBorel_metricOneCurrent_action_eq
    (R : TorusIntegerRectifiableOne basis) (D : Set (Torus basis)) (hD : MeasurableSet D) :
    (R.metricOneCurrent.restrictBorel D hD).action = (R.restrict D hD).metricOneCurrent.action := by
  let Q := R.restrict D hD
  let W := R.restrict Dᶜ hD.compl
  have hMeasure : R.toRectifiableMeasure = Q.toRectifiableMeasure + W.toRectifiableMeasure := by
    apply Subtype.ext
    change R.toVectorMeasure = Q.toVectorMeasure + W.toVectorMeasure
    rw [TorusIntegerRectifiableOne.toVectorMeasure_restrict, TorusIntegerRectifiableOne.toVectorMeasure_restrict,
      ← R.toVectorMeasure.restrict_union disjoint_compl_right hD hD.compl, union_compl_self,
      VectorMeasure.restrict_univ]
  have hAction := congrArg (torusRectifiableToMetricAction basis) hMeasure
  simp only [map_add, torusRectifiableToMetricAction_of_presentation] at hAction
  change R.metricOneCurrent.action = (Q.metricOneCurrent.add W.metricOneCurrent).action at hAction
  have hQ : ∀ᵐ x ∂(Q.metricOneCurrent.control : Measure (Torus basis)), x ∈ D := by
    rw [Q.metricOneCurrent_control, TorusIntegerRectifiableOne.toVectorMeasure_restrict,
      VectorMeasure.variation_restrict hD]
    exact ae_restrict_mem hD
  have hW : ∀ᵐ x ∂(W.metricOneCurrent.control : Measure (Torus basis)), x ∉ D := by
    rw [W.metricOneCurrent_control, TorusIntegerRectifiableOne.toVectorMeasure_restrict,
      VectorMeasure.variation_restrict hD.compl]
    exact ae_restrict_mem hD.compl
  rw [R.metricOneCurrent.restrictBorel_action_eq_of_action_eq _ hAction D hD,
    Q.metricOneCurrent.restrictBorel_add_action_eq W.metricOneCurrent D hD,
    Q.metricOneCurrent.restrictBorel_action_eq_of_ae_mem hD hQ,
    W.metricOneCurrent.restrictBorel_action_eq_zero_of_ae_notMem hD hW, add_zero]

namespace AffineTorusAction

variable {G : Type*} [Group G] [Finite G] (A : AffineTorusAction G basis)

/-- Restriction of a projected rectifiable current corresponds exactly to
the vector-measure restriction to the full preimage. -/
theorem quotientRectifiableMetricOneCurrent_restrictBorel_action_eq (R : TorusIntegerRectifiableOne basis) :
    letI := A.torusMulAction
    letI := A.orbitMetric
    ∀ (D : Set (TorusOrbit G basis)) (hD : MeasurableSet D),
      ((A.quotientRectifiableMetricOneCurrent R).restrictBorel D hD).action =
      (A.quotientRectifiableMetricOneCurrent (R.restrict (torusOrbitProjection G basis ⁻¹' D)
        (hD.preimage A.lipschitzWith_orbitProjection.continuous.measurable))).action := by
  let _ := A.torusMulAction
  let _ := A.orbitMetric
  intro D hD
  let q := torusOrbitProjection G basis
  let hq := A.lipschitzWith_orbitProjection
  have hPre := hD.preimage hq.continuous.measurable
  change ((R.metricOneCurrent.pushforward q hq).restrictBorel D hD).action = _
  rw [R.metricOneCurrent.restrictBorel_pushforward_action_eq q hq D hD]
  funext f π
  exact congrFun (congrFun (R.restrictBorel_metricOneCurrent_action_eq (q ⁻¹' D) hPre)
    (f.comp q hq)) (π.comp q hq)

end AffineTorusAction

end MinMax.FlatTorus
