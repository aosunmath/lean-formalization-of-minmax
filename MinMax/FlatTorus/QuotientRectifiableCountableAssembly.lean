import MinMax.FlatTorus.TorusRectifiableMetricCountableAction
import MinMax.FlatTorus.TorusRectifiableDisjointAssembly
import MinMax.FlatTorus.QuotientRectifiableMetricSingleSheet

/-!
# Countable assembly of projected rectifiable currents

Disjoint rectifiable torus pieces with summable variation assemble to one
rectifiable current.  Its pushforward along any Lipschitz map has, on every
test pair, the sum of the pushed piece actions.  The affine-orbit projection
is the principal specialization.
-/

namespace MinMax.FlatTorus

open Function MeasureTheory Set
open MinMax.MetricCurrent
open scoped ENNReal NNReal

variable {basis : LatticeBasis}

theorem TorusIntegerRectifiableOne.toVectorMeasure_restrict_carrier
    (R : TorusIntegerRectifiableOne basis) :
    R.toVectorMeasure.restrict R.carrier = R.toVectorMeasure := by
  rw [TorusIntegerRectifiableOne.toVectorMeasure,
    restrict_withDensityVector R.integrable R.measurableSet_carrier,
    Measure.restrict_restrict R.measurableSet_carrier, inter_self]

/-- Countably many disjoint rectifiable torus currents assemble with exact
summed variation, and this assembly commutes with every Lipschitz pushforward
on every Lipschitz test pair. -/
theorem exists_projected_rectifiable_disjoint_assembly
    {Y : Type*} [PseudoMetricSpace Y] [MeasurableSpace Y] [BorelSpace Y]
    (φ : Torus basis → Y) {K : ℝ≥0} (hφ : LipschitzWith K φ)
    (R : ℕ → TorusIntegerRectifiableOne basis)
    (hDis : Pairwise (Disjoint on fun n => (R n).carrier))
    (hNonzero : ∀ n q, q ∈ (R n).carrier → (R n).multiplicity q ≠ 0)
    (hMass : (∑' n, (R n).toVectorMeasure.variation univ) < ∞) :
    ∃ S : TorusIntegerRectifiableOne basis,
      S.carrier = ⋃ n, (R n).carrier ∧
      S.toVectorMeasure.variation univ =
        ∑' n, (R n).toVectorMeasure.variation univ ∧
      ∀ f π : LipschitzTest Y,
        HasSum
          (fun n => ((R n).metricOneCurrent.pushforward φ hφ).action f π)
          ((S.metricOneCurrent.pushforward φ hφ).action f π) := by
  classical
  obtain ⟨S, hCarrier, hPiece, hVariation⟩ :=
    exists_rectifiable_disjoint_assembly R hDis hNonzero hMass
  refine ⟨S, hCarrier, hVariation, ?_⟩
  intro f π
  let f' := f.comp φ hφ
  let π' := π.comp φ hφ
  have hSum := S.hasSum_metricOneCurrent_restrict_action
    (fun n => (R n).carrier) (fun n => (R n).measurableSet_carrier)
    hDis f' π'
  have hPieceAction (n : ℕ) :
      ((S.restrict (R n).carrier (R n).measurableSet_carrier).metricOneCurrent).action =
        (R n).metricOneCurrent.action := by
    apply (R n).metricOneCurrent_action_unique
    rw [← hPiece n]
    simpa only [TorusIntegerRectifiableOne.toVectorMeasure_restrict] using
      (S.restrict (R n).carrier
        (R n).measurableSet_carrier).metricOneCurrent_represents
  have hWholeAction :
      ((S.restrict (⋃ n, (R n).carrier)
        (MeasurableSet.iUnion fun n => (R n).measurableSet_carrier)).metricOneCurrent).action =
        S.metricOneCurrent.action := by
    apply S.metricOneCurrent_action_unique
    have hVector :
        (S.restrict (⋃ n, (R n).carrier)
          (MeasurableSet.iUnion fun n => (R n).measurableSet_carrier)).toVectorMeasure =
            S.toVectorMeasure := by
      rw [TorusIntegerRectifiableOne.toVectorMeasure_restrict, ← hCarrier,
        S.toVectorMeasure_restrict_carrier]
    rw [← hVector]
    exact (S.restrict (⋃ n, (R n).carrier)
      (MeasurableSet.iUnion fun n => (R n).measurableSet_carrier)).metricOneCurrent_represents
  have hSum' :
      HasSum (fun n => (R n).metricOneCurrent.action f' π')
        (S.metricOneCurrent.action f' π') := by
    have h := hSum.congr_fun fun n =>
      (congrFun (congrFun (hPieceAction n) f') π').symm
    rw [congrFun (congrFun hWholeAction f') π'] at h
    exact h
  change HasSum (fun n => (R n).metricOneCurrent.action f' π')
    (S.metricOneCurrent.action f' π')
  exact hSum'

/-- If an independently defined metric current has the same countable chart
piece actions, the assembled rectifiable pushforward has exactly its action. -/
theorem exists_projected_rectifiable_disjoint_assembly_action_eq
    {Y : Type*} [PseudoMetricSpace Y] [MeasurableSpace Y] [BorelSpace Y]
    (φ : Torus basis → Y) {K : ℝ≥0} (hφ : LipschitzWith K φ)
    (R : ℕ → TorusIntegerRectifiableOne basis)
    (hDis : Pairwise (Disjoint on fun n => (R n).carrier))
    (hNonzero : ∀ n q, q ∈ (R n).carrier → (R n).multiplicity q ≠ 0)
    (hMass : (∑' n, (R n).toVectorMeasure.variation univ) < ∞)
    (T : MetricOneCurrent Y)
    (hT : ∀ f π : LipschitzTest Y,
      HasSum
        (fun n => ((R n).metricOneCurrent.pushforward φ hφ).action f π)
        (T.action f π)) :
    ∃ S : TorusIntegerRectifiableOne basis,
      S.carrier = ⋃ n, (R n).carrier ∧
      S.toVectorMeasure.variation univ =
        ∑' n, (R n).toVectorMeasure.variation univ ∧
      (S.metricOneCurrent.pushforward φ hφ).action = T.action := by
  obtain ⟨S, hCarrier, hVariation, hSum⟩ :=
    exists_projected_rectifiable_disjoint_assembly φ hφ R hDis hNonzero hMass
  refine ⟨S, hCarrier, hVariation, ?_⟩
  funext f π
  exact (hSum f π).unique (hT f π)

namespace AffineTorusAction

variable {G : Type*} [Group G] [Finite G]

/-- For a finite affine torus quotient, a summable disjoint family of
rectifiable lifts has one rectifiable lift whose projected action is the
series of all projected piece actions.  No boundary or finite-endpoint
hypothesis is used. -/
theorem exists_quotient_rectifiable_disjoint_assembly
    (A : AffineTorusAction G basis)
    (R : ℕ → TorusIntegerRectifiableOne basis)
    (hDis : Pairwise (Disjoint on fun n => (R n).carrier))
    (hNonzero : ∀ n q, q ∈ (R n).carrier → (R n).multiplicity q ≠ 0)
    (hMass : (∑' n, (R n).toVectorMeasure.variation univ) < ∞) :
    letI := A.torusMulAction
    letI := A.orbitMetric
    ∃ S : TorusIntegerRectifiableOne basis,
      S.carrier = ⋃ n, (R n).carrier ∧
      S.toVectorMeasure.variation univ =
        ∑' n, (R n).toVectorMeasure.variation univ ∧
      ∀ f π : LipschitzTest (TorusOrbit G basis),
        HasSum
          (fun n => ((R n).metricOneCurrent.pushforward
            (torusOrbitProjection G basis)
            A.lipschitzWith_orbitProjection).action f π)
          ((S.metricOneCurrent.pushforward
            (torusOrbitProjection G basis)
            A.lipschitzWith_orbitProjection).action f π) := by
  let _ := A.torusMulAction
  let _ := A.orbitMetric
  exact exists_projected_rectifiable_disjoint_assembly
    (torusOrbitProjection G basis) A.lipschitzWith_orbitProjection
    R hDis hNonzero hMass

end AffineTorusAction

end MinMax.FlatTorus
