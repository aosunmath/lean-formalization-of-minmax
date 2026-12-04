import MinMax.FlatTorus.TorusRectifiableMetricCurrentRestriction

/-! # Additivity and partitions of rectifiable metric actions -/

namespace MinMax.FlatTorus

open Function MeasureTheory Set
open MinMax.MetricCurrent

variable {basis : LatticeBasis}

private noncomputable def torusRectifiableMetricRepresentative
    (U : torusIntegerRectifiableOneMeasures basis) : MetricOneCurrent (Torus basis) :=
  U.property.choose.metricOneCurrent

private theorem torusRectifiableMetricRepresentative_represents
    (U : torusIntegerRectifiableOneMeasures basis) :
    RepresentsTorusVectorMeasure (torusRectifiableMetricRepresentative U) U.val :=
  U.property.choose_spec ▸ U.property.choose.metricOneCurrent_represents

/-- Assignment of metric-current actions to rectifiable torus vector measures
is additive, independently of the choice of oriented representative. -/
noncomputable def torusRectifiableToMetricAction (basis : LatticeBasis) :
    torusIntegerRectifiableOneMeasures basis →+
      (LipschitzTest (Torus basis) → LipschitzTest (Torus basis) → ℝ) where
  toFun U := (torusRectifiableMetricRepresentative U).action
  map_zero' := by
    have hZero : RepresentsTorusVectorMeasure (MetricOneCurrent.zero : MetricOneCurrent (Torus basis)) 0 :=
      fun _ _ _ => (vectorMeasureOneFormEval_zero _).symm
    exact (torusRectifiableMetricRepresentative_represents 0).action_eq hZero
  map_add' U V := by
    let T := torusRectifiableMetricRepresentative U
    let S := torusRectifiableMetricRepresentative V
    have hSum : RepresentsTorusVectorMeasure (T.add S) (U.val + V.val) := by
      intro f π hπ
      let η := smoothBoundaryOneForm ⟨f, f.lipschitzWith.continuous⟩ ⟨π, π.lipschitzWith.continuous⟩ hπ
      change T.action f π + S.action f π = vectorMeasureOneFormEval (U.val + V.val) η
      rw [torusRectifiableMetricRepresentative_represents U f π hπ,
        torusRectifiableMetricRepresentative_represents V f π hπ]
      exact (vectorMeasureOneFormEval_add _ _ η.continuous.measurable η.norm_coe_le_norm).symm
    exact (torusRectifiableMetricRepresentative_represents (U + V)).action_eq hSum

@[simp] theorem torusRectifiableToMetricAction_of_presentation (R : TorusIntegerRectifiableOne basis) :
    torusRectifiableToMetricAction basis R.toRectifiableMeasure = R.metricOneCurrent.action :=
  (torusRectifiableMetricRepresentative_represents R.toRectifiableMeasure).action_eq R.metricOneCurrent_represents

/-- On a smooth coordinate test, the metric action is evaluation of the
associated classical torus one-form. -/
theorem torusRectifiableToMetricAction_eq_of_smooth (U : torusIntegerRectifiableOneMeasures basis)
    (f π : LipschitzTest (Torus basis))
    (hπ : ContDiff ℝ 2 (fun p : Plane => π (p : Torus basis))) :
    torusRectifiableToMetricAction basis U f π = vectorMeasureOneFormEval U.val
      (smoothBoundaryOneForm ⟨f, f.lipschitzWith.continuous⟩ ⟨π, π.lipschitzWith.continuous⟩ hπ) :=
  torusRectifiableMetricRepresentative_represents U f π hπ

/-- Restriction of an intrinsic metric action to a finite disjoint union is
the sum of the corresponding restriction actions. -/
theorem TorusIntegerRectifiableOne.metricOneCurrent_restrict_iUnion_action_eq_sum
    (R : TorusIntegerRectifiableOne basis) {J : Type*} [Fintype J]
    (D : J → Set (Torus basis)) (hD : ∀ j, MeasurableSet (D j)) (hDis : Pairwise (Disjoint on D)) :
    (R.restrict (⋃ j, D j) (MeasurableSet.iUnion hD)).metricOneCurrent.action =
      ∑ j, (R.restrict (D j) (hD j)).metricOneCurrent.action := by
  classical
  have hUnion (s : Finset J) : R.toVectorMeasure.restrict (⋃ j ∈ s, D j) =
      ∑ j ∈ s, R.toVectorMeasure.restrict (D j) := by
    induction s using Finset.induction_on with
    | empty => simp
    | insert j s hj ih =>
      rw [Finset.set_biUnion_insert, Finset.sum_insert hj, ← ih]
      apply R.toVectorMeasure.restrict_union _ (hD j) (MeasurableSet.biUnion s.countable_toSet fun i _ => hD i)
      rw [Set.disjoint_iUnion_right]
      intro k
      rw [Set.disjoint_iUnion_right]
      exact fun hk => hDis (fun h => hj (h.symm ▸ hk))
  let V := (R.restrict (⋃ j, D j) (MeasurableSet.iUnion hD)).toRectifiableMeasure
  let W (j : J) := (R.restrict (D j) (hD j)).toRectifiableMeasure
  have h : V = ∑ j, W j := by
    apply Subtype.ext
    change (torusIntegerRectifiableOneMeasures basis).subtype V =
      (torusIntegerRectifiableOneMeasures basis).subtype (∑ j, W j)
    rw [map_sum]
    change (R.restrict (⋃ j, D j) (MeasurableSet.iUnion hD)).toVectorMeasure =
      ∑ j, (R.restrict (D j) (hD j)).toVectorMeasure
    simpa only [TorusIntegerRectifiableOne.toVectorMeasure_restrict, Finset.mem_univ, iUnion_true]
      using hUnion Finset.univ
  simpa only [V, W, map_sum, torusRectifiableToMetricAction_of_presentation] using
    congrArg (torusRectifiableToMetricAction basis) h

end MinMax.FlatTorus
