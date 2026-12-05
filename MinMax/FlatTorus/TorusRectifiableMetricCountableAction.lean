import MinMax.FlatTorus.TorusRectifiableMetricAction

/-!
# Countable additivity of rectifiable torus metric actions

Finite additivity of restrictions extends to a countable disjoint family.
The error after the first `n` pieces is the action of the decreasing tail,
whose variation tends to zero by continuity from above.
-/

namespace MinMax.FlatTorus

open Filter Function MeasureTheory Set Topology
open MinMax.MetricCurrent
open scoped ENNReal NNReal

variable {basis : LatticeBasis}

/-- The union of the first `n` members of a countable family of sets. -/
def restrictionPrefix
    (D : ℕ → Set (Torus basis)) (n : ℕ) : Set (Torus basis) :=
  ⋃ i : Fin n, D i

/-- The union of the members from index `n` onward in a countable family. -/
def restrictionTail
    (D : ℕ → Set (Torus basis)) (n : ℕ) : Set (Torus basis) :=
  ⋃ k : ℕ, D (n + k)

private theorem measurableSet_restrictionPrefix
    (D : ℕ → Set (Torus basis)) (hD : ∀ i, MeasurableSet (D i)) (n : ℕ) :
    MeasurableSet (restrictionPrefix D n) :=
  MeasurableSet.iUnion fun i => hD i

private theorem measurableSet_restrictionTail
    (D : ℕ → Set (Torus basis)) (hD : ∀ i, MeasurableSet (D i)) (n : ℕ) :
    MeasurableSet (restrictionTail D n) :=
  MeasurableSet.iUnion fun k => hD (n + k)

private theorem iUnion_eq_restrictionPrefix_union_restrictionTail
    (D : ℕ → Set (Torus basis)) (n : ℕ) :
    (⋃ i, D i) = restrictionPrefix D n ∪ restrictionTail D n := by
  ext q
  constructor
  · intro hq
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hq
    by_cases hin : i < n
    · exact Or.inl (Set.mem_iUnion.mpr ⟨⟨i, hin⟩, hi⟩)
    · apply Or.inr
      refine Set.mem_iUnion.mpr ⟨i - n, ?_⟩
      simpa only [Nat.add_sub_of_le (Nat.le_of_not_gt hin)] using hi
  · rintro (hq | hq)
    · obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hq
      exact Set.mem_iUnion.mpr ⟨i, hi⟩
    · obtain ⟨k, hk⟩ := Set.mem_iUnion.mp hq
      exact Set.mem_iUnion.mpr ⟨n + k, hk⟩

private theorem disjoint_restrictionPrefix_restrictionTail
    (D : ℕ → Set (Torus basis)) (hDis : Pairwise (Disjoint on D)) (n : ℕ) :
    Disjoint (restrictionPrefix D n) (restrictionTail D n) := by
  refine Set.disjoint_left.mpr ?_
  intro q hqPrefix hqTail
  obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hqPrefix
  obtain ⟨k, hk⟩ := Set.mem_iUnion.mp hqTail
  exact Set.disjoint_left.mp (hDis (by omega)) hi hk

private theorem antitone_restrictionTail
    (D : ℕ → Set (Torus basis)) : Antitone (restrictionTail D) := by
  intro n m hnm q hq
  obtain ⟨k, hk⟩ := Set.mem_iUnion.mp hq
  refine Set.mem_iUnion.mpr ⟨m - n + k, ?_⟩
  have hIndex : n + (m - n + k) = m + k := by omega
  rwa [hIndex]

private theorem iInter_restrictionTail_eq_empty
    (D : ℕ → Set (Torus basis)) (hDis : Pairwise (Disjoint on D)) :
    ⋂ n, restrictionTail D n = ∅ := by
  ext q
  simp only [Set.mem_iInter, Set.mem_empty_iff_false, iff_false]
  intro hq
  obtain ⟨i, hi⟩ := Set.mem_iUnion.mp (hq 0)
  obtain ⟨k, hk⟩ := Set.mem_iUnion.mp (hq (i + 1))
  have hi' : q ∈ D i := by simpa using hi
  exact Set.disjoint_left.mp (hDis (by omega)) hi' hk

/-- The variation of the decreasing tails of a disjoint measurable family
tends to zero. -/
theorem TorusIntegerRectifiableOne.tendsto_restrictionTail_variationReal_zero
    (R : TorusIntegerRectifiableOne basis)
    (D : ℕ → Set (Torus basis)) (hD : ∀ i, MeasurableSet (D i))
    (hDis : Pairwise (Disjoint on D)) :
    Tendsto (fun n => R.toVectorMeasure.variation.real (restrictionTail D n))
      atTop (𝓝 0) := by
  have hENN := MeasureTheory.tendsto_measure_iInter_atTop
    (μ := R.toVectorMeasure.variation)
    (fun n => (measurableSet_restrictionTail D hD n).nullMeasurableSet)
    (antitone_restrictionTail D)
    ⟨0, measure_ne_top R.toVectorMeasure.variation (restrictionTail D 0)⟩
  rw [iInter_restrictionTail_eq_empty D hDis, measure_empty] at hENN
  simpa [Function.comp_apply, Function.comp_def, measureReal_def] using
    (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hENN

private theorem TorusIntegerRectifiableOne.metricOneCurrent_restrict_union_action_eq_add
    (R : TorusIntegerRectifiableOne basis)
    (S T : Set (Torus basis)) (hS : MeasurableSet S) (hT : MeasurableSet T)
    (hDis : Disjoint S T) :
    (R.restrict (S ∪ T) (hS.union hT)).metricOneCurrent.action =
      (R.restrict S hS).metricOneCurrent.action +
        (R.restrict T hT).metricOneCurrent.action := by
  let U := R.restrict (S ∪ T) (hS.union hT)
  let V := R.restrict S hS
  let W := R.restrict T hT
  have hUVW : U.toRectifiableMeasure = V.toRectifiableMeasure + W.toRectifiableMeasure := by
    apply Subtype.ext
    change U.toVectorMeasure = V.toVectorMeasure + W.toVectorMeasure
    simp only [U, V, W, TorusIntegerRectifiableOne.toVectorMeasure_restrict]
    exact R.toVectorMeasure.restrict_union hDis hS hT
  simpa only [map_add, torusRectifiableToMetricAction_of_presentation] using
    congrArg (torusRectifiableToMetricAction basis) hUVW

/-- The action of a measurable restriction is bounded by the coordinate
Lipschitz constant, a uniform coefficient bound, and the variation of the
restricting set. -/
private theorem TorusIntegerRectifiableOne.abs_metricOneCurrent_restrict_action_le
    (R : TorusIntegerRectifiableOne basis)
    (E : Set (Torus basis)) (hE : MeasurableSet E)
    (f π : LipschitzTest (Torus basis)) (C : ℝ)
    (hC : ∀ q, |f q| ≤ C) :
    |((R.restrict E hE).metricOneCurrent).action f π| ≤
      (π.lipschitzConstant : ℝ) * C *
        R.toVectorMeasure.variation.real E := by
  have hIntegral :
      (∫ q in E, |f q| ∂R.toVectorMeasure.variation) ≤
        C * R.toVectorMeasure.variation.real E := by
    calc
      (∫ q in E, |f q| ∂R.toVectorMeasure.variation) ≤
          ∫ _q in E, C ∂R.toVectorMeasure.variation := by
        apply integral_mono_of_nonneg
        · exact Eventually.of_forall fun _ => abs_nonneg _
        · exact integrableOn_const
        · filter_upwards [] with q
          exact hC q
      _ = C * R.toVectorMeasure.variation.real E := by
        rw [setIntegral_const]
        simp only [smul_eq_mul]
        ring
  have hMass := (R.restrict E hE).metricOneCurrent_represents.abs_action_le f π
  rw [TorusIntegerRectifiableOne.toVectorMeasure_restrict,
    VectorMeasure.variation_restrict hE] at hMass
  calc
    |((R.restrict E hE).metricOneCurrent).action f π| ≤
        (π.lipschitzConstant : ℝ) *
          ∫ q in E, |f q| ∂R.toVectorMeasure.variation := hMass
    _ ≤ (π.lipschitzConstant : ℝ) *
          (C * R.toVectorMeasure.variation.real E) :=
      mul_le_mul_of_nonneg_left hIntegral π.lipschitzConstant.coe_nonneg
    _ = (π.lipschitzConstant : ℝ) * C *
          R.toVectorMeasure.variation.real E := by ring

/-- The action of the restriction to a tail is bounded by the coordinate
Lipschitz constant, a uniform coefficient bound, and the variation of that
tail. -/
theorem TorusIntegerRectifiableOne.abs_metricOneCurrent_restrict_tail_action_le
    (R : TorusIntegerRectifiableOne basis)
    (D : ℕ → Set (Torus basis)) (hD : ∀ i, MeasurableSet (D i))
    (n : ℕ) (f π : LipschitzTest (Torus basis)) (C : ℝ)
    (hC : ∀ q, |f q| ≤ C) :
    |((R.restrict (restrictionTail D n)
        (measurableSet_restrictionTail D hD n)).metricOneCurrent).action f π| ≤
      (π.lipschitzConstant : ℝ) * C *
        R.toVectorMeasure.variation.real (restrictionTail D n) :=
  R.abs_metricOneCurrent_restrict_action_le _
    (measurableSet_restrictionTail D hD n) f π C hC

/-- Restriction to a countable disjoint measurable union is countably
additive on every intrinsic Lipschitz test pair. -/
theorem TorusIntegerRectifiableOne.hasSum_metricOneCurrent_restrict_action
    (R : TorusIntegerRectifiableOne basis)
    (D : ℕ → Set (Torus basis)) (hD : ∀ i, MeasurableSet (D i))
    (hDis : Pairwise (Disjoint on D)) (f π : LipschitzTest (Torus basis)) :
    HasSum (fun i => ((R.restrict (D i) (hD i)).metricOneCurrent).action f π)
      (((R.restrict (⋃ i, D i) (MeasurableSet.iUnion hD)).metricOneCurrent).action f π) := by
  obtain ⟨C, hC⟩ := (isCompact_univ : IsCompact (Set.univ : Set (Torus basis))).exists_bound_of_continuousOn
    f.lipschitzWith.continuous.continuousOn
  have hCabs (q : Torus basis) : |f q| ≤ C := by
    simpa only [Real.norm_eq_abs] using hC q (Set.mem_univ q)
  have hMeasure : HasSum
      (fun i => R.toVectorMeasure.variation.real (D i))
      (R.toVectorMeasure.variation.real (⋃ i, D i)) := by
    have hEq := measure_iUnion (μ := R.toVectorMeasure.variation) hDis hD
    change HasSum
      (fun i => (R.toVectorMeasure.variation (D i)).toReal)
      ((R.toVectorMeasure.variation (⋃ i, D i)).toReal)
    rw [hEq, ENNReal.tsum_toReal_eq (fun _ => measure_ne_top _ _)]
    exact ENNReal.hasSum_toReal (hEq ▸ measure_ne_top R.toVectorMeasure.variation (⋃ i, D i))
  have hActionNorm : Summable fun i =>
      ‖((R.restrict (D i) (hD i)).metricOneCurrent).action f π‖ := by
    apply Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun i => ?_)
      (hMeasure.summable.mul_left ((π.lipschitzConstant : ℝ) * C))
    rw [Real.norm_eq_abs]
    exact R.abs_metricOneCurrent_restrict_action_le (D i) (hD i) f π C hCabs
  rw [hasSum_iff_tendsto_nat_of_summable_norm hActionNorm]
  rw [tendsto_iff_dist_tendsto_zero]
  have hTail := R.tendsto_restrictionTail_variationReal_zero D hD hDis
  have hUpper : Tendsto
      (fun n => (π.lipschitzConstant : ℝ) * C *
        R.toVectorMeasure.variation.real (restrictionTail D n))
      atTop (𝓝 0) := by
    simpa only [mul_zero] using hTail.const_mul ((π.lipschitzConstant : ℝ) * C)
  refine squeeze_zero (fun _ => dist_nonneg) (fun n => ?_) hUpper
  have hFinite := R.metricOneCurrent_restrict_iUnion_action_eq_sum
    (J := Fin n) (fun i => D i) (fun i => hD i)
    (fun i j hij => hDis (fun h => hij (Fin.ext h)))
  have hFiniteAction := congrFun (congrFun hFinite f) π
  simp only [Finset.sum_apply] at hFiniteAction
  have hRange :
      (∑ i : Fin n, ((R.restrict (D i) (hD i)).metricOneCurrent).action f π) =
        ∑ i ∈ Finset.range n,
          ((R.restrict (D i) (hD i)).metricOneCurrent).action f π := by
    simpa using Fin.sum_univ_eq_sum_range
      (fun i => ((R.restrict (D i) (hD i)).metricOneCurrent).action f π) n
  rw [hRange] at hFiniteAction
  have hPrefix :
      ((R.restrict (restrictionPrefix D n)
        (measurableSet_restrictionPrefix D hD n)).metricOneCurrent).action f π =
        ∑ i ∈ Finset.range n,
          ((R.restrict (D i) (hD i)).metricOneCurrent).action f π := by
    simpa only [restrictionPrefix] using hFiniteAction
  have hSplit := R.metricOneCurrent_restrict_union_action_eq_add
    (restrictionPrefix D n) (restrictionTail D n)
    (measurableSet_restrictionPrefix D hD n)
    (measurableSet_restrictionTail D hD n)
    (disjoint_restrictionPrefix_restrictionTail D hDis n)
  have hSplitAction := congrFun (congrFun hSplit f) π
  simp only [Pi.add_apply] at hSplitAction
  have hPartition := iUnion_eq_restrictionPrefix_union_restrictionTail D n
  have hAllSplit :
      ((R.restrict (⋃ i, D i) (MeasurableSet.iUnion hD)).metricOneCurrent).action f π =
        ((R.restrict (restrictionPrefix D n)
          (measurableSet_restrictionPrefix D hD n)).metricOneCurrent).action f π +
        ((R.restrict (restrictionTail D n)
          (measurableSet_restrictionTail D hD n)).metricOneCurrent).action f π := by
    simpa only [hPartition] using hSplitAction
  calc
    dist (∑ i ∈ Finset.range n,
        ((R.restrict (D i) (hD i)).metricOneCurrent).action f π)
        (((R.restrict (⋃ i, D i) (MeasurableSet.iUnion hD)).metricOneCurrent).action f π) =
        |((R.restrict (restrictionTail D n)
          (measurableSet_restrictionTail D hD n)).metricOneCurrent).action f π| := by
      rw [← hPrefix, hAllSplit, Real.dist_eq]
      simp only [sub_add_eq_sub_sub, sub_self, zero_sub, abs_neg]
    _ ≤ (π.lipschitzConstant : ℝ) * C *
        R.toVectorMeasure.variation.real (restrictionTail D n) :=
      R.abs_metricOneCurrent_restrict_tail_action_le D hD n f π C hCabs

end MinMax.FlatTorus
