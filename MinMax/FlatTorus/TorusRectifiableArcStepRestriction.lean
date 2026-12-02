import MinMax.FlatTorus.TorusRectifiableArcCells
import MinMax.VolumeSpectrum.IntervalStepSets

/-! # Variation control for restrictions to interval step sets -/

namespace MinMax.FlatTorus

open Filter Function MeasureTheory Metric Set unitInterval
open scoped ENNReal symmDiff

variable {basis : LatticeBasis}

local instance : NullSingletonClass (μH[1] : Measure (Torus basis)) :=
  Measure.nullSingletonClass_hausdorff _ (by norm_num)

/-- The variation of an embedded arc pulled back to its parameter interval. -/
noncomputable def torusArcParameterVariation (x : Plane) {a b : Torus basis}
    (γ : Path a b) (hx : (x : Torus basis) = a) : Measure I :=
  (torusPathVectorMeasure x γ hx).variation.comap γ

theorem torusArcParameterVariation_apply (x : Plane) {a b : Torus basis}
    (γ : Path a b) (hx : (x : Torus basis) = a) (hInj : Injective γ) (S : Set I) :
    torusArcParameterVariation x γ hx S = (torusPathVectorMeasure x γ hx).variation (γ '' S) :=
  (γ.continuous.isClosedEmbedding hInj).measurableEmbedding.comap_apply _ _

theorem isFiniteMeasure_torusArcParameterVariation
    (x : Plane) {a b : Torus basis} (γ : Path a b) (hx : (x : Torus basis) = a)
    {K : NNReal} (hγ : LipschitzWith K γ) (hInj : Injective γ) :
    IsFiniteMeasure (torusArcParameterVariation x γ hx) := by
  let _ : IsFiniteMeasure (torusPathVectorMeasure x γ hx).variation :=
    isFiniteMeasure_variation_torusPathVectorMeasure x γ hx hγ
  refine ⟨?_⟩
  rw [torusArcParameterVariation_apply x γ hx hInj]
  exact measure_lt_top _ _

theorem nullSingletonClass_torusArcParameterVariation
    (x : Plane) {a b : Torus basis} (γ : Path a b) (hx : (x : Torus basis) = a)
    {K : NNReal} (hγ : LipschitzWith K γ) (hInj : Injective γ) :
    NullSingletonClass (torusArcParameterVariation x γ hx) := by
  refine ⟨fun t => ?_⟩
  rw [torusArcParameterVariation_apply x γ hx hInj, image_singleton,
    variation_torusPathVectorMeasure_eq_hausdorffMeasure x γ hx hγ hInj.injOn]
  exact le_antisymm (Measure.restrict_le_self _ |>.trans_eq (measure_singleton _)) zero_le

private theorem restrict_sub_restrict_eq_restrict_diffs
    (V : VectorMeasure (Torus basis) Plane) {S T : Set (Torus basis)}
    (hS : MeasurableSet S) (hT : MeasurableSet T) :
    V.restrict S - V.restrict T = V.restrict (S \ T) - V.restrict (T \ S) := by
  rw [← V.restrict_inter_add_sdiff hS hT, ← V.restrict_inter_add_sdiff hT hS, inter_comm T S]
  abel

/-- Restrictions to an interval step set lie in the arc-generated group.
Their completed mass is bounded by the variation on the parameter set. -/
theorem exists_torusArcGenerated_restrict_stepSet
    (x : Plane) {a b : Torus basis} (γ : Path a b) (hx : (x : Torus basis) = a)
    {K : NNReal} (hγ : LipschitzWith K γ) (hInj : Injective γ)
    {S : Set I} (hS : MeasurableSet S) (hStep : IsIntervalStepSet S) :
    let μ := torusArcParameterVariation x γ hx
    let V := torusPathVectorMeasure x γ hx
    ∃ W : torusArcGeneratedOneChains basis, W.val = V.restrict (γ '' S) ∧
      HasTorusAmbientMassBound (torusArcGeneratedInAmbientCompletion basis W) (μ.real S) := by
  intro μ V
  let _ : NullSingletonClass μ := nullSingletonClass_torusArcParameterVariation x γ hx hγ hInj
  obtain ⟨cuts, t, ht, hT⟩ := hStep.exists_cells_ae_eq μ
  let T := ⋃ p ∈ t, Ioo p.1 p.2
  let E := (γ.continuous.isClosedEmbedding hInj).measurableEmbedding
  have hTm : MeasurableSet T := MeasurableSet.biUnion t.countable_toSet fun _ _ => measurableSet_Ioo
  have hMeasure : V.variation ((γ '' S) ∆ (γ '' T)) = 0 := by
    rw [← image_symmDiff hInj]
    change V.variation (γ '' (S ∆ T)) = 0
    rw [← torusArcParameterVariation_apply x γ hx hInj]
    have hEmpty : (S ∆ T) =ᵐ[μ] (∅ : Set I) := by
      filter_upwards [hT] with y hy
      change (y ∈ S) = (y ∈ T) at hy
      simp only [Set.symmDiff_def, mem_union, Set.mem_sdiff, hy, and_not_self, or_self, mem_empty_iff_false]
    exact (measure_congr hEmpty).trans measure_empty
  have hS' := E.measurableSet_image' hS
  have hT' := E.measurableSet_image' hTm
  have hRestrict : V.restrict (γ '' S) = V.restrict (γ '' T) := by
    apply sub_eq_zero.mp
    rw [restrict_sub_restrict_eq_restrict_diffs V hS' hT']
    have hZero {R : Set (Torus basis)} (hR : MeasurableSet R) (hSub : R ⊆ (γ '' S) ∆ (γ '' T)) :
        V.restrict R = 0 := by
      apply VectorMeasure.variation_eq_zero.mp
      rw [VectorMeasure.variation_restrict hR]
      exact Measure.restrict_eq_zero.mpr (measure_mono_null hSub hMeasure)
    rw [hZero (hS'.diff hT') subset_union_left, hZero (hT'.diff hS') subset_union_right, sub_zero]
  obtain ⟨W, hW, hMass⟩ := exists_torusArcGenerated_restrict_disjoint_cells x γ hx hγ hInj t
    (fun p hp => (mem_intervalCells.mp (ht hp)).2.2.1)
    (fun _ hp _ hq hne => intervalCells_pairwiseDisjoint cuts (ht hp) (ht hq) hne)
  refine ⟨W, hW.trans hRestrict.symm, ?_⟩
  have hValue : μ.real S = V.variation.real (γ '' T) := by
    rw [measureReal_def, measureReal_def, measure_congr hT]
    exact congrArg ENNReal.toReal (torusArcParameterVariation_apply x γ hx hInj T)
  rw [hValue]
  exact hMass

/-- The flat distance between two interval step restrictions of a common
embedded arc is bounded by the variation of their symmetric difference. -/
theorem dist_torusArcGenerated_stepRestrictions_le
    (x : Plane) {a b : Torus basis} (γ : Path a b) (hx : (x : Torus basis) = a)
    {K : NNReal} (hγ : LipschitzWith K γ) (hInj : Injective γ)
    {S T : Set I} (hS : MeasurableSet S) (hT : MeasurableSet T)
    (hStepS : IsIntervalStepSet S) (hStepT : IsIntervalStepSet T)
    (W Z : torusArcGeneratedOneChains basis)
    (hW : W.val = (torusPathVectorMeasure x γ hx).restrict (γ '' S))
    (hZ : Z.val = (torusPathVectorMeasure x γ hx).restrict (γ '' T)) :
    letI := torusAmbientPolyhedralFlatGroup basis
    dist (torusArcGeneratedInAmbientCompletion basis W) (torusArcGeneratedInAmbientCompletion basis Z) ≤
      (torusArcParameterVariation x γ hx).real (S ∆ T) := by
  let _ := torusAmbientPolyhedralFlatGroup basis
  let μ := torusArcParameterVariation x γ hx
  let V := torusPathVectorMeasure x γ hx
  let F := torusArcGeneratedInAmbientCompletion basis
  let E := (γ.continuous.isClosedEmbedding hInj).measurableEmbedding
  obtain ⟨P, hP, hMassP⟩ := exists_torusArcGenerated_restrict_stepSet x γ hx hγ hInj (hS.diff hT) (hStepS.sdiff hStepT)
  obtain ⟨Q, hQ, hMassQ⟩ := exists_torusArcGenerated_restrict_stepSet x γ hx hγ hInj (hT.diff hS) (hStepT.sdiff hStepS)
  have hEq : W - Z = P - Q := by
    apply Subtype.ext
    change W.val - Z.val = P.val - Q.val
    rw [hW, hZ, hP, hQ, image_sdiff hInj, image_sdiff hInj,
      restrict_sub_restrict_eq_restrict_diffs V (E.measurableSet_image' hS) (E.measurableSet_image' hT)]
  change dist (F W) (F Z) ≤ μ.real (S ∆ T)
  rw [dist_eq_norm, ← F.map_sub, hEq, F.map_sub]
  refine (norm_sub_le _ _).trans ((add_le_add (norm_le_of_hasTorusAmbientMassBound _ hMassP)
    (norm_le_of_hasTorusAmbientMassBound _ hMassQ)).trans_eq ?_)
  let _ : IsFiniteMeasure μ := isFiniteMeasure_torusArcParameterVariation x γ hx hγ hInj
  change μ.real (S \ T) + μ.real (T \ S) = μ.real (S ∆ T)
  simp only [Set.symmDiff_def, measureReal_def]
  rw [measure_union (disjoint_left.mpr fun _ hp hq => hp.2 hq.1)
    (hT.diff hS), ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _)]

end MinMax.FlatTorus
