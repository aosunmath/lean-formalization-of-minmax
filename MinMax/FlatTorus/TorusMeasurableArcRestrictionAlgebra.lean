import MinMax.FlatTorus.TorusRectifiableArcMeasurableRestriction

/-! # Flat distance and addition for measurable parts of one embedded arc -/

namespace MinMax.FlatTorus

open Filter Function MeasureTheory Metric Set Topology unitInterval
open scoped symmDiff

variable {basis : LatticeBasis}

attribute [local instance] torusAmbientPolyhedralFlatGroup

/-- The flat distance between two measurable restrictions of one embedded
arc is at most the variation on their symmetric difference. -/
theorem dist_torusMeasurableArcRestrictions_le
    {x : Plane} {a b : Torus basis} {γ : Path a b} {hx : (x : Torus basis) = a}
    {K : NNReal} (hγ : LipschitzWith K γ) (hInj : Injective γ)
    {S T : Set I} {z w : TorusAmbientFlatChains basis}
    (hS : HasTorusMeasurableArcRestriction x γ hx S z)
    (hT : HasTorusMeasurableArcRestriction x γ hx T w) :
    dist z w ≤ (torusArcParameterVariation x γ hx).real (S ∆ T) := by
  let μ := torusArcParameterVariation x γ hx
  let F := torusArcGeneratedInAmbientCompletion basis
  let _ : IsFiniteMeasure μ := isFiniteMeasure_torusArcParameterVariation x γ hx hγ hInj
  obtain ⟨U, P, hU, hP, hEU, hZ⟩ := hS
  obtain ⟨V, Q, hV, hQ, hEV, hW⟩ := hT
  change Tendsto (fun n => μ.real (S ∆ U n)) atTop (𝓝 0) at hEU
  change Tendsto (fun n => μ.real (T ∆ V n)) atTop (𝓝 0) at hEV
  let B (n : ℕ) := μ.real (S ∆ U n) + (μ.real (S ∆ T) + μ.real (T ∆ V n))
  have hLim : Tendsto B atTop (𝓝 (μ.real (S ∆ T))) := by
    simpa only [add_zero, zero_add, B] using hEU.add (tendsto_const_nhds (x := μ.real (S ∆ T)) |>.add hEV)
  apply le_of_tendsto_of_tendsto' (hZ.dist hW) hLim
  intro n
  change dist (F (P n)) (F (Q n)) ≤ B n
  refine (dist_torusArcGenerated_stepRestrictions_le x γ hx hγ hInj
    (hU n).1 (hV n).1 (hU n).2 (hV n).2 (P n) (Q n) (hP n) (hQ n)).trans ?_
  have hOuter := measureReal_symmDiff_le (μ := μ) (s := U n) (t := S) (V n)
  have hInner := measureReal_symmDiff_le (μ := μ) (s := S) (t := T) (V n)
  rw [symmDiff_comm (U n) S] at hOuter
  exact hOuter.trans (add_le_add le_rfl hInner)

/-- Parameter sets agreeing almost everywhere for the arc variation give
the same completed mod-two restriction. -/
theorem HasTorusMeasurableArcRestriction.eq_of_ae_eq
    {x : Plane} {a b : Torus basis} {γ : Path a b} {hx : (x : Torus basis) = a}
    {K : NNReal} (hγ : LipschitzWith K γ) (hInj : Injective γ)
    {S T : Set I} {z w : TorusAmbientFlatChains basis}
    (hS : HasTorusMeasurableArcRestriction x γ hx S z)
    (hT : HasTorusMeasurableArcRestriction x γ hx T w)
    (h : S =ᵐ[torusArcParameterVariation x γ hx] T) : z = w := by
  have hDist := dist_torusMeasurableArcRestrictions_le hγ hInj hS hT
  rw [measureReal_def, measure_symmDiff_eq_zero_iff.mpr h, ENNReal.toReal_zero] at hDist
  exact dist_le_zero.mp hDist

private theorem intervalStepSet_compl {S : Set I} (hS : IsIntervalStepSet S) :
    IsIntervalStepSet Sᶜ := by
  obtain ⟨cuts, h₀, h₁, hS⟩ := hS
  exact ⟨cuts, h₀, h₁, fun p hp x hx y hy => not_congr (hS p hp x hx y hy)⟩

private theorem intervalStepSet_union {S T : Set I}
    (hS : IsIntervalStepSet S) (hT : IsIntervalStepSet T) : IsIntervalStepSet (S ∪ T) := by
  have h : (Sᶜ \ T)ᶜ = S ∪ T := by
    ext x
    simp only [mem_compl_iff, Set.mem_sdiff, mem_union]
    tauto
  rw [← h]
  exact intervalStepSet_compl ((intervalStepSet_compl hS).sdiff hT)

private theorem intervalStepSet_symmDiff {S T : Set I}
    (hS : IsIntervalStepSet S) (hT : IsIntervalStepSet T) : IsIntervalStepSet (S ∆ T) :=
  intervalStepSet_union (hS.sdiff hT) (hT.sdiff hS)

private theorem torusArcGenerated_stepRestrictions_symmDiff
    {x : Plane} {a b : Torus basis} {γ : Path a b} {hx : (x : Torus basis) = a}
    {K : NNReal} (hγ : LipschitzWith K γ) (hInj : Injective γ)
    {S T : Set I} (hSm : MeasurableSet S) (hTm : MeasurableSet T)
    (hS : IsIntervalStepSet S) (hT : IsIntervalStepSet T)
    {P Q W : torusArcGeneratedOneChains basis}
    (hP : P.val = (torusPathVectorMeasure x γ hx).restrict (γ '' S))
    (hQ : Q.val = (torusPathVectorMeasure x γ hx).restrict (γ '' T))
    (hW : W.val = (torusPathVectorMeasure x γ hx).restrict (γ '' (S ∆ T))) :
    torusArcGeneratedInAmbientCompletion basis W =
      torusArcGeneratedInAmbientCompletion basis P + torusArcGeneratedInAmbientCompletion basis Q := by
  let V := torusPathVectorMeasure x γ hx
  let F := torusArcGeneratedInAmbientCompletion basis
  let E := (γ.continuous.isClosedEmbedding hInj).measurableEmbedding
  obtain ⟨R, hR, _⟩ := exists_torusArcGenerated_restrict_stepSet x γ hx hγ hInj (hSm.diff hTm) (hS.sdiff hT)
  obtain ⟨U, hU, _⟩ := exists_torusArcGenerated_restrict_stepSet x γ hx hγ hInj (hTm.diff hSm) (hT.sdiff hS)
  have hSub : P - Q = R - U := by
    apply Subtype.ext
    change P.val - Q.val = R.val - U.val
    rw [hP, hQ, hR, hU, image_sdiff hInj, image_sdiff hInj]
    exact restrict_sub_restrict_eq_restrict_diffs V (E.measurableSet_image' hSm) (E.measurableSet_image' hTm)
  have hDisj : Disjoint (γ '' (S \ T)) (γ '' (T \ S)) :=
    (disjoint_left.mpr (fun _ hp hq => hp.2 hq.1)).image hInj.injOn (subset_univ _) (subset_univ _)
  have hAdd : W = R + U := by
    apply Subtype.ext
    change W.val = R.val + U.val
    rw [hW, hR, hU, Set.symmDiff_def, image_union]
    exact V.restrict_union hDisj (E.measurableSet_image' (hSm.diff hTm))
      (E.measurableSet_image' (hTm.diff hSm))
  have hNeg (y : TorusAmbientFlatChains basis) : -y = y :=
    neg_eq_iff_add_eq_zero.mpr (torusAmbientFlatChains_add_self y)
  change F W = F P + F Q
  calc
    F W = F R + F U := by rw [hAdd, F.map_add]
    _ = F (R - U) := by rw [F.map_sub, sub_eq_add_neg, hNeg]
    _ = F (P - Q) := by rw [hSub]
    _ = F P + F Q := by rw [F.map_sub, sub_eq_add_neg, hNeg]

/-- Addition modulo two sends measurable restrictions of a fixed embedded arc
to the restriction to their symmetric difference. -/
theorem HasTorusMeasurableArcRestriction.symmDiff
    {x : Plane} {a b : Torus basis} {γ : Path a b} {hx : (x : Torus basis) = a}
    {K : NNReal} (hγ : LipschitzWith K γ) (hInj : Injective γ)
    {S T : Set I} {z w : TorusAmbientFlatChains basis}
    (hS : HasTorusMeasurableArcRestriction x γ hx S z)
    (hT : HasTorusMeasurableArcRestriction x γ hx T w) :
    HasTorusMeasurableArcRestriction x γ hx (S ∆ T) (z + w) := by
  let μ := torusArcParameterVariation x γ hx
  let F := torusArcGeneratedInAmbientCompletion basis
  let _ : IsFiniteMeasure μ := isFiniteMeasure_torusArcParameterVariation x γ hx hγ hInj
  obtain ⟨U, P, hU, hP, hEU, hZ⟩ := hS
  obtain ⟨V, Q, hV, hQ, hEV, hW⟩ := hT
  have hStep (n : ℕ) : MeasurableSet (U n ∆ V n) ∧ IsIntervalStepSet (U n ∆ V n) :=
    ⟨(hU n).1.symmDiff (hV n).1, intervalStepSet_symmDiff (hU n).2 (hV n).2⟩
  choose W hWR _ using fun n =>
    exists_torusArcGenerated_restrict_stepSet x γ hx hγ hInj (hStep n).1 (hStep n).2
  refine ⟨fun n => U n ∆ V n, W, hStep, hWR, ?_, ?_⟩
  · change Tendsto (fun n => μ.real ((S ∆ T) ∆ (U n ∆ V n))) atTop (𝓝 0)
    refine squeeze_zero (fun _ => measureReal_nonneg) (fun n => ?_)
      (by simpa only [add_zero] using hEU.add hEV)
    rw [symmDiff_symmDiff_symmDiff_comm]
    exact (measureReal_mono symmDiff_subset_union).trans (measureReal_union_le _ _)
  · change Tendsto (fun n => F (W n)) atTop (𝓝 (z + w))
    refine (hZ.add hW).congr fun n => ?_
    exact (torusArcGenerated_stepRestrictions_symmDiff hγ hInj
      (hU n).1 (hV n).1 (hU n).2 (hV n).2 (hP n) (hQ n) (hWR n)).symm

end MinMax.FlatTorus
