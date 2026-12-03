import MinMax.FlatTorus.TorusRectifiableCarrierAlgebra

/-! # Agreement of the rectifiable carrier map with an embedded segment -/

namespace MinMax.FlatTorus

open Function MeasureTheory Set unitInterval
open scoped ENNReal

variable {basis : LatticeBasis}

attribute [local instance] torusAmbientPolyhedralFlatGroup

/-- A restriction to one embedded arc already represents its carrier in
the countable carrier model. -/
theorem HasTorusRectifiableCarrierClass.of_arc_restriction (γ : EmbeddedTorusArc basis)
    {S : Set (Torus basis)} (hS : MeasurableSet S) (hSub : S ⊆ range γ.path)
    {z : TorusAmbientFlatChains basis}
    (hz : HasTorusMeasurableArcRestriction γ.initialLift γ.path γ.projects (γ.path ⁻¹' S) z) :
    HasTorusRectifiableCarrierClass S z := by
  let P (n : ℕ) : Set (Torus basis) := if n = 0 then S else ∅
  let a (n : ℕ) : TorusAmbientFlatChains basis := if n = 0 then z else 0
  have hP (n : ℕ) : MeasurableSet (P n) := by
    by_cases hn : n = 0 <;> simp [P, hn, hS]
  have hSubP (n : ℕ) : P n ⊆ S ∩ range γ.path := by
    by_cases hn : n = 0 <;> simp [P, hn, hSub]
  have hSep : Pairwise (Disjoint on P) := by
    intro i j hij
    change Disjoint (P i) (P j)
    by_cases hi : i = 0
    · have hj : j ≠ 0 := fun h => hij (hi.trans h.symm)
      simp [P, hi, hj]
    · simp [P, hi]
  have hCover : S ⊆ ⋃ n, P n := fun p hp => mem_iUnion.mpr ⟨0, by simpa [P] using hp⟩
  have hNull : (μH[1] : Measure (Torus basis)) (S \ ⋃ n, P n) = 0 := by
    rw [sdiff_eq_empty.mpr hCover, measure_empty]
  have hR (n : ℕ) : HasTorusMeasurableArcRestriction γ.initialLift γ.path γ.projects
      (γ.path ⁻¹' P n) (a n) := by
    by_cases hn : n = 0
    · simpa only [P, a, ite_eq_left hn] using hz
    · have hStep : IsIntervalStepSet (∅ : Set I) := ⟨{0, 1}, by simp, by simp, by simp⟩
      simpa only [P, a, ite_eq_right hn, preimage_empty, map_zero] using
        hasTorusMeasurableArcRestriction_of_stepSet γ.initialLift γ.path γ.projects
          MeasurableSet.empty hStep 0 (by simp)
  exact ⟨fun _ => γ, P, a, hP, hSep, hSubP, hNull, hR, hasSum_ite_eq (0 : ℕ) z⟩

/-- The zero chain represents the empty carrier in any embedded arc chart. -/
theorem EmbeddedTorusArc.emptyCarrierClass (γ : EmbeddedTorusArc basis) :
    HasTorusRectifiableCarrierClass (∅ : Set (Torus basis)) 0 := by
  apply HasTorusRectifiableCarrierClass.of_arc_restriction γ MeasurableSet.empty (empty_subset _)
  have hStep : IsIntervalStepSet (∅ : Set I) := ⟨{0, 1}, by simp, by simp, by simp⟩
  simpa only [preimage_empty, map_zero] using
    hasTorusMeasurableArcRestriction_of_stepSet γ.initialLift γ.path γ.projects
      MeasurableSet.empty hStep 0 (by simp)

/-- The entire trace of an embedded arc represents the completed class of
its oriented arc measure. -/
theorem EmbeddedTorusArc.hasCarrierClass_range_of_arcGenerated (γ : EmbeddedTorusArc basis)
    (W : torusArcGeneratedOneChains basis)
    (hW : W.val = torusPathVectorMeasure γ.initialLift γ.path γ.projects) :
    HasTorusRectifiableCarrierClass (range γ.path) (torusArcGeneratedInAmbientCompletion basis W) := by
  have hFull : (torusPathVectorMeasure γ.initialLift γ.path γ.projects).restrict (γ.path '' (univ : Set I)) =
      torusPathVectorMeasure γ.initialLift γ.path γ.projects := by
    have h := restrict_torusPathVectorMeasure_image_Icc γ.initialLift γ.path γ.projects γ.lipschitz γ.injective 0 1 bot_le
    have hi : Icc (0 : I) 1 = univ := Icc_bot_top
    dsimp only at h
    rw [hi, torusPathVectorMeasure_subarc_unitInterval] at h
    exact h
  have hStep : IsIntervalStepSet (univ : Set I) := ⟨{0, 1}, by simp, by simp, by simp⟩
  apply HasTorusRectifiableCarrierClass.of_arc_restriction γ
    (isCompact_range γ.path.continuous).isClosed.measurableSet subset_rfl
  rw [preimage_range]
  exact hasTorusMeasurableArcRestriction_of_stepSet γ.initialLift γ.path γ.projects
    MeasurableSet.univ hStep W (hW.trans hFull.symm)

/-- A nondegenerate segment shorter than the systole represents the
multiplicity-one carrier of its projected trace. -/
theorem hasTorusRectifiableCarrierClass_torusPolyhedralSegment (a b : Plane) (hne : a ≠ b)
    (hShort : ENNReal.ofReal ‖b - a‖ < latticeSystole basis) :
    HasTorusRectifiableCarrierClass (range (torusSegmentPath basis a b))
      (torusPolyhedralOneChainModTwo basis (torusPolyhedralSegment basis a b)) := by
  let path := torusSegmentPath basis a b
  let hLip := lipschitzWith_torusSegmentPath (basis := basis) a b
  let hInj := injective_torusSegmentPath_of_length_lt_systole a b hne hShort
  let γ : EmbeddedTorusArc basis := ⟨_, _, path, a, rfl, _, hLip, hInj⟩
  let P := torusPolyhedralSegment basis a b
  let W : torusArcGeneratedOneChains basis := ⟨P.val, arcGeneratedMeasure_of_torusPolyhedralOneChain P⟩
  have h := γ.hasCarrierClass_range_of_arcGenerated W rfl
  change HasTorusRectifiableCarrierClass (range path)
    (torusArcGeneratedInAmbientCompletion basis ⟨P.val, arcGeneratedMeasure_of_torusPolyhedralOneChain P⟩) at h
  rwa [torusArcGeneratedInAmbientCompletion_polyhedral] at h

end MinMax.FlatTorus
