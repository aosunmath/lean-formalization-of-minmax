import MinMax.FlatTorus.TorusEmbeddedGraphCover
import MinMax.FlatTorus.TorusPolyhedralModTwoVariation
import MinMax.FlatTorus.TorusRectifiableCarrierNullSets
import MinMax.FlatTorus.TorusRectifiableSegmentCompatibility

/-! # Agreement of rectifiable carrier classes with mod-two polyhedral chains -/

namespace MinMax.FlatTorus

open MeasureTheory Set UniformSpace unitInterval
open scoped ENNReal

variable {basis : LatticeBasis}

attribute [local instance] torusAmbientPolyhedralFlatGroup

private theorem hasTorusRectifiableCarrierClass_reduced_segments (s : Finset (ShortTorusSegment basis))
    (hDis : (s : Set (ShortTorusSegment basis)).Pairwise fun P Q =>
      AEDisjoint (μH[1] : Measure (Torus basis)) P.carrier Q.carrier) :
    HasTorusRectifiableCarrierClass (⋃ P ∈ s, P.carrier)
      ((∑ P ∈ s, torusPolyhedralOneChainModTwo basis ⟨P.vectorMeasure, P.vectorMeasure_mem_polyhedral⟩ :
        TorusPolyhedralOneChainsModTwo basis) : TorusAmbientFlatChains basis) := by
  classical
  let μ := (μH[1] : Measure (Torus basis))
  induction s using Finset.induction_on with
  | empty =>
    obtain ⟨γ⟩ := nonempty_embeddedTorusArc basis
    have hStep : IsIntervalStepSet (∅ : Set I) := ⟨{0, 1}, by simp, by simp, by simp⟩
    have hArc : HasTorusMeasurableArcRestriction γ.initialLift γ.path γ.projects (γ.path ⁻¹' ∅) 0 := by
      simpa only [preimage_empty, map_zero] using
        hasTorusMeasurableArcRestriction_of_stepSet γ.initialLift γ.path γ.projects
          MeasurableSet.empty hStep 0 (by simp)
    simpa only [Finset.notMem_empty, iUnion_of_empty, iUnion_empty, Finset.sum_empty, Completion.coe_zero]
      using HasTorusRectifiableCarrierClass.of_arc_restriction γ MeasurableSet.empty (empty_subset _) hArc
  | insert P s hP ih =>
    have hTail := ih (fun _ hQ _ hR hne => hDis (Finset.mem_insert_of_mem hQ) (Finset.mem_insert_of_mem hR) hne)
    have hHead : HasTorusRectifiableCarrierClass P.carrier
        (torusPolyhedralOneChainModTwo basis ⟨P.vectorMeasure, P.vectorMeasure_mem_polyhedral⟩) :=
      hasTorusRectifiableCarrierClass_torusPolyhedralSegment P.start P.finish P.start_ne_finish P.short
    have hAe : AEDisjoint μ P.carrier (⋃ Q ∈ s, Q.carrier) := by
      change μ (P.carrier ∩ ⋃ Q ∈ s, Q.carrier) = 0
      simp_rw [inter_iUnion]
      refine le_antisymm ((measure_biUnion_finset_le s fun Q => P.carrier ∩ Q.carrier).trans_eq ?_) zero_le
      apply Finset.sum_eq_zero
      intro Q hQ
      exact hDis (Finset.mem_insert_self P s) (Finset.mem_insert_of_mem hQ) (fun h => hP (h.symm ▸ hQ))
    have hM : MeasurableSet (⋃ Q ∈ s, Q.carrier) :=
      MeasurableSet.biUnion s.countable_toSet fun Q _ => Q.measurableSet_carrier
    have hLen : μ (⋃ Q ∈ s, Q.carrier) < ∞ := by
      rw [← Measure.restrict_apply_univ]
      change shortTorusSegmentCarrierMeasure s univ < ∞
      exact measure_lt_top _ _
    rw [Finset.set_biUnion_insert, Finset.sum_insert hP, Completion.coe_add]
    exact hHead.union_of_ae_disjoint P.measurableSet_carrier hM P.measure_carrier_lt_top hLen hAe hTail

/-- The polyhedral chain's intrinsic least variation is the Hausdorff
measure on a rectifiable carrier representing the same flat class. -/
theorem exists_rectifiableCarrierClass_of_torusPolyhedralModTwo (x : TorusPolyhedralOneChainsModTwo basis) :
    ∃ S : Set (Torus basis), MeasurableSet S ∧ (μH[1] : Measure (Torus basis)) S < ∞ ∧
      HasTorusRectifiableCarrierClass S (x : TorusAmbientFlatChains basis) ∧
      torusPolyhedralModTwoVariation x = (μH[1] : Measure (Torus basis)).restrict S := by
  obtain ⟨s, hDis, hEq⟩ := exists_reduced_polyhedral_shortTorusSegment_family x
  let S := ⋃ P ∈ s, P.carrier
  have hSm : MeasurableSet S := MeasurableSet.biUnion s.countable_toSet fun P _ => P.measurableSet_carrier
  have hLen : (μH[1] : Measure (Torus basis)) S < ∞ := by
    rw [← Measure.restrict_apply_univ]
    change shortTorusSegmentCarrierMeasure s univ < ∞
    exact measure_lt_top _ _
  refine ⟨S, hSm, hLen, ?_, ?_⟩
  · rw [hEq]
    exact hasTorusRectifiableCarrierClass_reduced_segments s hDis
  · rw [hEq, torusPolyhedralModTwoVariation_reduced s hDis]
    rfl

end MinMax.FlatTorus
