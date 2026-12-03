import MinMax.FlatTorus.TorusRectifiableArcStepRestriction
import MinMax.FlatTorus.TorusRectifiableOrientation
import MinMax.FlatTorus.TorusArcCarrierEstimates

/-! # Oriented restrictions to finite interval step sets -/

namespace MinMax.FlatTorus.EmbeddedTorusArc

open Filter Function MeasureTheory Set unitInterval
open scoped ENNReal

variable {basis : LatticeBasis}

/-- Pushing the parameter variation forward along the embedded arc recovers
the variation of the arc measure. -/
theorem map_torusArcParameterVariation (γ : EmbeddedTorusArc basis) :
    (torusArcParameterVariation γ.initialLift γ.path γ.projects).map γ.path =
      (torusPathVectorMeasure γ.initialLift γ.path γ.projects).variation := by
  let e := (γ.path.continuous.isClosedEmbedding γ.injective).measurableEmbedding
  rw [torusArcParameterVariation, e.map_comap, variation_torusPathVectorMeasure_eq_hausdorffMeasure
    γ.initialLift γ.path γ.projects γ.lipschitz γ.injective.injOn,
    Measure.restrict_restrict e.measurableSet_range, inter_self]

/-- The oriented measure of an embedded arc over a measurable interval step
set is a finite sum of oriented embedded subarcs. -/
theorem exists_step_restriction_eq_sum_subarcs (γ : EmbeddedTorusArc basis)
    {T : Set I} (hT : MeasurableSet T) (hStep : IsIntervalStepSet T) :
    ∃ (s : Finset (I × I)) (α : s → EmbeddedTorusArc basis),
      (torusPathVectorMeasure γ.initialLift γ.path γ.projects).restrict (γ.path '' T) =
        ∑ p : s, torusPathVectorMeasure (α p).initialLift (α p).path (α p).projects := by
  classical
  let V := torusPathVectorMeasure γ.initialLift γ.path γ.projects
  let ρ := torusArcParameterVariation γ.initialLift γ.path γ.projects
  let _ : NullSingletonClass ρ :=
    nullSingletonClass_torusArcParameterVariation γ.initialLift γ.path γ.projects γ.lipschitz γ.injective
  obtain ⟨cuts, s, hs, hAE⟩ := hStep.exists_cells_ae_eq ρ
  let l (p : s) := p.val.1
  let r (p : s) := p.val.2
  let E := ⋃ p : s, Ioo (l p) (r p)
  have hE : MeasurableSet E := MeasurableSet.iUnion fun _ => measurableSet_Ioo
  have hEq : E = ⋃ p ∈ s, Ioo p.1 p.2 := by
    ext t
    constructor
    · intro ht
      obtain ⟨p, hp⟩ := mem_iUnion.mp ht
      exact mem_iUnion₂.mpr ⟨p.val, p.property, hp⟩
    · intro ht
      obtain ⟨p, hp, ht⟩ := mem_iUnion₂.mp ht
      exact mem_iUnion.mpr ⟨⟨p, hp⟩, ht⟩
  have hAE' : T =ᵐ[ρ] E := hEq ▸ hAE
  have hOrder (p : s) : l p < r p := (mem_intervalCells.mp (hs p.property)).2.2.1
  have hDis : Pairwise (Disjoint on fun p : s => Ioo (l p) (r p)) :=
    fun p q hne => intervalCells_pairwiseDisjoint cuts (hs p.property) (hs q.property)
      (fun he => hne (Subtype.ext he))
  let F := liftTorusPath basis γ.initialLift γ.path γ.projects
  let hF := congrFun (liftTorusPath_lifts basis γ.initialLift γ.path γ.projects)
  let α (p : s) : EmbeddedTorusArc basis :=
    ⟨_, _, torusPathSubarc γ.path (l p) (r p), F (l p), hF (l p), _,
      lipschitzWith_torusPathSubarc γ.lipschitz (l p) (r p),
      γ.injective.comp (injective_arcIntervalParameter (hOrder p))⟩
  have hRestr (p : s) : V.restrict (γ.path '' Ioo (l p) (r p)) =
      torusPathVectorMeasure (α p).initialLift (α p).path (α p).projects := by
    rw [← restrict_torusPathVectorMeasure_image_Icc_eq_image_Ioo γ.initialLift γ.path γ.projects
      γ.lipschitz γ.injective (l p) (r p)]
    exact restrict_torusPathVectorMeasure_image_Icc γ.initialLift γ.path γ.projects γ.lipschitz γ.injective
      (l p) (r p) (hOrder p).le
  let e := (γ.path.continuous.isClosedEmbedding γ.injective).measurableEmbedding
  have hImg : γ.path '' T =ᵐ[V.variation] γ.path '' E := by
    rw [← γ.map_torusArcParameterVariation]
    apply e.ae_map_iff.mpr
    filter_upwards [hAE'] with t ht
    have hMem (S : Set I) : γ.path t ∈ γ.path '' S ↔ t ∈ S :=
      ⟨fun ⟨u, hu, heu⟩ => γ.injective heu ▸ hu, fun ht => ⟨t, ht, rfl⟩⟩
    exact propext ((hMem T).trans ((iff_of_eq ht).trans (hMem E).symm))
  obtain ⟨g, _, hgI, hgD, _⟩ := exists_unit_torusArc_polar γ
  change Integrable g V.variation at hgI
  change V.variation.withDensityᵥ g = V at hgD
  have hSame : V.restrict (γ.path '' T) = V.restrict (γ.path '' E) := by
    rw [← hgD, restrict_withDensityVector hgI (e.measurableSet_image' hT),
      restrict_withDensityVector hgI (e.measurableSet_image' hE), Measure.restrict_congr_set hImg]
  refine ⟨s, α, hSame.trans ?_⟩
  rw [restrict_torusPathVectorMeasure_image_iUnion_Ioo_eq_sum γ.initialLift γ.path γ.projects
    γ.injective l r hDis]
  exact Finset.sum_congr rfl fun p _ => hRestr p

end MinMax.FlatTorus.EmbeddedTorusArc
