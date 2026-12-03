import MinMax.FlatTorus.TorusArcOrientedStepRestriction

/-! # Exact lengths of oriented subarc restrictions -/

namespace MinMax.FlatTorus.EmbeddedTorusArc

open MeasureTheory Set unitInterval

variable {basis : LatticeBasis}

/-- An open parameter interval gives one oriented embedded subarc. Its
mass is exactly the variation measure of that interval in arc coordinates. -/
theorem exists_subarc_interval_restriction (γ : EmbeddedTorusArc basis) {l r : I} (hlr : l < r) :
    ∃ α : EmbeddedTorusArc basis,
      let U := torusPathVectorMeasure α.initialLift α.path α.projects
      (torusPathVectorMeasure γ.initialLift γ.path γ.projects).restrict (γ.path '' Ioo l r) = U ∧
      U.variation.real univ =
        (torusArcParameterVariation γ.initialLift γ.path γ.projects).real (Ioo l r) := by
  let F := liftTorusPath basis γ.initialLift γ.path γ.projects
  let hF := congrFun (liftTorusPath_lifts basis γ.initialLift γ.path γ.projects)
  let V := torusPathVectorMeasure γ.initialLift γ.path γ.projects
  let ρ := torusArcParameterVariation γ.initialLift γ.path γ.projects
  let α : EmbeddedTorusArc basis :=
    ⟨_, _, torusPathSubarc γ.path l r, F l, hF l, _,
      lipschitzWith_torusPathSubarc γ.lipschitz l r,
      γ.injective.comp (injective_arcIntervalParameter hlr)⟩
  have hRestr : V.restrict (γ.path '' Ioo l r) =
      torusPathVectorMeasure α.initialLift α.path α.projects := by
    rw [← restrict_torusPathVectorMeasure_image_Icc_eq_image_Ioo γ.initialLift γ.path γ.projects
      γ.lipschitz γ.injective l r]
    exact restrict_torusPathVectorMeasure_image_Icc γ.initialLift γ.path γ.projects γ.lipschitz γ.injective
      l r hlr.le
  refine ⟨α, hRestr, ?_⟩
  let e := (γ.path.continuous.isClosedEmbedding γ.injective).measurableEmbedding
  have hS : MeasurableSet (γ.path '' Ioo l r) := e.measurableSet_image' measurableSet_Ioo
  change (torusPathVectorMeasure α.initialLift α.path α.projects).variation.real univ = ρ.real (Ioo l r)
  rw [← hRestr, VectorMeasure.variation_restrict hS, measureReal_restrict_apply_univ,
    ← show ρ.map γ.path = V.variation from γ.map_torusArcParameterVariation,
    measureReal_def, measureReal_def, e.map_apply, γ.injective.preimage_image]

end MinMax.FlatTorus.EmbeddedTorusArc
