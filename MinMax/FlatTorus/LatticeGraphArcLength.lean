import MinMax.FlatTorus.FourierGraphMeasure
import MinMax.FlatTorus.TorusArcLengthMeasure

/-!
# Length measure of an embedded lattice graph

A graph of absolute multiplicity one has mass measure equal to the
one-dimensional Hausdorff measure of the graph in the flat metric.
-/

namespace MinMax.FlatTorus.LatticeGraphPatch

open MeasureTheory Set
open scoped ENNReal NNReal Interval

variable {basis : LatticeBasis}

/-- The graph is injective on its parameter interval. -/
theorem injOn_curve (p : LatticeGraphPatch basis) : InjOn p.curve (Icc p.left p.right) := by
  intro a ha b hb he
  have ha' : (a, 0) ∈ Icc (p.left, -p.radius) (p.right, p.radius) :=
    ⟨⟨ha.1, neg_nonpos.mpr p.radius_pos.le⟩, ⟨ha.2, p.radius_pos.le⟩⟩
  have hb' : (b, 0) ∈ Icc (p.left, -p.radius) (p.right, p.radius) :=
    ⟨⟨hb.1, neg_nonpos.mpr p.radius_pos.le⟩, ⟨hb.2, p.radius_pos.le⟩⟩
  exact congrArg Prod.fst (p.injective_on_box ha' hb' he)

/-- Integrating speed along the graph gives its length measure. -/
theorem map_graphSpeed_eq_hausdorff (p : LatticeGraphPatch basis) :
    (((volume : Measure ℝ).restrict (Icc p.left p.right)).withDensity
      (fun a => ‖latticeGraphVelocity basis p.swapAxes p.graph a‖ₑ)).map p.curve =
    (μH[1] : Measure (Torus basis)).restrict (p.curve '' Icc p.left p.right) := by
  let v := latticeGraphVelocity basis p.swapAxes p.graph
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (continuousOn_latticeGraphVelocity basis p.swapAxes p.contDiffAt_graph)
  have hLip : LipschitzOnWith C.toNNReal p.lift (Icc p.left p.right) := by
    apply (convex_Icc p.left p.right).lipschitzOnWith_of_nnnorm_hasDerivWithin_le
      (f' := v) (fun t ht => (p.hasDerivAt_lift ht).hasDerivWithinAt)
    intro t ht
    exact (hC t ht).trans (Real.le_coe_toNNReal _)
  have hProj : (fun t : ℝ => (p.lift t : Torus basis)) = p.curve := funext p.coe_lift
  have hInj : InjOn (fun t : ℝ => (p.lift t : Torus basis)) (Ioo p.left p.right) :=
    hProj.symm ▸ p.injOn_curve.mono Ioo_subset_Icc_self
  have hLength := map_lengthMeasure_eq_hausdorff_restrict_projectedArc_of_lipschitzOn p.left_lt_right.le hLip
    (fun t ht => p.hasDerivAt_lift (Ioo_subset_Icc_self ht)) hInj
  rw [hProj] at hLength
  exact hLength

/-- Pairing a form with an oriented tangent on a graph is the integral of
that form against the signed velocity on the parameter interval. -/
theorem integral_tangent_eq_graphIntegral (p : LatticeGraphPatch basis)
    {T : Torus basis → Plane} (hT : Measurable T) (ω : ContinuousOneForm basis)
    (hVel : ∀ t ∈ Ioo p.left p.right,
      let w := latticeGraphVelocity basis p.swapAxes p.graph t
      (p.multiplicity : ℝ) • w = ‖w‖ • T (p.curve t)) :
    (∫ q, ω q (T q) ∂((μH[1] : Measure (Torus basis)).restrict (p.curve '' Icc p.left p.right))) =
      (p.multiplicity : ℝ) * ∫ t in p.left..p.right,
        ω (p.curve t) (latticeGraphVelocity basis p.swapAxes p.graph t) := by
  let w := latticeGraphVelocity basis p.swapAxes p.graph
  let μ := (volume : Measure ℝ).restrict (Icc p.left p.right)
  have hw : Measurable w := (latticePlaneLift basis p.swapAxes).continuous.measurable.comp
    (measurable_const.prodMk (measurable_deriv p.graph))
  have hEval : Measurable (fun q => ω q (T q)) :=
    (continuous_fst.clm_apply continuous_snd).measurable.comp (ω.continuous.measurable.prodMk hT)
  rw [← p.map_graphSpeed_eq_hausdorff, integral_map p.measurable_curve.aemeasurable hEval.aestronglyMeasurable,
    integral_withDensity_eq_integral_toReal_smul hw.enorm (Filter.Eventually.of_forall fun _ => enorm_lt_top)]
  have hIoo : ∀ᵐ t ∂μ, t ∈ Ioo p.left p.right := by
    change ∀ᵐ t ∂(volume : Measure ℝ).restrict (Icc p.left p.right), t ∈ Ioo p.left p.right
    rw [← Measure.restrict_congr_set (Ioo_ae_eq_Icc (μ := (volume : Measure ℝ)))]
    exact ae_restrict_mem measurableSet_Ioo
  have hInt : (∫ t, (‖w t‖ₑ).toReal • ω (p.curve t) (T (p.curve t)) ∂μ) =
      ∫ t, (p.multiplicity : ℝ) * ω (p.curve t) (w t) ∂μ := by
    apply integral_congr_ae
    filter_upwards [hIoo] with t ht
    rw [toReal_enorm, ← map_smul, ← hVel t ht, map_smul, smul_eq_mul]
  rw [hInt, integral_const_mul, intervalIntegral.integral_of_le p.left_lt_right.le]
  have hMu : μ = (volume : Measure ℝ).restrict (Ioc p.left p.right) :=
    (Measure.restrict_congr_set Ioc_ae_eq_Icc).symm
  rw [hMu]

/-- With unit absolute multiplicity, the variation of the graph measure is its length measure. -/
theorem variation_vectorMeasure_eq_hausdorff (p : LatticeGraphPatch basis)
    (hm : p.multiplicity = 1 ∨ p.multiplicity = -1) :
    p.vectorMeasure.variation = (μH[1] : Measure (Torus basis)).restrict
      (p.curve '' Icc p.left p.right) := by
  have hLength := p.map_graphSpeed_eq_hausdorff
  rw [p.variation_vectorMeasure]
  rcases hm with hm | hm
  · simpa only [hm, Int.cast_one, one_smul] using hLength
  · simpa only [hm, Int.cast_neg, Int.cast_one, neg_smul, one_smul, enorm_neg] using hLength

end MinMax.FlatTorus.LatticeGraphPatch
