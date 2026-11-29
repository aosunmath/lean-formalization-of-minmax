import MinMax.FlatTorus.FourierGraphMeasure
import MinMax.FlatTorus.TorusArcLengthMeasure

/-!
# Length measure of an embedded lattice graph

A graph of absolute multiplicity one has mass measure equal to the
one-dimensional Hausdorff measure of the graph in the flat metric.
-/

namespace MinMax.FlatTorus.LatticeGraphPatch

open MeasureTheory Set
open scoped ENNReal NNReal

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
