import MinMax.FlatTorus.TorusMassControlledArcApproximation
import MinMax.FlatTorus.TorusWeightedArcPolyhedralApproximation
import MinMax.FlatTorus.TorusIntegralFlatPolyhedralComparison

/-! # Polyhedral approximation by rectifiable normal flat decompositions -/

namespace MinMax.FlatTorus

open MeasureTheory Set Topology

variable {basis : LatticeBasis}

/-- Every rectifiable torus current is approximable by signed polyhedral
currents through small rectifiable remainders and integer density fillings
with rectifiable signed boundary. -/
theorem TorusIntegerRectifiableOne.exists_polyhedral_approximation_with_rectifiable_filling_boundary
    (R : TorusIntegerRectifiableOne basis) {ε : ℝ} (hε : 0 < ε) :
    ∃ (P : torusPolyhedralOneChains basis) (E W : TorusIntegerRectifiableOne basis)
      (u : torusIntegerAreaDensities basis),
      R.toVectorMeasure = P.val + E.toVectorMeasure + W.toVectorMeasure ∧
      (∀ ω : SmoothTorusOneForm basis, areaDensityBoundary ω.val ω.property u.val =
        vectorMeasureOneFormEval W.toVectorMeasure ω.val) ∧
      E.toVectorMeasure.variation.real univ + ‖u.val‖ < ε := by
  classical
  obtain ⟨J, hJ, α, k, hNear, _⟩ := R.exists_mass_controlled_embeddedArc_approximation (half_pos hε)
  let _ := hJ
  let U (j : J) := torusPathVectorMeasure (α j).initialLift (α j).path (α j).projects
  let V := ∑ j : J, k j • U j
  have hV : V ∈ torusIntegerRectifiableOneMeasures basis := by
    apply torusEmbeddedArcMeasures_le_integerRectifiable
    exact (torusEmbeddedArcMeasures basis).sum_mem fun j _ =>
      (torusEmbeddedArcMeasures basis).zsmul_mem (AddSubgroup.subset_closure ⟨α j, rfl⟩) (k j)
  obtain ⟨P, u, _, _, hULim, hFill⟩ :=
    exists_polyhedral_approximation_of_weighted_embeddedArcs_with_filling Finset.univ α k
  obtain ⟨n, hn⟩ := ((continuous_norm.continuousAt.tendsto.comp hULim).eventually_lt_const
    (by simpa only [norm_zero] using half_pos hε)).exists
  obtain ⟨E, hE⟩ := sub_mem R.toRectifiableMeasure.property hV
  obtain ⟨W, hW⟩ := sub_mem hV (torusPolyhedralOneChains_le_integerRectifiable (P n).property)
  have hE' : E.toVectorMeasure = R.toVectorMeasure - V := hE
  have hW' : W.toVectorMeasure = V - (P n).val := hW
  refine ⟨P n, E, W, u n, ?_, ?_, ?_⟩
  · rw [hE', hW']
    abel
  · intro ω
    let _ : IsFiniteMeasure V.variation := by
      obtain ⟨S, hS⟩ := hV
      rw [← hS]
      infer_instance
    let _ := isFiniteMeasure_variation_of_mem_torusPolyhedralOneChains (P n).property
    rw [hW', vectorMeasureOneFormEval_sub]
    exact hFill n ω
  · have hSmall : E.toVectorMeasure.variation.real univ < ε / 2 := by
      rw [hE']
      exact hNear
    have hUSmall : ‖(u n).val‖ < ε / 2 := hn
    linarith only [hSmall, hUSmall]

end MinMax.FlatTorus
