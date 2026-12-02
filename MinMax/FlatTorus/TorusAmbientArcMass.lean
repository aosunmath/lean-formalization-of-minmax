import MinMax.FlatTorus.TorusArcGeneratedAmbient
import MinMax.FlatTorus.TorusAmbientMassComparison

/-! # Relaxed ambient mass bounds for Lipschitz arcs -/

namespace MinMax.FlatTorus

open Filter MeasureTheory Metric Set Topology UniformSpace
open scoped ENNReal NNReal

variable {basis : LatticeBasis}

/-- The variation of a projected segment is at most the length of its plane lift. -/
theorem variation_torusSegmentVectorMeasure_univ_le_edist (a b : Plane) :
    (torusSegmentVectorMeasure basis a b).variation univ ≤ edist a b := by
  let γ := torusSegmentPath basis a b
  let F := liftTorusPath basis a γ rfl
  have hF := lipschitzWith_liftTorusPath basis a γ rfl (lipschitzWith_torusSegmentPath a b)
  let π : Plane → Torus basis := fun x => x
  change (torusPathVectorMeasure a γ rfl).variation univ ≤ _
  rw [← map_planePathVectorMeasure_liftTorusPath]
  calc
    _ ≤ ((planePathVectorMeasure F).variation.map π) univ := VectorMeasure.variation_map_le univ
    _ = (planePathVectorMeasure F).variation univ := by
      rw [Measure.map_apply (show Measurable π from QuotientAddGroup.continuous_mk.measurable)
        MeasurableSet.univ, preimage_univ]
    _ ≤ eVariationOn F univ := variation_planePathVectorMeasure_univ_le_length hF
    _ ≤ edist a b := by
      rw [← eVariationOn_pathExtension, edist_comm a b, edist_dist, dist_eq_norm, ofReal_norm]
      change eVariationOn (pathExtension F) (Icc 0 1) ≤ (‖b - a‖₊ : ℝ≥0∞)
      simpa only [sub_zero, ENNReal.ofReal_one, mul_one] using
        eVariationOn_Icc_le_of_lipschitz (lipschitzWith_pathExtension hF) 0 1

/-- A projected straight segment has constant direction, so its mass is
the length of its plane lift even when it visits a point more than once. -/
theorem variation_torusSegmentVectorMeasure_univ (a b : Plane) :
    (torusSegmentVectorMeasure basis a b).variation univ = ENNReal.ofReal ‖b - a‖ := by
  apply le_antisymm
  · simpa only [edist_comm a b, edist_dist, dist_eq_norm] using
      (variation_torusSegmentVectorMeasure_univ_le_edist (basis := basis) a b)
  · have h := (torusSegmentVectorMeasure basis a b).enorm_measure_le_variation univ
    rwa [torusSegmentVectorMeasure_univ, ← ofReal_norm] at h

/-- An inscribed polygonal arc has mass at most the length of the arc. -/
theorem variation_torusDyadicArcChain_univ_le_length (x : Plane)
    {a b : Torus basis} (γ : Path a b) (hx : (x : Torus basis) = a) (n : ℕ) :
    (torusDyadicArcChain x γ hx n).val.variation univ ≤ eVariationOn γ univ := by
  unfold torusDyadicArcChain
  change ((torusPolyhedralOneChains basis).subtype (∑ j ∈ Finset.range (2 ^ n), _)).variation univ ≤ _
  rw [map_sum (torusPolyhedralOneChains basis).subtype]
  refine (VectorMeasure.variation_finsetSum_le _ _ univ).trans ?_
  rw [Measure.finsetSum_apply]
  exact (Finset.sum_le_sum (fun i _ => variation_torusSegmentVectorMeasure_univ_le_edist _ _)).trans
    (sum_edist_dyadicArcVertex_le_length x γ hx n)

/-- The relaxed mass of a Lipschitz arc in the ambient mod-two completion
is bounded by its length. -/
theorem hasTorusAmbientMassBound_torusArcGeneratedInAmbientCompletion_arc (x : Plane)
    {a b : Torus basis} (γ : Path a b) (hx : (x : Torus basis) = a) {K : ℝ≥0} (hγ : LipschitzWith K γ)
    (hU : ArcGeneratedMeasure (univ : Set (Torus basis)) (torusPathVectorMeasure x γ hx)) :
    HasTorusAmbientMassBound (torusArcGeneratedInAmbientCompletion basis ⟨_, hU⟩)
      (eVariationOn γ univ).toReal := by
  let _ := torusAmbientPolyhedralFlatGroup basis
  obtain ⟨y, hy, _⟩ := exists_torusDyadicArcChain_ambientLimit x γ hx hγ
  choose u hInt hBound hTrace using fun n => exists_integral_torus_filling_of_arc_sub_dyadicPolygon x γ hx hγ n
  have h : HasTorusAmbientArcApproximation (torusPathVectorMeasure x γ hx) y :=
    ⟨torusDyadicArcChain x γ hx, u, hy, squeeze_zero_norm hBound (tendsto_dyadicArcFillingBound_zero K), hInt, hTrace⟩
  rw [(hasTorusAmbientArcApproximation_torusArcGeneratedInAmbientCompletion ⟨_, hU⟩).unique h]
  have hFinite : eVariationOn γ univ ≠ ∞ := by
    have hF := lipschitzWith_liftTorusPath basis x γ hx hγ
    rw [← eVariationOn_liftTorusPath basis x γ hx, ← ofReal_integral_planePathVelocity_norm_eq_length hF]
    exact ENNReal.ofReal_ne_top
  intro ε hε
  obtain ⟨n, hn⟩ := ((Metric.tendsto_nhds.mp hy) ε hε).exists
  exact ⟨torusDyadicArcChain x γ hx n, hn,
    (ENNReal.toReal_mono hFinite (variation_torusDyadicArcChain_univ_le_length x γ hx n)).trans_lt
      (lt_add_of_pos_right _ hε)⟩

end MinMax.FlatTorus
