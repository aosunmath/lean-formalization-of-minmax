import MinMax.FlatTorus.TorusPolyhedralAmbientMass

/-! # Hausdorff mass of disjoint polyhedral segments -/

namespace MinMax.FlatTorus

open Filter MeasureTheory Set
open scoped ENNReal

variable {basis : LatticeBasis}

theorem measurableSet_shortTorusSegmentCarrierUnion (s : Finset (ShortTorusSegment basis)) :
    MeasurableSet (⋃ P ∈ s, P.carrier) := by
  classical
  have h : (⋃ P ∈ s, P.carrier) = ⋃ P : s, P.val.carrier := by
    ext q
    simp only [mem_iUnion]
    constructor
    · rintro ⟨P, hP, hq⟩
      exact ⟨⟨P, hP⟩, hq⟩
    · rintro ⟨P, hq⟩
      exact ⟨P.val, P.property, hq⟩
  rw [h]
  exact MeasurableSet.iUnion fun P : s => P.val.measurableSet_carrier

/-- The variation of a sum of disjoint oriented short segments is
Hausdorff length on their union. -/
theorem variation_sum_disjoint_shortTorusSegments (s : Finset (ShortTorusSegment basis))
    (h : (s : Set (ShortTorusSegment basis)).PairwiseDisjoint ShortTorusSegment.carrier) :
    (∑ P ∈ s, P.vectorMeasure).variation = shortTorusSegmentCarrierMeasure s := by
  classical
  let ν := shortTorusSegmentCarrierMeasure s
  let C : Set (Torus basis) := ⋃ P ∈ s, P.carrier
  let D := shortTorusSegmentDensity s (fun _ => 1)
  have hD : ν.withDensityᵥ D = ∑ P ∈ s, P.vectorMeasure := by
    simpa only [D, ν, one_zsmul] using withDensityᵥ_shortTorusSegmentDensity s (fun _ => 1)
  have hAE : (fun q => ‖D q‖ₑ) =ᵐ[ν] (1 : Torus basis → ℝ≥0∞) := by
    have hC : ∀ᵐ q ∂ν, q ∈ C := ae_restrict_mem (measurableSet_shortTorusSegmentCarrierUnion s)
    filter_upwards [hC] with q hq
    obtain ⟨P, hPx⟩ := mem_iUnion.mp hq
    obtain ⟨hIn, hx⟩ := mem_iUnion.mp hPx
    have hTerm : D q = P.tangent := by
      unfold D shortTorusSegmentDensity
      rw [Finset.sum_eq_single P]
      · rw [indicator_of_mem hx, Int.cast_one, one_smul]
      · intro Q hQ hQP
        have hqQ : q ∉ Q.carrier := fun he => (disjoint_left.mp (h hIn hQ hQP.symm)) hx he
        rw [indicator_of_notMem hqQ, smul_zero]
      · exact fun hn => (hn hIn).elim
    have hN : ‖P.tangent‖₊ = 1 := NNReal.eq P.norm_tangent
    rw [hTerm]
    change (‖P.tangent‖₊ : ℝ≥0∞) = 1
    rw [hN, ENNReal.coe_one]
  rw [← hD, Measure.variation_withDensityᵥ (integrable_shortTorusSegmentDensity s _),
    withDensity_congr_ae hAE, withDensity_one]

end MinMax.FlatTorus
