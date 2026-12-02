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

/-- The variation of a sum of oriented short segments with length-null
overlaps is Hausdorff length on their union. -/
theorem variation_sum_aeDisjoint_shortTorusSegments (s : Finset (ShortTorusSegment basis))
    (h : (s : Set (ShortTorusSegment basis)).Pairwise fun P Q =>
      AEDisjoint (μH[1] : Measure (Torus basis)) P.carrier Q.carrier) :
    (∑ P ∈ s, P.vectorMeasure).variation = shortTorusSegmentCarrierMeasure s := by
  classical
  let ν := shortTorusSegmentCarrierMeasure s
  let C : Set (Torus basis) := ⋃ P ∈ s, P.carrier
  let D := shortTorusSegmentDensity s (fun _ => 1)
  have hD : ν.withDensityᵥ D = ∑ P ∈ s, P.vectorMeasure := by
    simpa only [D, ν, one_zsmul] using withDensityᵥ_shortTorusSegmentDensity s (fun _ => 1)
  have hAE : (fun q => ‖D q‖ₑ) =ᵐ[ν] (1 : Torus basis → ℝ≥0∞) := by
    have hC : ∀ᵐ q ∂ν, q ∈ C := ae_restrict_mem (measurableSet_shortTorusSegmentCarrierUnion s)
    have hAvoid : ∀ᵐ q ∂ν, ∀ P Q : s, P.val ≠ Q.val → q ∉ P.val.carrier ∩ Q.val.carrier := by
      refine ae_all_iff.mpr fun P => ae_all_iff.mpr fun Q => ?_
      by_cases hPQ : P.val = Q.val
      · exact ae_of_all _ fun _ hne => (hne hPQ).elim
      · have hμ : ∀ᵐ q ∂(μH[1] : Measure (Torus basis)), q ∉ P.val.carrier ∩ Q.val.carrier :=
          ae_iff.mpr (by simpa only [not_not, Set.ofPred_mem_eq] using (h P.property Q.property hPQ).eq)
        filter_upwards [ae_restrict_of_ae (s := C) hμ] with q hq _ using hq
    filter_upwards [hC, hAvoid] with q hq hqAvoid
    obtain ⟨P, hPx⟩ := mem_iUnion.mp hq
    obtain ⟨hIn, hx⟩ := mem_iUnion.mp hPx
    have hTerm : D q = P.tangent := by
      unfold D shortTorusSegmentDensity
      rw [Finset.sum_eq_single P]
      · rw [indicator_of_mem hx, Int.cast_one, one_smul]
      · intro Q hQ hQP
        have hqQ : q ∉ Q.carrier := fun he => hqAvoid ⟨P, hIn⟩ ⟨Q, hQ⟩ hQP.symm ⟨hx, he⟩
        rw [indicator_of_notMem hqQ, smul_zero]
      · exact fun hn => (hn hIn).elim
    have hN : ‖P.tangent‖₊ = 1 := NNReal.eq P.norm_tangent
    rw [hTerm]
    change (‖P.tangent‖₊ : ℝ≥0∞) = 1
    rw [hN, ENNReal.coe_one]
  rw [← hD, Measure.variation_withDensityᵥ (integrable_shortTorusSegmentDensity s _),
    withDensity_congr_ae hAE, withDensity_one]

/-- The variation of disjoint short segments is Hausdorff length on their union. -/
theorem variation_sum_disjoint_shortTorusSegments (s : Finset (ShortTorusSegment basis))
    (h : (s : Set (ShortTorusSegment basis)).PairwiseDisjoint ShortTorusSegment.carrier) :
    (∑ P ∈ s, P.vectorMeasure).variation = shortTorusSegmentCarrierMeasure s :=
  variation_sum_aeDisjoint_shortTorusSegments s h.aedisjoint

end MinMax.FlatTorus
