import MinMax.FlatTorus.TorusDisjointSegmentMass

/-! # Mass of signed segments with length-null overlap -/

namespace MinMax.FlatTorus

open Filter MeasureTheory Set
open scoped ENNReal

variable {basis : LatticeBasis}

/-- The mass of a weighted segment family with length-null overlaps is
the sum of its lengths weighted by the absolute multiplicities. -/
theorem variation_real_sum_weighted_aeDisjoint_shortTorusSegments
    (s : Finset (ShortTorusSegment basis)) (k : ShortTorusSegment basis → ℤ)
    (h : (s : Set (ShortTorusSegment basis)).Pairwise fun P Q =>
      AEDisjoint (μH[1] : Measure (Torus basis)) P.carrier Q.carrier) :
    (∑ P ∈ s, k P • P.vectorMeasure).variation.real univ =
      ∑ P ∈ s, |(k P : ℝ)| * P.vectorMeasure.variation.real univ := by
  classical
  let μ : Measure (Torus basis) := μH[1]
  let ν := shortTorusSegmentCarrierMeasure s
  let C : Set (Torus basis) := ⋃ P ∈ s, P.carrier
  let D := shortTorusSegmentDensity s k
  let w (P : ShortTorusSegment basis) (q : Torus basis) : ℝ≥0∞ :=
    P.carrier.indicator (fun _ => ((k P).natAbs : ℝ≥0∞)) q
  have hAvoid : ∀ᵐ q ∂ν, ∀ P Q : s, P.val ≠ Q.val → q ∉ P.val.carrier ∩ Q.val.carrier := by
    refine ae_all_iff.mpr fun P => ae_all_iff.mpr fun Q => ?_
    by_cases hPQ : P.val = Q.val
    · exact ae_of_all _ fun _ hne => (hne hPQ).elim
    · have hμ : ∀ᵐ q ∂μ, q ∉ P.val.carrier ∩ Q.val.carrier :=
        ae_iff.mpr (by simpa only [not_not, Set.ofPred_mem_eq] using (h P.property Q.property hPQ).eq)
      filter_upwards [ae_restrict_of_ae (s := C) hμ] with q hq _ using hq
  have hC : ∀ᵐ q ∂ν, q ∈ C := ae_restrict_mem (measurableSet_shortTorusSegmentCarrierUnion s)
  have hAE : (fun q => ‖D q‖ₑ) =ᵐ[ν] (fun q => ∑ P ∈ s, w P q) := by
    filter_upwards [hC, hAvoid] with q hq hqAvoid
    obtain ⟨P, hP, hqP⟩ := mem_iUnion₂.mp hq
    have hNone (Q : ShortTorusSegment basis) (hQ : Q ∈ s) (hne : Q ≠ P) : q ∉ Q.carrier :=
      fun hqQ => hqAvoid ⟨P, hP⟩ ⟨Q, hQ⟩ hne.symm ⟨hqP, hqQ⟩
    have hD : D q = (k P : ℝ) • P.tangent := by
      unfold D shortTorusSegmentDensity
      rw [Finset.sum_eq_single P]
      · rw [indicator_of_mem hqP]
      · exact fun Q hQ hne => by rw [indicator_of_notMem (hNone Q hQ hne), smul_zero]
      · exact fun h => (h hP).elim
    have hSum : (∑ Q ∈ s, w Q q) = (k P).natAbs := by
      rw [Finset.sum_eq_single P]
      · exact indicator_of_mem hqP _
      · exact fun Q hQ hne => indicator_of_notMem (hNone Q hQ hne) _
      · exact fun h => (h hP).elim
    rw [hD, hSum, ← ofReal_norm, norm_smul, P.norm_tangent, mul_one, Real.norm_eq_abs,
      ← Int.cast_abs, ← Int.natCast_natAbs, Int.cast_natCast, ENNReal.ofReal_natCast]
  have hW (P : ShortTorusSegment basis) (hP : P ∈ s) :
      (∫⁻ q, w P q ∂ν) = ((k P).natAbs : ℝ≥0∞) * P.vectorMeasure.variation univ := by
    have hSub : P.carrier ⊆ C := fun _ hq => mem_iUnion₂.mpr ⟨P, hP, hq⟩
    rw [show (fun q => w P q) = P.carrier.indicator (fun _ => ((k P).natAbs : ℝ≥0∞)) from rfl,
      lintegral_indicator P.measurableSet_carrier, lintegral_const, Measure.restrict_apply_univ,
      show ν = μ.restrict C from rfl, Measure.restrict_apply P.measurableSet_carrier, inter_eq_left.mpr hSub,
      ShortTorusSegment.vectorMeasure, variation_torusSegmentVectorMeasure_of_length_lt_systole _ _ P.start_ne_finish P.short,
      Measure.restrict_apply_univ]
    rfl
  have hFin (P : ShortTorusSegment basis) : P.vectorMeasure.variation univ ≠ ∞ := by
    change (torusSegmentVectorMeasure basis P.start P.finish).variation univ ≠ ∞
    exact measure_ne_top _ _
  rw [← withDensityᵥ_shortTorusSegmentDensity s k, Measure.variation_withDensityᵥ (integrable_shortTorusSegmentDensity s k),
    measureReal_def, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ, lintegral_congr_ae hAE,
    lintegral_finsetSum s (fun P _ => measurable_const.indicator P.measurableSet_carrier),
    ENNReal.toReal_sum (fun P hP => by
      rw [hW P hP]
      exact ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) (hFin P))]
  apply Finset.sum_congr rfl
  intro P hP
  rw [hW P hP, ENNReal.toReal_mul, ENNReal.toReal_natCast, ← Int.cast_natCast, Int.natCast_natAbs, Int.cast_abs]
  rfl

end MinMax.FlatTorus
