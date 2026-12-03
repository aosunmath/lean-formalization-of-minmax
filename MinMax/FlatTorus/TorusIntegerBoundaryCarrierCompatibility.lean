import MinMax.FlatTorus.CountableCarrierDensity
import MinMax.FlatTorus.IndicatorBoundaryCarrier
import MinMax.FlatTorus.TorusIntegerDensityBoundaryParity
import MinMax.FlatTorus.TorusLoopFamilyCarrierCompatibility
import MinMax.FlatTorus.TorusRectifiableMultiplicity

/-! # Integer multiplicity of a rectifiable torus boundary -/

namespace MinMax.FlatTorus

open Filter Function MeasureTheory Set
open scoped ENNReal

variable {basis : LatticeBasis}

private theorem hasTorusRectifiableCarrierClass_oddMultiplicity_of_areaIntegerDensityBoundary_of_finite_length
    (u : Lp ℝ 1 (latticeArea basis)) (hu : ∀ᵐ q ∂latticeArea basis, ∃ k : ℤ, u q = k)
    (U : VectorMeasure (Torus basis) Plane) [IsFiniteMeasure U.variation]
    (hU : ∀ ω : SmoothTorusOneForm basis, areaDensityBoundary ω.val ω.property u =
      vectorMeasureOneFormEval U ω.val) {S : Set (Torus basis)} {m : Torus basis → ℤ}
    (hS : MeasurableSet S) (hL : (μH[1] : Measure (Torus basis)) S < ∞) (hm : Measurable m)
    (hVar : U.variation = ((μH[1] : Measure (Torus basis)).restrict S).withDensity
      (fun q => ((m q).natAbs : ℝ≥0∞))) :
    HasTorusRectifiableCarrierClass (oddMultiplicityCarrier S m)
      (torusIndicatorBoundaryInAmbientCompletion basis (IndicatorFilling.project _ (densityParityFilling u hu))) := by
  let μ := (μH[1] : Measure (Torus basis))
  obtain ⟨D, hZero, _, hP, hD, hMass⟩ :=
    exists_mass_additive_simpleLoopFamily_and_densityParity_of_areaIntegerDensityBoundary u hu U hU
  let R (j : D.Index) := range (D.loop j)
  let C := ⋃ j, R j
  let B := C ∪ S
  let ν := μ.restrict B
  let w (q : Torus basis) : ℝ≥0∞ := (m q).natAbs
  have hW : Measurable w := (measurable_of_countable (fun k : ℤ => (k.natAbs : ℝ≥0∞))).comp hm
  have hR (j : D.Index) : MeasurableSet (R j) := (isCompact_range (D.loop j).continuous).isClosed.measurableSet
  obtain ⟨hC, hCL, hSum, _⟩ := D.variation_carrier_data hD hMass
  have hB : MeasurableSet B := hC.union hS
  let _ : IsFiniteMeasure ν := ⟨by
    rw [Measure.restrict_apply_univ]
    exact (measure_union_le C S).trans_lt (ENNReal.add_lt_top.mpr ⟨hCL, hL⟩)⟩
  have hRsum : (∑' j, μ (R j)) < ∞ := by
    rw [← show U.variation univ = ∑' j, μ (R j) by
      rw [hSum, Measure.sum_apply _ MeasurableSet.univ]
      simp only [Measure.restrict_apply_univ]
      rfl]
    exact measure_lt_top _ _
  have hDensity : ν.withDensity (carrierMultiplicity R) = ν.withDensity (S.indicator w) := by
    rw [← sum_restrict_eq_withDensity_carrierMultiplicity ν hR, withDensity_indicator hS]
    have hRes (j : D.Index) : ν.restrict (R j) = μ.restrict (R j) := by
      rw [Measure.restrict_restrict (hR j), inter_eq_left.mpr ((subset_iUnion R j).trans subset_union_left)]
    rw [show ν.restrict S = μ.restrict S by
      rw [Measure.restrict_restrict hS, inter_eq_left.mpr subset_union_right], ← hVar, hSum]
    simp only [hRes]
    rfl
  have hWeights := (withDensity_eq_iff_of_sigmaFinite (measurable_carrierMultiplicity hR).aemeasurable
    (hW.indicator hS).aemeasurable).mp hDensity
  obtain ⟨P, _, hPC, _, hClass, _, hOdd⟩ := D.exists_rectifiableCarrierClass_ambientLoopSum
  have hEqOn : ∀ᵐ q ∂ν, q ∈ P ↔ q ∈ oddMultiplicityCarrier S m := by
    filter_upwards [hWeights, ae_restrict_of_ae (ae_finite_carrierIndices μ hR hRsum)] with q hWeight hFinite
    have hCard : carrierMultiplicity R q = ((carrierIndices R q).ncard : ℝ≥0∞) := by
      rw [carrierMultiplicity_eq_card R q hFinite, ncard_eq_toFinset_card _ hFinite]
    have hOdd' : q ∈ P ↔ Odd (carrierIndices R q).ncard := hOdd q hFinite
    rw [hCard] at hWeight
    by_cases hq : q ∈ S
    · rw [indicator_of_mem hq] at hWeight
      have hNat : (carrierIndices R q).ncard = (m q).natAbs := by
        change ((carrierIndices R q).ncard : ℝ≥0∞) = ((m q).natAbs : ℝ≥0∞) at hWeight
        exact_mod_cast hWeight
      simpa only [oddMultiplicityCarrier, mem_ofPred_eq, hq, true_and, hNat, Int.natAbs_odd] using hOdd'
    · rw [indicator_of_notMem hq] at hWeight
      have hZero : (carrierIndices R q).ncard = 0 := by exact_mod_cast hWeight
      simpa [oddMultiplicityCarrier, hq, hZero] using hOdd'
  have hEq : P =ᵐ[μ] oddMultiplicityCarrier S m := by
    rw [ae_restrict_iff' hB] at hEqOn
    filter_upwards [hEqOn] with q hEqOn
    apply propext
    by_cases hq : q ∈ B
    · exact hEqOn hq
    · exact iff_of_false (fun hp => hq (Or.inl (hPC hp))) (fun hp => hq (Or.inr hp.1))
  have hZ := D.ambientLoopSum_eq_indicatorBoundary_of_parity U hD 0
    (by simpa only [Submodule.coe_zero, zero_add] using hZero) _ hP
  exact hZ ▸ hClass.of_ae_eq (measurableSet_oddMultiplicityCarrier hS hm) hEq

/-- For an integer-valued torus filling with a finite vector-measure boundary,
any presentation of the boundary variation by an integer multiplicity gives
the same ambient boundary as taking the parity of the filling. -/
theorem hasTorusRectifiableCarrierClass_oddMultiplicity_of_areaIntegerDensityBoundary
    (u : Lp ℝ 1 (latticeArea basis)) (hu : ∀ᵐ q ∂latticeArea basis, ∃ k : ℤ, u q = k)
    (U : VectorMeasure (Torus basis) Plane) [IsFiniteMeasure U.variation]
    (hU : ∀ ω : SmoothTorusOneForm basis, areaDensityBoundary ω.val ω.property u =
      vectorMeasureOneFormEval U ω.val) {S : Set (Torus basis)} {m : Torus basis → ℤ}
    (hS : MeasurableSet S) (hm : Measurable m)
    (hVar : U.variation = ((μH[1] : Measure (Torus basis)).restrict S).withDensity
      (fun q => ((m q).natAbs : ℝ≥0∞))) :
    HasTorusRectifiableCarrierClass (oddMultiplicityCarrier S m)
      (torusIndicatorBoundaryInAmbientCompletion basis (IndicatorFilling.project _ (densityParityFilling u hu))) := by
  let μ := (μH[1] : Measure (Torus basis))
  let w (q : Torus basis) : ℝ≥0∞ := (m q).natAbs
  let T := S ∩ {q | m q ≠ 0}
  have hT : MeasurableSet T := hS.inter ((measurableSet_singleton (0 : ℤ)).preimage hm).compl
  have hRestr : U.variation = (μ.restrict T).withDensity w := by
    rw [hVar, ← withDensity_indicator hS, ← withDensity_indicator hT]
    congr 1
    funext q
    by_cases hq : q ∈ S
    · by_cases h0 : m q = 0 <;> simp [T, hq, w, h0]
    · have hqT : q ∉ T := fun h => hq h.1
      rw [indicator_of_notMem hq, indicator_of_notMem hqT]
  have hWeight : (fun _ : Torus basis => (1 : ℝ≥0∞)) ≤ᵐ[μ.restrict T] w := by
    filter_upwards [ae_restrict_mem hT] with q hq
    have hn : 1 ≤ (m q).natAbs := by
      apply Nat.one_le_iff_ne_zero.mpr
      exact fun h => hq.2 (Int.natAbs_eq_zero.mp h)
    change (1 : ℝ≥0∞) ≤ ((m q).natAbs : ℝ≥0∞)
    exact_mod_cast hn
  have hLen : μ T < ∞ := by
    have hLe := lintegral_mono_ae hWeight
    rw [lintegral_const, one_mul, Measure.restrict_apply_univ] at hLe
    have hMass : U.variation univ = ∫⁻ q, w q ∂(μ.restrict T) := by
      rw [hRestr, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
    exact (hLe.trans_eq hMass.symm).trans_lt (measure_lt_top _ _)
  have he : oddMultiplicityCarrier T m = oddMultiplicityCarrier S m := by
    ext q
    simp only [oddMultiplicityCarrier, T, mem_ofPred_eq, mem_inter_iff]
    exact ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, fun h0 => by simp [h0] at h⟩, h.2⟩⟩
  rw [← he]
  exact hasTorusRectifiableCarrierClass_oddMultiplicity_of_areaIntegerDensityBoundary_of_finite_length
    u hu U hU hT hLen hm hRestr

end MinMax.FlatTorus
