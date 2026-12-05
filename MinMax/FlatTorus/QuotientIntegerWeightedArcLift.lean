import MinMax.FlatTorus.MetricCurrentIntegerWeightedArc
import MinMax.FlatTorus.QuotientIntrinsicArcCurrentAssembly

/-! # Lifting a regular quotient arc with an integrable integer weight -/

namespace MinMax.FlatTorus.AffineTorusAction

open Filter Function MeasureTheory Set unitInterval
open MinMax.MetricCurrent
open scoped ENNReal NNReal

variable {G : Type*} [Group G] [Finite G] {basis : LatticeBasis} (A : AffineTorusAction G basis)

/-- A regular embedded quotient arc with an arbitrary integrable integer
weight lifts to an integer-rectifiable torus current, with action equality
on every test pair and variation bounded by the weighted parameter mass
times the Lipschitz bound. -/
theorem exists_rectifiable_lift_integer_weighted_regular_arc :
    letI := A.torusMulAction
    letI := A.orbitMetric
    ∀ (γ : C(I, TorusOrbit G basis)) (K : ℝ≥0) (hγ : LipschitzWith K γ),
    Injective γ → (∀ t ∈ Ioo (0 : I) 1, γ t ∈ A.regularOrbitLocus) →
    ∀ (w : ℝ → ℝ) (hw : Integrable w (volume.restrict (Ioc (0 : ℝ) 1))),
    Measurable w →
    (∀ᵐ t ∂volume.restrict (Ioc (0 : ℝ) 1), ∃ k : ℤ, w t = k) →
    ∃ R : TorusIntegerRectifiableOne basis,
      R.carrier ⊆ (torusOrbitProjection G basis) ⁻¹' (γ '' {t : I | w t ≠ 0}) ∧
      (∀ q ∈ R.carrier, R.multiplicity q ≠ 0) ∧
      R.toVectorMeasure.variation univ =
        (∑' k : ℤ, ‖(k : ℝ)‖ₑ * (μH[1] : Measure (TorusOrbit G basis))
          (γ '' {t : I | w t = k ∧ (t : ℝ) ∈ Ioc 0 1})) ∧
      R.toVectorMeasure.variation univ ≤
        (K : ℝ≥0∞) * ∫⁻ t in Ioc (0 : ℝ) 1, ‖w t‖ₑ ∧
      (A.quotientRectifiableMetricOneCurrent R).action =
        (weightedArcMetricOneCurrent γ hγ w hw).action := by
  classical
  let _ := A.torusMulAction
  let _ := A.orbitMetric
  intro γ K hγ hInj hRegular w hw hMeas hInt
  let μ := (volume : Measure ℝ).restrict (Ioc (0 : ℝ) 1)
  let k : ℕ ≃ ℤ := Equiv.intEquivNat.symm
  let D (n : ℕ) : Set ℝ := {t | w t = (k n : ℝ)}
  have hD (n : ℕ) : MeasurableSet (D n) :=
    (measurableSet_singleton (k n : ℝ)).preimage hMeas
  have hDDis : Pairwise (Disjoint on D) := by
    intro m n hmn
    exact disjoint_left.mpr fun t hm hn =>
      hmn (k.injective (Int.cast_injective (α := ℝ) (hm.symm.trans hn)))
  let S (n : ℕ) : Set I := if k n = 0 then ∅ else Subtype.val ⁻¹' (D n ∩ Ioc (0 : ℝ) 1)
  have hS (n : ℕ) : MeasurableSet (S n) := by
    dsimp only [S]
    split
    · exact MeasurableSet.empty
    · exact ((hD n).inter measurableSet_Ioc).preimage measurable_subtype_coe
  have hSIn (n : ℕ) : S n ⊆ Subtype.val ⁻¹' D n := by
    intro t ht
    by_cases h : k n = 0
    · simp [S, h] at ht
    · exact (by simpa only [S, h, ite_false, mem_preimage, mem_inter_iff] using ht :
        (t : ℝ) ∈ D n ∧ (t : ℝ) ∈ Ioc 0 1).1
  have hImageDis : Pairwise (Disjoint on fun n => γ '' S n) := by
    intro m n hmn
    apply disjoint_left.mpr
    rintro _ ⟨t, ht, rfl⟩ ⟨s, hs, hst⟩
    have hEq := hInj hst
    exact disjoint_left.mp (hDDis hmn) (hSIn m ht) (hSIn n (hEq ▸ hs))
  choose U hCarrier hNZ hLength hAction using fun n =>
    A.exists_rectifiable_lift_borel_subarc γ K hγ hInj hRegular (S n) (hS n)
  choose V hVCarrier hVMult hVMass hVA using fun n => (U n).exists_integerMultiple (k n)
  have hOver (n : ℕ) : (V n).carrier ⊆ (torusOrbitProjection G basis) ⁻¹' (γ '' S n) :=
    hVCarrier n ▸ hCarrier n
  have hVDis : Pairwise (Disjoint on fun n => (V n).carrier) := by
    intro m n hmn
    exact ((hImageDis hmn).preimage (torusOrbitProjection G basis)).mono (hOver m) (hOver n)
  have hVNZ (n : ℕ) (q : Torus basis) (hq : q ∈ (V n).carrier) : (V n).multiplicity q ≠ 0 := by
    rw [hVMult n]
    have hn : k n ≠ 0 := by
      intro h
      have hImpossible := hOver n hq
      simp [S, h] at hImpossible
    exact mul_ne_zero hn (hNZ n q (hVCarrier n ▸ hq))
  have hSub (n : ℕ) : (Subtype.val '' S n) ⊆ D n ∩ Ioc (0 : ℝ) 1 := by
    rintro _ ⟨t, ht, rfl⟩
    by_cases hk : k n = 0
    · simp [S, hk] at ht
    · simpa only [S, hk, ite_false, mem_preimage] using ht
  have hBound (n : ℕ) : (V n).toVectorMeasure.variation univ ≤
      (K : ℝ≥0∞) * (‖(k n : ℝ)‖ₑ * μ (D n)) := by
    rw [hVMass n, hLength n, mul_left_comm]
    gcongr
    have hImage : extendUnitIntervalCurve γ '' (Subtype.val '' S n) = γ '' S n := by
      rw [← image_comp, show extendUnitIntervalCurve γ ∘ (Subtype.val : I → ℝ) = γ by
        funext t
        exact congrArg γ (projIcc_of_mem zero_le_one t.property)]
    have h := (lipschitzWith_extendUnitIntervalCurve γ hγ).hausdorffMeasure_image_le
      (d := 1) zero_le_one (Subtype.val '' S n)
    rw [ENNReal.rpow_one, hausdorffMeasure_real] at h
    have h' : (μH[1] : Measure (TorusOrbit G basis)) (γ '' S n) ≤
        (K : ℝ≥0∞) * volume (Subtype.val '' S n) := hImage ▸ h
    have hVolume : volume (Subtype.val '' S n) ≤ μ (D n) := by
      rw [show μ (D n) = volume (D n ∩ Ioc (0 : ℝ) 1) from Measure.restrict_apply (hD n)]
      exact measure_mono (hSub n)
    exact h'.trans (mul_le_mul_of_nonneg_left hVolume (by positivity))
  have hEnorm (n : ℕ) : (∫⁻ t in D n, ‖w t‖ₑ ∂μ) = ‖(k n : ℝ)‖ₑ * μ (D n) := by
    rw [← Measure.restrict_apply_univ, ← lintegral_const]
    apply lintegral_congr_ae
    filter_upwards [ae_restrict_mem (μ := μ) (hD n)] with t ht
    change w t = (k n : ℝ) at ht
    rw [ht]
  have hMassBound : (∑' n, (V n).toVectorMeasure.variation univ) ≤
      (K : ℝ≥0∞) * ∫⁻ t, ‖w t‖ₑ ∂μ := by
    calc
      _ ≤ ∑' n, (K : ℝ≥0∞) * (‖(k n : ℝ)‖ₑ * μ (D n)) := ENNReal.tsum_le_tsum hBound
      _ = (K : ℝ≥0∞) * ∫⁻ t in ⋃ n, D n, ‖w t‖ₑ ∂μ := by
        rw [lintegral_iUnion hD hDDis, tsum_congr hEnorm, ENNReal.tsum_mul_left]
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (lintegral_mono' Measure.restrict_le_self le_rfl) (by positivity)
  have hMassFin : (∑' n, (V n).toVectorMeasure.variation univ) < ∞ :=
    hMassBound.trans_lt (ENNReal.mul_lt_top ENNReal.coe_lt_top
      (hasFiniteIntegral_iff_enorm.mp hw.2))
  obtain ⟨R, hR, hMass, hSum⟩ := A.exists_quotient_rectifiable_disjoint_assembly V hVDis hVNZ hMassFin
  obtain ⟨R', hR'Sub, hR'NZ, hR'Vector⟩ :=
    R.exists_with_nonzero_multiplicity_on R.carrier R.measurableSet_carrier
      R.toVectorMeasure_restrict_carrier
  have hR'Action := R.metricOneCurrent_action_unique R'.metricOneCurrent
    (hR'Vector ▸ R'.metricOneCurrent_represents)
  have hVariation := (congrArg (fun U : VectorMeasure (Torus basis) Plane => U.variation univ)
    hR'Vector).trans hMass
  refine ⟨R', hR'Sub.trans ?_, hR'NZ, ?_, hVariation.trans_le hMassBound, ?_⟩
  · rw [hR]
    refine iUnion_subset fun n => (hOver n).trans (preimage_mono (image_mono ?_))
    intro t ht
    have he : w t = (k n : ℝ) := hSIn n ht
    have hk : k n ≠ 0 := by
      intro hn
      simp [S, hn] at ht
    rw [show t ∈ {t : I | w t ≠ 0} ↔ w t ≠ 0 from Iff.rfl, he]
    exact_mod_cast hk
  · let L (j : ℤ) := ‖(j : ℝ)‖ₑ * (μH[1] : Measure (TorusOrbit G basis))
        (γ '' {t : I | w t = j ∧ (t : ℝ) ∈ Ioc 0 1})
    change R'.toVectorMeasure.variation univ = ∑' j, L j
    have hL (n : ℕ) : (V n).toVectorMeasure.variation univ = L (k n) := by
      rw [hVMass n, hLength n]
      by_cases hn : k n = 0
      · simp [L, hn]
      · have hSet : S n = {t : I | w t = k n ∧ (t : ℝ) ∈ Ioc 0 1} :=
          ite_eq_right hn
        rw [hSet]
    rw [hVariation, tsum_congr hL, k.tsum_eq L]
  · funext f π
    change R'.metricOneCurrent.action
      (f.comp _ A.lipschitzWith_orbitProjection) (π.comp _ A.lipschitzWith_orbitProjection) = _
    rw [hR'Action]
    have hLevels := (Equiv.intEquivNat.symm.hasSum_iff).mpr
      (weightedArcMetricOneCurrent_hasSum_integerLevel_actions γ hγ w hw hMeas hInt f π)
    apply (hSum f π).unique
    apply hLevels.congr_fun
    intro n
    let q := torusOrbitProjection G basis
    let hq := A.lipschitzWith_orbitProjection
    change (V n).metricOneCurrent.action (f.comp q hq) (π.comp q hq) = _
    rw [hVA n]
    simp only [Pi.smul_apply, zsmul_eq_mul]
    change (k n : ℝ) * (A.quotientRectifiableMetricOneCurrent (U n)).action f π = _
    rw [hAction n]
    by_cases hk : k n = 0
    · change (k n : ℝ) * _ = (k n : ℝ) * _
      simp only [hk, Int.cast_zero, zero_mul]
    · congr 1
      change (restrictedArcMetricOneCurrent γ hγ (Subtype.val '' S n)
        (unitInterval.measurableEmbedding_coe.measurableSet_image' (hS n))).action f π =
        (restrictedArcMetricOneCurrent γ hγ (D n) (hD n)).action f π
      have hImage : Subtype.val '' S n = D n ∩ Ioc (0 : ℝ) 1 := by
        rw [show S n = Subtype.val ⁻¹' (D n ∩ Ioc (0 : ℝ) 1) from ite_eq_right hk]
        ext t
        constructor
        · rintro ⟨u, hu, rfl⟩
          exact hu
        · intro ht
          exact ⟨⟨t, Ioc_subset_Icc_self ht.2⟩, ht, rfl⟩
      have hBoth : Ioc (0 : ℝ) 1 ∩ (Subtype.val '' S n) = Ioc (0 : ℝ) 1 ∩ D n := by
        rw [hImage]
        ext t
        simp only [mem_inter_iff]
        tauto
      rw [restrictedArcMetricOneCurrent_action, restrictedArcMetricOneCurrent_action, hBoth]

end MinMax.FlatTorus.AffineTorusAction
