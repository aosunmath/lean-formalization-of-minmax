import MinMax.FlatTorus.PlanarLocalDensity
import MinMax.FlatTorus.PlanarArcLengthParametrization
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.MeasureTheory.Measure.Hausdorff

/-!
# Density values on the two sides of a planar Jordan loop

A Lipschitz trace has zero area. A planar filling of the trace therefore
agrees with an integer times the indicator of the bounded component, once
the planar complement is known to have a bounded and an unbounded side.
-/

namespace MinMax.FlatTorus

open Bornology Filter Function MeasureTheory Metric Set Topology
open scoped ENNReal NNReal

/-- A Lipschitz planar trace has zero two-dimensional volume. -/
theorem volume_planarLipschitz_trace {F : ℝ → Plane} {K : ℝ≥0} (hF : LipschitzWith K F) :
    (volume : Measure Plane) (F '' Icc 0 1) = 0 := by
  let T := F '' Icc 0 1
  have hT : IsCompact T := isCompact_Icc.image hF.continuous
  have h₁ : (μH[1] : Measure ℝ) (Icc 0 1) < ∞ := by
    rw [hausdorffMeasure_real]
    exact isCompact_Icc.measure_lt_top
  have h₂ : (μH[2] : Measure ℝ) (Icc 0 1) = 0 :=
    (Measure.hausdorffMeasure_zero_or_top (by norm_num : (1 : ℝ) < 2) (Icc (0 : ℝ) 1)).resolve_right h₁.ne
  have hTrace : (μH[2] : Measure Plane) T = 0 := by
    apply le_antisymm _ bot_le
    change (μH[2] : Measure Plane) (F '' Icc 0 1) ≤ 0
    simpa only [h₂, mul_zero] using hF.hausdorffMeasure_image_le (by norm_num : (0 : ℝ) ≤ 2) (Icc (0 : ℝ) 1)
  have hHaar : Measure.IsAddHaarMeasure (μH[2] : Measure Plane) := by
    have hDim : (Module.finrank ℝ Plane : ℝ) = 2 := by
      exact_mod_cast (show Module.finrank ℝ Plane = 2 from by simp [Plane])
    exact hDim ▸ (inferInstance : Measure.IsAddHaarMeasure (μH[Module.finrank ℝ Plane] : Measure Plane))
  let _ := hHaar
  change (volume : Measure Plane) T = 0
  rw [Measure.measure_isAddInvariant_eq_smul_of_isCompact_closure volume (μH[2] : Measure Plane) hT.closure,
    hTrace, smul_zero]

/-- If the trace complement has two open connected components, the compactly
supported integral filling is an integer times the indicator of its bounded side. -/
theorem exists_int_planarFilling_eq_indicator_of_two_components
    {F v : ℝ → Plane} {K : ℝ≥0} (hF : LipschitzWith K F)
    {V U : Set Plane} (hV : IsOpen V) (hU : IsOpen U)
    (hVC : IsConnected V) (hUC : IsConnected U) (hUUnbounded : ¬ IsBounded U)
    (hDisj : Disjoint V U) (hCover : V ∪ U = (F '' Icc 0 1)ᶜ)
    {u : Plane → ℝ} (hu : Integrable u volume)
    (hInt : ∀ᵐ x ∂(volume : Measure Plane), ∃ k : ℤ, u x = k)
    (c : Plane) (r : ℝ) (hSupp : ∀ᵐ x ∂(volume : Measure Plane), x ∉ closedBall c r → u x = 0)
    (hBoundary : ∀ ω : Plane → Plane →L[ℝ] ℝ, ContDiff ℝ 1 ω →
      (∫ x, u x * planarExteriorDerivativeCoefficient ω x) = ∫ t in (0 : ℝ)..1, ω (F t) (v t)) :
    ∃ k : ℤ, u =ᵐ[volume] V.indicator (fun _ => (k : ℝ)) := by
  let T := F '' Icc 0 1
  have hOff {A : Set Plane} (hA : A ⊆ V ∪ U) : Disjoint A T :=
    disjoint_compl_left.mono_left (hA.trans hCover.subset)
  obtain ⟨a, ha⟩ := exists_ae_eq_const_on_open_off_planarTrace hu hV hVC.isPreconnected
    (hOff subset_union_left) hBoundary
  obtain ⟨b, hb⟩ := exists_ae_eq_const_on_open_off_planarTrace hu hU hUC.isPreconnected
    (hOff subset_union_right) hBoundary
  have hVμ : (volume : Measure Plane).restrict V ≠ 0 := by
    intro hz
    exact (hV.measure_pos volume hVC.nonempty).ne' (by
      simpa [Measure.restrict_apply_univ] using congrArg (fun μ : Measure Plane => μ univ) hz)
  let : NeBot (ae ((volume : Measure Plane).restrict V)) := ae_neBot.mpr hVμ
  obtain ⟨x, hxa, k, hxk⟩ := (ha.and (ae_mono Measure.restrict_le_self hInt)).exists
  have hak : a = (k : ℝ) := hxa.symm.trans hxk
  have hOut : (U ∩ (closedBall c r)ᶜ).Nonempty := by
    by_contra h
    apply hUUnbounded
    apply isBounded_closedBall.subset
    intro z hz
    by_contra hz'
    exact h ⟨z, hz, hz'⟩
  let A := U ∩ (closedBall c r)ᶜ
  have hA : IsOpen A := hU.inter isClosed_closedBall.isOpen_compl
  have hAμ : (volume : Measure Plane).restrict A ≠ 0 := by
    intro hz
    exact (hA.measure_pos volume hOut).ne' (by
      simpa [Measure.restrict_apply_univ] using congrArg (fun μ : Measure Plane => μ univ) hz)
  let : NeBot (ae ((volume : Measure Plane).restrict A)) := ae_neBot.mpr hAμ
  have hbA : ∀ᵐ x ∂(volume : Measure Plane).restrict A, u x = b :=
    ae_mono (Measure.restrict_mono inter_subset_left le_rfl) hb
  have h0A : ∀ᵐ x ∂(volume : Measure Plane).restrict A, u x = 0 := by
    filter_upwards [ae_mono Measure.restrict_le_self hSupp, ae_restrict_mem hA.measurableSet] with z hz hzA
    exact hz hzA.2
  obtain ⟨y, hyb, hy0⟩ := (hbA.and h0A).exists
  have hb0 : b = 0 := hyb.symm.trans hy0
  have hNull : ∀ᵐ z ∂(volume : Measure Plane), z ∉ T := by
    rw [ae_iff]
    simpa only [not_not, ofPred_mem_eq] using volume_planarLipschitz_trace hF
  refine ⟨k, ?_⟩
  filter_upwards [(ae_restrict_iff' hV.measurableSet).mp ha,
    (ae_restrict_iff' hU.measurableSet).mp hb, hNull] with z hzV hzU hzT
  have hz : z ∈ V ∪ U := hCover.symm ▸ hzT
  rcases hz with hz | hz
  · rw [indicator_of_mem hz]
    exact (hzV hz).trans hak
  · rw [indicator_of_notMem ((disjoint_right.mp hDisj) hz)]
    exact (hzU hz).trans hb0

/-- A transverse test of unit boundary action and opposite unit curl
integrals on two off-trace strips forces unit filling multiplicity. -/
theorem planarFilling_multiplicity_eq_one_or_neg_one_of_crossing
    {F v : ℝ → Plane} {V U A B : Set Plane}
    (hV : IsOpen V) (hU : IsOpen U) (hVU : Disjoint V U)
    (hCover : V ∪ U = (F '' Icc 0 1)ᶜ)
    (hA : IsOpen A) (hB : IsOpen B) (hAB : Disjoint A B)
    (hAC : IsPreconnected A) (hBC : IsPreconnected B)
    (hAOff : A ⊆ (F '' Icc 0 1)ᶜ) (hBOff : B ⊆ (F '' Icc 0 1)ᶜ)
    {u : Plane → ℝ} (k : ℤ)
    (hu : u =ᵐ[volume] V.indicator (fun _ => (k : ℝ)))
    (hBoundary : ∀ ω : Plane → Plane →L[ℝ] ℝ, ContDiff ℝ 1 ω →
      (∫ x, u x * planarExteriorDerivativeCoefficient ω x) = ∫ t in (0 : ℝ)..1, ω (F t) (v t))
    (ω : Plane → Plane →L[ℝ] ℝ) (hω : ContDiff ℝ 1 ω) (hωC : HasCompactSupport ω)
    (hCross : (∫ t in (0 : ℝ)..1, ω (F t) (v t)) = 1)
    (hCurl : support (planarExteriorDerivativeCoefficient ω) ⊆ A ∪ B)
    (hIntA : (∫ x in A, planarExteriorDerivativeCoefficient ω x) = 1)
    (hIntB : (∫ x in B, planarExteriorDerivativeCoefficient ω x) = -1) :
    k = 1 ∨ k = -1 := by
  let d := planarExteriorDerivativeCoefficient ω
  have hInt : Integrable d (volume : Measure Plane) :=
    (continuous_planarExteriorDerivativeCoefficient hω).integrable_of_hasCompactSupport
      (hasCompactSupport_planarExteriorDerivativeCoefficient hωC)
  have hd (x : Plane) : d x = A.indicator d x + B.indicator d x := by
    by_cases ha : x ∈ A
    · rw [indicator_of_mem ha, indicator_of_notMem ((disjoint_left.mp hAB) ha), add_zero]
    by_cases hb : x ∈ B
    · rw [indicator_of_notMem ha, indicator_of_mem hb, zero_add]
    rw [indicator_of_notMem ha, indicator_of_notMem hb, zero_add]
    exact Function.notMem_support.mp (fun h => (hCurl h).elim ha hb)
  have hSplit : (∫ x in V, d x) = (∫ x in A ∩ V, d x) + (∫ x in B ∩ V, d x) := by
    calc
      _ = ∫ x in V, A.indicator d x + B.indicator d x :=
        integral_congr_ae (Eventually.of_forall hd)
      _ = _ := by
        rw [integral_add ((hInt.indicator hA.measurableSet).integrableOn)
          ((hInt.indicator hB.measurableSet).integrableOn), integral_indicator hA.measurableSet,
          integral_indicator hB.measurableSet, Measure.restrict_restrict hA.measurableSet,
          Measure.restrict_restrict hB.measurableSet]
  have hOne : (k : ℝ) * (∫ x in V, d x) = 1 := by
    calc
      _ = ∫ x, V.indicator (fun x => (k : ℝ) * d x) x := by
        rw [integral_indicator hV.measurableSet, integral_const_mul]
      _ = ∫ x, u x * d x := by
        apply integral_congr_ae
        filter_upwards [hu] with x hx
        rw [hx]
        by_cases hv : x ∈ V <;> simp [Set.indicator, hv]
      _ = 1 := (hBoundary ω hω).trans hCross
  have hSideA := hAC.subset_or_subset hV hU hVU (hCover.symm ▸ hAOff)
  have hSideB := hBC.subset_or_subset hV hU hVU (hCover.symm ▸ hBOff)
  have hZero {S : Set Plane} (hS : S ⊆ U) : S ∩ V = ∅ :=
    disjoint_iff_inter_eq_empty.mp (hVU.symm.mono_left hS)
  rcases hSideA with ha | ha <;> rcases hSideB with hb | hb
  · rw [inter_eq_left.mpr ha, inter_eq_left.mpr hb, hIntA, hIntB, add_neg_cancel] at hSplit
    rw [hSplit, mul_zero] at hOne
    exact (zero_ne_one hOne).elim
  · rw [inter_eq_left.mpr ha, hZero hb, Measure.restrict_empty, integral_zero_measure, add_zero, hIntA] at hSplit
    rw [hSplit, mul_one] at hOne
    exact Or.inl (by exact_mod_cast hOne)
  · rw [hZero ha, inter_eq_left.mpr hb, Measure.restrict_empty, integral_zero_measure, zero_add, hIntB] at hSplit
    rw [hSplit, mul_neg_one] at hOne
    right
    have he : (k : ℝ) = -1 := by linarith
    exact_mod_cast he
  · rw [hZero ha, hZero hb, Measure.restrict_empty, integral_zero_measure, add_zero] at hSplit
    rw [hSplit, mul_zero] at hOne
    exact (zero_ne_one hOne).elim

end MinMax.FlatTorus
