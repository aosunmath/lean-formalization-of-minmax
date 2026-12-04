import MinMax.FlatTorus.QuotientIndicatorCompactness
import MinMax.FlatTorus.QuotientIntrinsicFlatAttainment
import MinMax.FlatTorus.QuotientRelativeIntrinsicCycleMeasure
import MinMax.FlatTorus.QuotientRelativePolyhedralFillingArea

/-! # Optimal intrinsic flat costs for quotient cycles -/

namespace MinMax.FlatTorus.AffineTorusAction

open Filter MeasureTheory Set Topology UniformSpace
open scoped ENNReal

variable {G : Type*} [Group G] [Fintype G] {basis : LatticeBasis} (A : AffineTorusAction G basis)
variable (hEffective : ∀ g : G, A.linear g = 1 → A.translation g = 0 → g = 1)

attribute [local instance] torusAmbientPolyhedralFlatGroup

set_option maxHeartbeats 2400000 in
/-- Every finite-mass relative cycle has an optimal intrinsic decomposition
into a regular rectifiable remainder and a finite-perimeter quotient filling. -/
theorem exists_intrinsic_relativeCycle_flatDecomposition
    (x : Completion A.RelativePolyhedralOneChains) (hx : x ∈ A.completedRelativeCycles)
    {B : ℝ} (hB : A.HasRelativePolyhedralMassBound x B) :
    letI := A.torusMulAction
    letI := A.orbitMetric
    ∃ (T : Set (TorusOrbit G basis)) (y : Completion A.RelativePolyhedralOneChains)
      (v : A.QuotientFinitePerimeterFilling), MeasurableSet T ∧
      A.HasQuotientRegularCarrierClass T y ∧
      x = y + (A.quotientRelativeFillingProjection hEffective v.val).val ∧
      ‖x‖ = (μH[1] : Measure (TorusOrbit G basis)).real T + ‖v.val.val‖ := by
  let _ := A.torusMulAction
  let _ := A.orbitMetric
  let _ := quotientLiftedIndicatorFlatMetric (G := G) (basis := basis)
  let N : ℝ := Fintype.card G
  let ε (n : ℕ) : ℝ := 1 / ((n : ℝ) + 1)
  have hε (n : ℕ) : 0 < ε n := by dsimp only [ε]; positivity
  have hε₁ (n : ℕ) : ε n ≤ 1 := by
    dsimp only [ε]
    rw [div_le_one (by positivity)]
    exact le_add_of_nonneg_left (Nat.cast_nonneg n)
  have hεLim : Tendsto ε atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  let F := A.projectRelativePolyhedralOne.comp (torusPolyhedralOneChainModTwo basis)
  let Q := A.quotientRelativeFillingProjection hEffective
  let K := A.relativePolyhedralTransferOneCompletion
  choose U hU hUM using fun n => hB (ε n) (hε n)
  have hDecomposition (n : ℕ) :
      ∃ (V : torusPolyhedralOneChains basis) (w : torusPolyhedralDensities basis),
        F (U n) = F V + A.relativePolyhedralBoundaryTwo (A.projectRelativePolyhedralTwo w) ∧
        V.val.variation.real univ + ‖w.val‖ < ‖F (U n)‖ + ε n := by
    have h := lt_add_of_pos_right ‖F (U n)‖ (hε n)
    rw [A.norm_relativePolyhedralOne_eq_sInf_flatCosts] at h
    obtain ⟨_, ⟨V, w, he, rfl⟩, hCost⟩ := exists_lt_of_csInf_lt (A.relativePolyhedralFlatCosts_nonempty _) h
    exact ⟨V, w, he, by rwa [← A.norm_relativePolyhedralOne_eq_sInf_flatCosts] at hCost⟩
  choose V w hPoly hCost using hDecomposition
  choose f hFClass hArea using fun n =>
    A.exists_quotientFinitePerimeterFilling_relativePolyhedralBoundary_area_le hEffective (w n)
  let p (n : ℕ) : Completion A.RelativePolyhedralOneChains := F (U n)
  let y (n : ℕ) : Completion A.RelativePolyhedralOneChains := F (V n)
  let z (n : ℕ) : Completion A.RelativePolyhedralOneChains := (Q (f n).val).val
  have hSum (n : ℕ) : p n = y n + z n := by
    change (F (U n) : Completion A.RelativePolyhedralOneChains) = _ + (Q (f n).val).val
    rw [hPoly n, Completion.coe_add, hFClass n]
  have hCostBound (n : ℕ) : (V n).val.variation.real univ + ‖(f n).val.val‖ ≤ ‖x‖ + 2 * ε n := by
    have hn := norm_le_norm_add_const_of_dist_le (a := p n) (b := x) (hU n).le
    change ‖(F (U n) : Completion A.RelativePolyhedralOneChains)‖ ≤ ‖x‖ + ε n at hn
    rw [Completion.norm_coe] at hn
    linarith only [hn, hCost n, hArea n]
  have hPolyMass (W : torusPolyhedralOneChains basis) {D : ℝ} (hD : W.val.variation.real univ ≤ D) :
      A.HasRelativePolyhedralMassBound (F W : Completion A.RelativePolyhedralOneChains) D := by
    intro δ hδ
    refine ⟨W, ?_, hD.trans_lt (lt_add_of_pos_right _ hδ)⟩
    change dist (F W : Completion A.RelativePolyhedralOneChains) (F W : Completion A.RelativePolyhedralOneChains) < δ
    simpa only [dist_self] using hδ
  let D := N * (B + 1) + N * (‖x‖ + 2)
  have hD : 0 ≤ D := by
    have hB0 := (norm_nonneg x).trans (A.norm_le_of_hasRelativePolyhedralMassBound x hB)
    dsimp only [D]
    positivity
  have hPer (n : ℕ) : torusAreaDensityPerimeter (liftTorusOrbitFilling (f n).val).val ≤ ENNReal.ofReal D := by
    have hP := hPolyMass (U n) (show (U n).val.variation.real univ ≤ B + 1 by
      linarith only [hUM n, hε₁ n])
    have hY := hPolyMass (V n) (show (V n).val.variation.real univ ≤ ‖x‖ + 2 by
      linarith only [hCostBound n, hε₁ n, norm_nonneg (f n).val.val])
    have hMass : HasTorusAmbientMassBound (K (p n) + K (y n)) D := (hP.transfer A).add (hY.transfer A)
    have he : K (p n) + K (y n) = K (z n) := by
      rw [hSum n, map_add, add_right_comm, torusAmbientFlatChains_add_self, zero_add]
    rw [he] at hMass
    change HasTorusAmbientMassBound (A.relativePolyhedralTransferOneCompletion (Q (f n).val).val) D at hMass
    rw [A.transfer_quotientRelativeFillingProjection hEffective] at hMass
    have h := (hasTorusAmbientMassBound_iff_indicatorPerimeter_le _ hD).mp hMass
    rwa [torusIndicatorClassPerimeter_project] at h
  obtain ⟨v, hv, k, hk, hVLim⟩ :=
    (isCompact_quotientIndicatorFillings_liftedPerimeter_le (G := G) (basis := basis) hD).tendsto_subseq
      (x := fun n => (f n).val) hPer
  let v₀ : A.QuotientFinitePerimeterFilling := ⟨v, ne_top_of_le_ne_top ENNReal.ofReal_ne_top hv⟩
  let z₀ := (Q v).val
  let y₀ := x - z₀
  have hQC : Continuous Q := (A.isAddQuotientCoveringMap_quotientRelativeFillingProjection hEffective).continuous
  have hZLim : Tendsto (fun n => z (k n)) atTop (𝓝 z₀) :=
    (continuous_subtype_val.tendsto (Q v)).comp ((hQC.tendsto v).comp hVLim)
  have hPLim : Tendsto p atTop (𝓝 x) := tendsto_iff_dist_tendsto_zero.mpr
    (squeeze_zero (fun _ => dist_nonneg) (fun n => (hU n).le) hεLim)
  have hYLim : Tendsto (fun n => y (k n)) atTop (𝓝 y₀) := by
    have hDifference (n : ℕ) : p n - z n = y n := by rw [hSum n, add_sub_cancel_right]
    have h := (hPLim.comp hk.tendsto_atTop).sub hZLim
    simpa only [Function.comp_def, hDifference] using h
  have hYCycle : y₀ ∈ A.completedRelativeCycles := by
    change A.relativeEndpointCompletion (x - z₀) = 0
    rw [map_sub, (show A.relativeEndpointCompletion x = 0 from hx),
      A.relativeEndpointCompletion_eq_zero_of_mem_completedBoundaries (Q v).property, sub_zero]
  have hAreaLim : Tendsto (fun n => ‖(f (k n)).val.val‖) atTop (𝓝 ‖v.val‖) :=
    ((continuous_subtype_val.tendsto v).comp hVLim).norm
  have hCapLim : Tendsto (fun n => ‖x‖ + 2 * ε (k n) - ‖(f (k n)).val.val‖) atTop (𝓝 (‖x‖ - ‖v.val‖)) := by
    simpa only [Function.comp_def, mul_zero, add_zero] using
      ((tendsto_const_nhds.add ((hεLim.comp hk.tendsto_atTop).const_mul 2)).sub hAreaLim)
  have hYMass := A.hasRelativePolyhedralMassBound_of_tendsto hYLim hCapLim fun n =>
    hPolyMass (V (k n)) (by linarith only [hCostBound (k n)])
  obtain ⟨T, _, hT, hTC, _, _, _, _, hExact⟩ :=
    A.exists_intrinsic_quotientRelativeCycleCarrier hEffective y₀ hYCycle (hYMass.transfer A)
  have hLen := (hExact _).mp hYMass
  have hZN : ‖z₀‖ ≤ ‖v.val‖ := A.norm_quotientRelativeFillingProjection_le_area hEffective v₀
  have hSplit : x = y₀ + z₀ := (sub_add_cancel _ _).symm
  refine ⟨T, y₀, v₀, hT, hTC, hSplit, le_antisymm ?_ (by linarith only [hLen])⟩
  rw [hSplit]
  exact (norm_add_le _ _).trans (add_le_add (A.norm_le_of_hasRelativePolyhedralMassBound _ (hTC.massBound A hT)) hZN)


end MinMax.FlatTorus.AffineTorusAction
