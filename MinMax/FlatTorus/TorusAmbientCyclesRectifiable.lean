import MinMax.FlatTorus.TorusAmbientMassComparison
import MinMax.FlatTorus.TorusPolyhedralModTwoOrientations
import MinMax.FlatTorus.TorusRectifiableCycleCompactness

/-! # Rectifiable representatives of finite-mass completed torus cycles -/

namespace MinMax.FlatTorus

open Filter MeasureTheory Set Topology
open scoped ENNReal

variable {basis : LatticeBasis}

attribute [local instance] torusAmbientPolyhedralFlatGroup

/-- Any completed mod-two torus cycle of bounded relaxed mass has a closed
integer rectifiable representative of no greater oriented mass. -/
theorem exists_rectifiable_cycle_of_ambientMassBound
    (x : TorusAmbientFlatChains basis) (hx : torusAmbientEndpoint basis x = 0)
    {B : ℝ} (hB : HasTorusAmbientMassBound x B) :
    ∃ R : TorusIntegerRectifiableOne basis, HasTorusFiniteOrientedBoundary R.toVectorMeasure 0 ∧
      R.modTwoClass = x ∧ R.toVectorMeasure.variation.real univ ≤ B := by
  let ε (n : ℕ) : ℝ := 1 / ((n : ℝ) + 1)
  have hε (n : ℕ) : 0 < ε n := by dsimp only [ε]; positivity
  have hεLim : Tendsto ε atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hε₁ (n : ℕ) : ε n ≤ 1 := by
    dsimp only [ε]
    apply (div_le_iff₀ (by positivity)).mpr
    simp only [one_mul]
    exact le_add_of_nonneg_left (Nat.cast_nonneg n)
  choose U hUend hUflat hUmass using fun n =>
    (torusAmbientCycle_hasMassBound_iff_closed_approximation x hx B).mp hB (ε n) (hε n)
  choose V hVend hVeq hVmass using fun n => exists_closed_polyhedral_reorientation_le_mass (U n) (hUend n)
  have hR (n : ℕ) : ∃ R : TorusIntegerRectifiableOne basis, R.toVectorMeasure = (V n).val :=
    torusPolyhedralOneChains_le_integerRectifiable (V n).property
  choose R hRVec using hR
  have hRend (n : ℕ) : HasTorusFiniteOrientedBoundary (R n).toVectorMeasure 0 := by
    rw [hRVec n, ← hVend n]
    exact torusPolyhedralEndpoint_spec (V n)
  have hRclass (n : ℕ) : (R n).modTwoClass =
      (torusPolyhedralOneChainModTwo basis (V n) : TorusAmbientFlatChains basis) := by
    let P := V n
    have hP : (R n).toRectifiableMeasure =
        ⟨P.val, torusPolyhedralOneChains_le_integerRectifiable P.property⟩ := Subtype.ext (hRVec n)
    rw [← torusIntegerRectifiableOneReduction_of_presentation, hP]
    exact (torusIntegerRectifiableOneReduction_eq_of_embeddedArcSpan P.val
      (torusPolyhedralOneChains_le_embeddedArcMeasures P.property)).trans
      (torusArcGeneratedInAmbientCompletion_polyhedral P)
  have hFlat (n : ℕ) : dist (R n).modTwoClass x ≤ ε n := by
    rw [hRclass n, hVeq n]
    exact (hUflat n).le
  have hRN (n : ℕ) : (R n).toVectorMeasure.variation.real univ ≤ B + ε n := by
    rw [hRVec n]
    exact (hVmass n).trans (hUmass n).le
  have hRLim : Tendsto (fun n => (R n).modTwoClass) atTop (𝓝 x) :=
    tendsto_iff_dist_tendsto_zero.mpr (squeeze_zero (fun _ => dist_nonneg) hFlat hεLim)
  obtain ⟨S, k, _, hk, hSend, _, _, hWeak, _, _, hSubFlat⟩ :=
    exists_subseq_rectifiableCycles_with_integral_flatFillings R hRend
      (fun n => (hRN n).trans (add_le_add le_rfl (hε₁ n)))
  have hSflat : S.modTwoClass = x := tendsto_nhds_unique hSubFlat (hRLim.comp hk.tendsto_atTop)
  have hBound : Tendsto (fun n => B + ε (k n)) atTop (𝓝 B) := by
    simpa only [add_zero, Function.comp_apply] using tendsto_const_nhds.add (hεLim.comp hk.tendsto_atTop)
  have hSMass : S.toVectorMeasure.variation.real univ ≤ B :=
    torusVectorMeasure_variation_le_of_weak_convergence (fun n => (R (k n)).toVectorMeasure)
      S.toVectorMeasure (fun n => hRN (k n)) hBound (fun ω _ => hWeak ω)
  exact ⟨S, hSend, hSflat, hSMass⟩

/-- The relaxed ambient mass bound of a completed mod-two cycle is equivalent
to the existence of a closed oriented rectifiable representative with that bound. -/
theorem hasTorusAmbientMassBound_iff_exists_rectifiable_cycle
    (x : TorusAmbientFlatChains basis) (hx : torusAmbientEndpoint basis x = 0) (B : ℝ) :
    HasTorusAmbientMassBound x B ↔
      ∃ R : TorusIntegerRectifiableOne basis, HasTorusFiniteOrientedBoundary R.toVectorMeasure 0 ∧
        R.modTwoClass = x ∧ R.toVectorMeasure.variation.real univ ≤ B := by
  constructor
  · exact exists_rectifiable_cycle_of_ambientMassBound x hx
  · rintro ⟨R, _, rfl, hMass⟩
    exact R.hasAmbientMassBound_modTwoClass.mono_bound hMass

theorem bddBelow_torusAmbientMassBounds (x : TorusAmbientFlatChains basis) :
    BddBelow {b | HasTorusAmbientMassBound x b} :=
  ⟨0, fun _ hb => (norm_nonneg x).trans (norm_le_of_hasTorusAmbientMassBound x hb)⟩

/-- If a completed torus chain has finite relaxed mass, its infimum is a mass bound. -/
theorem hasTorusAmbientMassBound_sInf (x : TorusAmbientFlatChains basis) {B : ℝ}
    (hB : HasTorusAmbientMassBound x B) : HasTorusAmbientMassBound x (sInf {b | HasTorusAmbientMassBound x b}) := by
  let C := {b | HasTorusAmbientMassBound x b}
  have hC : C.Nonempty := ⟨B, hB⟩
  intro ε hε
  obtain ⟨b, hb, hLt⟩ := exists_lt_of_csInf_lt hC (lt_add_of_pos_right (sInf C) (half_pos hε))
  obtain ⟨P, hDist, hMass⟩ := (show HasTorusAmbientMassBound x b from hb) (ε / 2) (half_pos hε)
  exact ⟨P, hDist.trans (half_lt_self hε), by linarith only [hMass, hLt]⟩

/-- Length on the odd carrier is bounded by the oriented variation measure. -/
theorem TorusIntegerRectifiableOne.restrict_oddCarrier_le_variation
    (R : TorusIntegerRectifiableOne basis) :
    (μH[1] : Measure (Torus basis)).restrict R.oddCarrier ≤ R.toVectorMeasure.variation := by
  let μ := (μH[1] : Measure (Torus basis))
  have hRestr : (μ.restrict R.carrier).restrict R.oddCarrier = μ.restrict R.oddCarrier := by
    rw [Measure.restrict_restrict R.measurableSet_oddCarrier, inter_eq_left.mpr fun _ h => h.1]
  rw [← hRestr, ← withDensity_indicator_one R.measurableSet_oddCarrier, R.variation_toVectorMeasure]
  apply withDensity_mono
  refine Eventually.of_forall fun q => ?_
  by_cases hq : q ∈ R.oddCarrier
  · rw [Set.indicator_of_mem hq]
    change 1 ≤ ((R.multiplicity q).natAbs : ℝ≥0∞)
    have hn : (R.multiplicity q).natAbs ≠ 0 := by
      obtain ⟨k, hk⟩ := hq.2
      intro hzero
      have hz := Int.natAbs_eq_zero.mp hzero
      omega
    exact_mod_cast Nat.one_le_iff_ne_zero.mpr hn
  · rw [Set.indicator_of_notMem hq]
    exact bot_le

/-- A rectifiable representative whose mass attains the ambient relaxed mass
has variation equal to length on its odd-multiplicity carrier. -/
theorem TorusIntegerRectifiableOne.variation_eq_restrict_oddCarrier_of_ambientMass_minimal
    (R : TorusIntegerRectifiableOne basis)
    (hMass : R.toVectorMeasure.variation.real univ ≤ sInf {b | HasTorusAmbientMassBound R.modTwoClass b}) :
    R.toVectorMeasure.variation = (μH[1] : Measure (Torus basis)).restrict R.oddCarrier := by
  let μ := (μH[1] : Measure (Torus basis))
  have hOddBound : HasTorusAmbientMassBound R.modTwoClass (μ.real R.oddCarrier) :=
    R.modTwoClass_spec.hasAmbientMassBound R.measurableSet_oddCarrier R.length_oddCarrier_lt_top
  have hOddLe := R.restrict_oddCarrier_le_variation
  let _ : IsFiniteMeasure (μ.restrict R.oddCarrier) := ⟨by rw [Measure.restrict_apply_univ]; exact R.length_oddCarrier_lt_top⟩
  symm
  apply Measure.eq_of_le_of_measure_univ_eq hOddLe
  apply le_antisymm (hOddLe univ)
  have hReal := hMass.trans (csInf_le (bddBelow_torusAmbientMassBounds R.modTwoClass) hOddBound)
  rw [Measure.restrict_apply_univ]
  exact (ENNReal.toReal_le_toReal (measure_ne_top _ _) R.length_oddCarrier_lt_top.ne).mp hReal

/-- The relaxed mass of a finite-mass completed torus cycle is attained by a
closed oriented rectifiable representative of multiplicity one. -/
theorem exists_rectifiable_cycle_attaining_ambientMass
    (x : TorusAmbientFlatChains basis) (hx : torusAmbientEndpoint basis x = 0)
    {B : ℝ} (hB : HasTorusAmbientMassBound x B) :
    ∃ R : TorusIntegerRectifiableOne basis, HasTorusFiniteOrientedBoundary R.toVectorMeasure 0 ∧
      R.modTwoClass = x ∧ R.toVectorMeasure.variation.real univ = sInf {b | HasTorusAmbientMassBound x b} ∧
      R.toVectorMeasure.variation = (μH[1] : Measure (Torus basis)).restrict R.oddCarrier := by
  obtain ⟨R, hR, rfl, hMass⟩ := exists_rectifiable_cycle_of_ambientMassBound x hx (hasTorusAmbientMassBound_sInf x hB)
  exact ⟨R, hR, rfl, le_antisymm hMass (csInf_le (bddBelow_torusAmbientMassBounds _) R.hasAmbientMassBound_modTwoClass),
    R.variation_eq_restrict_oddCarrier_of_ambientMass_minimal hMass⟩

end MinMax.FlatTorus
