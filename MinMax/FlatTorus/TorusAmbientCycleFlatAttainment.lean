import MinMax.FlatTorus.TorusAmbientCyclesRectifiable
import MinMax.FlatTorus.TorusAmbientZeroComponent
import MinMax.FlatTorus.TorusFiniteEndpointSeparation
import MinMax.FlatTorus.TorusIndicatorCompactness

/-! # Attainment of the flat cost for finite-mass completed torus cycles -/

namespace MinMax.FlatTorus

open Filter MeasureTheory Set Topology UniformSpace
open scoped ENNReal

variable {basis : LatticeBasis}

attribute [local instance] torusAmbientPolyhedralFlatGroup

private theorem torusAmbientEndpoint_indicatorBoundary_eq_zero
    (f : IndicatorFilling (latticeArea basis)) :
    torusAmbientEndpoint basis (torusIndicatorBoundaryInAmbientCompletion basis
      (IndicatorFilling.project (latticeArea basis) f)) = 0 := by
  have h := mem_range_self (f := torusIndicatorBoundaryInAmbientCompletion basis)
    (IndicatorFilling.project (latticeArea basis) f)
  rw [← connectedComponentIn_torusAmbientCycles_zero] at h
  exact connectedComponentIn_subset {x : TorusAmbientFlatChains basis | torusAmbientEndpoint basis x = 0} 0 h

set_option maxHeartbeats 1700000 in
/-- Every closed completed torus chain of finite relaxed mass admits an
optimal flat decomposition into a rectifiable remainder and a finite-perimeter filling. -/
theorem norm_mem_torusRectifiableFlatCosts_of_ambientCycle
    (x : TorusAmbientFlatChains basis) (hx : torusAmbientEndpoint basis x = 0)
    {B : ℝ} (hB : HasTorusAmbientMassBound x B) : ‖x‖ ∈ torusRectifiableFlatCosts x := by
  let _ := torusIndicatorFlatMetric (basis := basis)
  let ε (n : ℕ) := 1 / ((n : ℝ) + 1)
  have hε (n : ℕ) : 0 < ε n := by dsimp [ε]; positivity
  have hε₁ (n : ℕ) : ε n ≤ 1 := by
    dsimp [ε]
    rw [div_le_one (by positivity)]
    linarith only [Nat.cast_nonneg (α := ℝ) n]
  have hεLim : Tendsto ε atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  let F := torusPolyhedralOneChainModTwo basis
  let J (f : IndicatorFilling (latticeArea basis)) :=
    torusIndicatorBoundaryInAmbientCompletion basis (IndicatorFilling.project (latticeArea basis) f)
  choose P hEnd hNear hP using fun n =>
    (torusAmbientCycle_hasMassBound_iff_closed_approximation x hx B).mp hB (ε n) (hε n)
  have hCosts (n : ℕ) : ∃ Q : torusPolyhedralOneChains basis, ∃ v : torusPolyhedralDensities basis,
      F (P n) = F (Q + torusPolyhedralBoundary basis v) ∧
      Q.val.variation.real univ + ‖v.val‖ < ‖F (P n)‖ + ε n := by
    let C := torusPolyhedralOneChainFlatCosts (F (P n))
    have hC : C.Nonempty := ⟨_, P n, 0, by change F (P n) = F (P n + torusPolyhedralBoundary basis 0); rw [map_zero, add_zero], rfl⟩
    have hInf : sInf C < ‖F (P n)‖ + ε n := lt_add_of_pos_right _ (hε n)
    obtain ⟨_, ⟨Q, v, hD, rfl⟩, hLt⟩ := exists_lt_of_csInf_lt hC hInf
    exact ⟨Q, v, hD, hLt⟩
  choose Q v hDecomp hCost using hCosts
  let p (n : ℕ) : TorusAmbientFlatChains basis := F (P n)
  let q (n : ℕ) : TorusAmbientFlatChains basis := F (Q n)
  let f (n : ℕ) := densityParityFilling (v n).val (ae_integer_of_mem_torusPolyhedralDensities (v n).property)
  have hSum (n : ℕ) : p n = q n + J (f n) := by
    change (F (P n) : TorusAmbientFlatChains basis) = _ + torusIndicatorBoundaryInAmbientCompletion basis (torusPolyhedralParity (v n))
    rw [hDecomp n, map_add, Completion.coe_add, torusIndicatorBoundaryInAmbientCompletion_polyhedralParity]
  have hPEnd (n : ℕ) : torusAmbientEndpoint basis (p n) = 0 := by
    exact (torusAmbientEndpoint_polyhedral_eq_zero_iff (F (P n))).mpr (hEnd n)
  have hQEnd (n : ℕ) : torusAmbientEndpoint basis (q n) = 0 := by
    have h := hPEnd n
    rw [hSum n, map_add, torusAmbientEndpoint_indicatorBoundary_eq_zero, add_zero] at h
    exact h
  have hPolyMass (U : torusPolyhedralOneChains basis) :
      HasTorusAmbientMassBound (F U : TorusAmbientFlatChains basis) (U.val.variation.real univ) := by
    intro δ hδ
    refine ⟨U, ?_, lt_add_of_pos_right _ hδ⟩
    change dist (F U : TorusAmbientFlatChains basis) (F U : TorusAmbientFlatChains basis) < δ
    simpa only [dist_self] using hδ
  have hBudget (n : ℕ) : (Q n).val.variation.real univ + ‖(f n).val‖ ≤ ‖x‖ + 2 * ε n := by
    have hN := norm_le_norm_add_const_of_dist_le (a := p n) (b := x) (hNear n).le
    change ‖(F (P n) : TorusAmbientFlatChains basis)‖ ≤ ‖x‖ + ε n at hN
    rw [Completion.norm_coe] at hN
    have hArea : ‖(f n).val‖ ≤ ‖(v n).val‖ := norm_densityParity_le _
    linarith only [hN, hArea, hCost n]
  have hQBound (n : ℕ) : (Q n).val.variation.real univ ≤ ‖x‖ + 2 := by
    linarith only [hBudget n, norm_nonneg (f n).val, hε₁ n]
  have hPerim (n : ℕ) : torusAreaDensityPerimeter (f n).val ≤ ENNReal.ofReal (B + 1 + (‖x‖ + 2)) := by
    have h := ((hPolyMass (P n)).mono_bound (show (P n).val.variation.real univ ≤ B + 1 by
      linarith only [hP n, hε₁ n])).add ((hPolyMass (Q n)).mono_bound (hQBound n))
    have hD : p n + q n = J (f n) := by
      rw [hSum n, add_right_comm, torusAmbientFlatChains_add_self, zero_add]
    change HasTorusAmbientMassBound (p n + q n) _ at h
    rw [hD] at h
    have hPos : 0 ≤ B + 1 + (‖x‖ + 2) := (norm_nonneg _).trans
      (norm_le_of_hasTorusAmbientMassBound _ h)
    have hLe := (hasTorusAmbientMassBound_iff_indicatorPerimeter_le
      (IndicatorFilling.project (latticeArea basis) (f n)) hPos).mp h
    rwa [torusIndicatorClassPerimeter_project] at hLe
  choose R hR hRClass hRMass using fun n =>
    exists_rectifiable_cycle_of_ambientMassBound (q n) (hQEnd n) (hPolyMass (Q n))
  obtain ⟨T, k, _, hk, _, _, _, hWeak, _, _, hFlat⟩ :=
    exists_subseq_rectifiableCycles_with_integral_flatFillings R hR (fun n => (hRMass n).trans (hQBound n))
  have hBpos : 0 ≤ B := (norm_nonneg x).trans (norm_le_of_hasTorusAmbientMassBound x hB)
  obtain ⟨g, hg, l, hl, hG⟩ :=
    (isCompact_torusIndicatorFillings_perimeter_le (basis := basis)
      (B := B + 1 + (‖x‖ + 2)) (by positivity)).tendsto_subseq (fun n => hPerim (k n))
  let a := k ∘ l
  have ha := (hk.comp hl).tendsto_atTop
  have hPLimit : Tendsto p atTop (𝓝 x) := tendsto_iff_dist_tendsto_zero.mpr
    (squeeze_zero (fun _ => dist_nonneg) (fun n => (hNear n).le) hεLim)
  have hPLimitSub : Tendsto (fun n => p (a n)) atTop (𝓝 x) := hPLimit.comp ha
  have hεSub : Tendsto (fun n => ε (a n)) atTop (𝓝 0) := hεLim.comp ha
  have hQlim : Tendsto (q ∘ a) atTop (𝓝 T.modTwoClass) := by
    simpa only [hRClass, Function.comp_def, a] using hFlat.comp hl.tendsto_atTop
  have hJ : Continuous J := isometry_torusIndicatorBoundaryInAmbientCompletion.continuous.comp continuous_quotient_mk'
  have hX : x = T.modTwoClass + J g := by
    apply tendsto_nhds_unique hPLimitSub
    have h := hQlim.add ((hJ.tendsto g).comp hG)
    change Tendsto (fun n => q (a n) + J (f (a n))) atTop (𝓝 (T.modTwoClass + J g)) at h
    simpa only [← hSum] using h
  have hArea : Tendsto (fun n => ‖(f (a n)).val‖) atTop (𝓝 ‖g.val‖) :=
    ((continuous_subtype_val.tendsto g).comp hG).norm
  have hCap : Tendsto (fun n => ‖x‖ + 2 * ε (a n) - ‖(f (a n)).val‖) atTop (𝓝 (‖x‖ - ‖g.val‖)) := by
    simpa only [Function.comp_def, mul_zero, add_zero] using
      ((tendsto_const_nhds.add (hεSub.const_mul 2)).sub hArea)
  have hTMass := torusVectorMeasure_variation_le_of_weak_convergence (fun n => (R (a n)).toVectorMeasure)
    T.toVectorMeasure (fun n => by linarith only [hRMass (a n), hBudget (a n)]) hCap
    (fun ω _ => (hWeak ω).comp hl.tendsto_atTop)
  let μ := (μH[1] : Measure (Torus basis))
  have hLen : μ.real T.oddCarrier ≤ T.toVectorMeasure.variation.real univ := by
    rw [measureReal_def, measureReal_def, ← Measure.restrict_apply_univ]
    exact ENNReal.toReal_mono (measure_ne_top _ _) (T.restrict_oddCarrier_le_variation univ)
  have hMem : μ.real T.oddCarrier + ‖g.val‖ ∈ torusRectifiableFlatCosts x :=
    ⟨T.oddCarrier, T.modTwoClass, g, T.measurableSet_oddCarrier, T.length_oddCarrier_lt_top,
      T.modTwoClass_spec, hg.trans_lt ENNReal.ofReal_lt_top, hX, rfl⟩
  have hCostEq : μ.real T.oddCarrier + ‖g.val‖ = ‖x‖ :=
    le_antisymm (by linarith only [hLen, hTMass]) (norm_le_of_mem_torusRectifiableFlatCosts hMem)
  exact hCostEq ▸ hMem

/-- The ambient flat norm of a finite-mass cycle equals the minimum
rectifiable remainder length plus finite-perimeter filling area. -/
theorem sInf_torusRectifiableFlatCosts_of_ambientCycle
    (x : TorusAmbientFlatChains basis) (hx : torusAmbientEndpoint basis x = 0)
    {B : ℝ} (hB : HasTorusAmbientMassBound x B) : sInf (torusRectifiableFlatCosts x) = ‖x‖ := by
  have hMem := norm_mem_torusRectifiableFlatCosts_of_ambientCycle x hx hB
  have hLower : ∀ r ∈ torusRectifiableFlatCosts x, ‖x‖ ≤ r := fun _ h => norm_le_of_mem_torusRectifiableFlatCosts h
  exact le_antisymm (csInf_le ⟨‖x‖, hLower⟩ hMem) (le_csInf ⟨‖x‖, hMem⟩ hLower)

end MinMax.FlatTorus
