import MinMax.FlatTorus.TorusAmbientCyclesRectifiable
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Data.Nat.Nth

/-! # Rectifiable representatives of completed torus chains with finite endpoint -/

namespace MinMax.FlatTorus

open Filter MeasureTheory Set Topology

variable {basis : LatticeBasis}

attribute [local instance] torusAmbientPolyhedralFlatGroup

private theorem exists_subsequence_of_fixed_endpoint_parity
    (d : ℕ → Torus basis →₀ ℤ) (D : Torus basis →₀ ZMod 2)
    (hD : ∀ n q, (d n q : ZMod 2) = D q)
    (hUnit : ∀ n q, d n q = 0 ∨ d n q = 1 ∨ d n q = -1) :
    ∃ r : ℕ → ℕ, StrictMono r ∧ ∀ n, d (r n) = d (r 0) := by
  classical
  let code (n : ℕ) (q : D.support) : Bool := decide (d n q.val = 1)
  have hZero (n : ℕ) (q : Torus basis) : d n q = 0 ↔ D q = 0 := by
    constructor
    · intro h
      rw [← hD n q, h, Int.cast_zero]
    · intro h
      rcases hUnit n q with hz | hOne | hNeg
      · exact hz
      · have hc := hD n q
        rw [hOne, h] at hc
        exact False.elim ((by decide : ((1 : ℤ) : ZMod 2) ≠ 0) hc)
      · have hc := hD n q
        rw [hNeg, h] at hc
        exact False.elim ((by decide : ((-1 : ℤ) : ZMod 2) ≠ 0) hc)
  have hEq (n m : ℕ) (h : code n = code m) : d n = d m := by
    ext q
    by_cases hq : q ∈ D.support
    · have hn := (hZero n q).not.mpr (Finsupp.mem_support_iff.mp hq)
      have hm := (hZero m q).not.mpr (Finsupp.mem_support_iff.mp hq)
      have hCode := congrFun h ⟨q, hq⟩
      change decide (d n q = 1) = decide (d m q = 1) at hCode
      have hOne : d n q = 1 ↔ d m q = 1 :=
        ⟨fun hn => of_decide_eq_true (hCode.symm.trans (decide_eq_true hn)),
          fun hm => of_decide_eq_true (hCode.trans (decide_eq_true hm))⟩
      rcases (hUnit n q).resolve_left hn with hPos | hNeg
      · exact hPos.trans (hOne.mp hPos).symm
      · exact hNeg.trans (((hUnit m q).resolve_left hm).resolve_left
          (hOne.not.mp (by omega))).symm
    · have hz := Finsupp.notMem_support_iff.mp hq
      exact ((hZero n q).mpr hz).trans ((hZero m q).mpr hz).symm
  obtain ⟨c, hc⟩ := Finite.exists_infinite_fiber code
  let r := Nat.nth (fun n => code n = c)
  have hr : (Set.ofPred (fun n => code n = c)).Infinite := infinite_coe_iff.mp hc
  have hSame (n : ℕ) : code (r n) = c := Nat.nth_mem_of_infinite hr n
  exact ⟨r, Nat.nth_strictMono hr, fun n => hEq _ _ ((hSame n).trans (hSame 0).symm)⟩

/-- A finite-mass completed torus chain with a finite mod-two endpoint admits
an oriented rectifiable representative of no greater mass and with unit signed endpoints. -/
theorem exists_rectifiable_chain_with_finite_endpoints_of_ambientMassBound
    (x : TorusAmbientFlatChains basis) (P : torusPolyhedralOneChains basis)
    (hx : torusAmbientEndpoint basis x =
      torusAmbientEndpoint basis (torusPolyhedralOneChainModTwo basis P : TorusAmbientFlatChains basis))
    {B : ℝ} (hB : HasTorusAmbientMassBound x B) :
    ∃ (R : TorusIntegerRectifiableOne basis) (d : Torus basis →₀ ℤ),
      HasTorusFiniteOrientedBoundary R.toVectorMeasure d ∧ R.modTwoClass = x ∧
      (∀ q, (d q : ZMod 2) = torusPolyhedralEndpointModTwo basis (torusPolyhedralOneChainModTwo basis P) q) ∧
      (∀ q, d q = 0 ∨ d q = 1 ∨ d q = -1) ∧ R.toVectorMeasure.variation.real univ ≤ B := by
  let ε (n : ℕ) : ℝ := 1 / ((n : ℝ) + 1)
  have hε (n : ℕ) : 0 < ε n := by dsimp only [ε]; positivity
  have hεLim : Tendsto ε atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hε₁ (n : ℕ) : ε n ≤ 1 := by
    apply (div_le_iff₀ (by positivity)).mpr
    simp only [one_mul]
    exact le_add_of_nonneg_left (Nat.cast_nonneg n)
  choose U hUend hUdist hUmass using fun n =>
    (torusAmbient_hasMassBound_iff_approximation_with_endpoints x P hx B).mp hB (ε n) (hε n)
  choose V hClass hMass hUnit using fun n => exists_polyhedral_reorientation_le_mass_with_unit_endpoints (U n)
  let d (n : ℕ) := torusPolyhedralEndpoint basis (V n)
  have hD (n : ℕ) (q : Torus basis) : (d n q : ZMod 2) =
      torusPolyhedralEndpointModTwo basis (torusPolyhedralOneChainModTwo basis P) q := by
    have hEq : torusPolyhedralEndpointModTwo basis (torusPolyhedralOneChainModTwo basis (V n)) =
        torusPolyhedralEndpointModTwo basis (torusPolyhedralOneChainModTwo basis P) := by
      rw [hClass n, hUend n]
    exact congrArg (fun k : Torus basis →₀ ZMod 2 => k q) hEq
  obtain ⟨r, hr, hSign⟩ := exists_subsequence_of_fixed_endpoint_parity d _ hD hUnit
  have hRect (n : ℕ) : ∃ R : TorusIntegerRectifiableOne basis, R.toVectorMeasure = (V n).val :=
    torusPolyhedralOneChains_le_integerRectifiable (V n).property
  choose R hR using hRect
  have hEnd (n : ℕ) : HasTorusFiniteOrientedBoundary (R (r n)).toVectorMeasure (d (r 0)) := by
    rw [hR (r n), ← hSign n]
    exact torusPolyhedralEndpoint_spec (V (r n))
  have hClassR (n : ℕ) : (R n).modTwoClass =
      (torusPolyhedralOneChainModTwo basis (U n) : TorusAmbientFlatChains basis) := by
    let Q := V n
    have hQ : (R n).toRectifiableMeasure =
        ⟨Q.val, torusPolyhedralOneChains_le_integerRectifiable Q.property⟩ := Subtype.ext (hR n)
    rw [← torusIntegerRectifiableOneReduction_of_presentation, hQ, ← hClass n]
    exact (torusIntegerRectifiableOneReduction_eq_of_embeddedArcSpan Q.val
      (torusPolyhedralOneChains_le_embeddedArcMeasures Q.property)).trans
      (torusArcGeneratedInAmbientCompletion_polyhedral Q)
  have hFlat (n : ℕ) : dist (R n).modTwoClass x ≤ ε n := by
    rw [hClassR n]
    exact (hUdist n).le
  have hMassR (n : ℕ) : (R n).toVectorMeasure.variation.real univ ≤ B + ε n := by
    rw [hR n]
    exact (hMass n).trans (hUmass n).le
  obtain ⟨S, k, _, hk, hS, _, hWeak, _, _, hSubFlat⟩ :=
    exists_subseq_rectifiableChains_with_fixed_endpoints (fun n => R (r n)) (d (r 0)) hEnd
      (fun n => (hMassR (r n)).trans (add_le_add le_rfl (hε₁ (r n))))
  have hRLim : Tendsto (fun n => (R n).modTwoClass) atTop (𝓝 x) :=
    tendsto_iff_dist_tendsto_zero.mpr (squeeze_zero (fun _ => dist_nonneg) hFlat hεLim)
  have hSflat : S.modTwoClass = x :=
    tendsto_nhds_unique hSubFlat ((hRLim.comp hr.tendsto_atTop).comp hk.tendsto_atTop)
  have hBound : Tendsto (fun n => B + ε (r (k n))) atTop (𝓝 B) := by
    simpa only [add_zero, Function.comp_apply] using
      tendsto_const_nhds.add ((hεLim.comp hr.tendsto_atTop).comp hk.tendsto_atTop)
  have hSMass : S.toVectorMeasure.variation.real univ ≤ B :=
    torusVectorMeasure_variation_le_of_weak_convergence (fun n => (R (r (k n))).toVectorMeasure)
      S.toVectorMeasure (fun n => hMassR (r (k n))) hBound (fun ω _ => hWeak ω)
  exact ⟨S, d (r 0), hS, hSflat, hD (r 0), hUnit (r 0), hSMass⟩

/-- A finite-mass completed torus chain with finite mod-two endpoint has a
multiplicity-one rectifiable representative attaining its relaxed mass. -/
theorem exists_rectifiable_chain_with_finite_endpoints_attaining_ambientMass
    (x : TorusAmbientFlatChains basis) (P : torusPolyhedralOneChains basis)
    (hx : torusAmbientEndpoint basis x =
      torusAmbientEndpoint basis (torusPolyhedralOneChainModTwo basis P : TorusAmbientFlatChains basis))
    {B : ℝ} (hB : HasTorusAmbientMassBound x B) :
    ∃ (R : TorusIntegerRectifiableOne basis) (d : Torus basis →₀ ℤ),
      HasTorusFiniteOrientedBoundary R.toVectorMeasure d ∧ R.modTwoClass = x ∧
      (∀ q, (d q : ZMod 2) = torusPolyhedralEndpointModTwo basis (torusPolyhedralOneChainModTwo basis P) q) ∧
      (∀ q, d q = 0 ∨ d q = 1 ∨ d q = -1) ∧
      R.toVectorMeasure.variation.real univ = sInf {b | HasTorusAmbientMassBound x b} ∧
      R.toVectorMeasure.variation = (μH[1] : Measure (Torus basis)).restrict R.oddCarrier := by
  obtain ⟨R, d, hR, rfl, hParity, hUnit, hMass⟩ :=
    exists_rectifiable_chain_with_finite_endpoints_of_ambientMassBound x P hx (hasTorusAmbientMassBound_sInf x hB)
  exact ⟨R, d, hR, rfl, hParity, hUnit,
    le_antisymm hMass (csInf_le (bddBelow_torusAmbientMassBounds _) R.hasAmbientMassBound_modTwoClass),
    R.variation_eq_restrict_oddCarrier_of_ambientMass_minimal hMass⟩

end MinMax.FlatTorus
