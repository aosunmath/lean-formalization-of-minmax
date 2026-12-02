import MinMax.FlatTorus.TorusArcGeneratedEndpoints
import MinMax.FlatTorus.TorusPolyhedralEndpointMass
import MinMax.FlatTorus.TorusAmbientWindingSeparation

/-! # Endpoint-preserving approximation of finite arc chains -/

namespace MinMax.FlatTorus

open Filter MeasureTheory Metric Set Topology UniformSpace
open scoped NNReal

variable {basis : LatticeBasis}

private theorem exists_integerApproximation_torusDyadicArcChain (x : Plane) {a b : Torus basis}
    (γ : Path a b) (hx : (x : Torus basis) = a) {K : ℝ≥0} (hγ : LipschitzWith K γ)
    (hArc : ArcGeneratedMeasure (univ : Set (Torus basis)) (torusPathVectorMeasure x γ hx)) :
    letI := torusAmbientPolyhedralFlatGroup basis
    ∃ u : ℕ → Lp ℝ 1 (latticeArea basis),
      Tendsto (fun n => (torusPolyhedralOneChainModTwo basis (torusDyadicArcChain x γ hx n) :
        TorusAmbientFlatChains basis)) atTop (𝓝 (torusArcGeneratedInAmbientCompletion basis ⟨_, hArc⟩)) ∧
      Tendsto u atTop (𝓝 0) ∧ (∀ n, ∀ᵐ q ∂latticeArea basis, ∃ k : ℤ, u n q = k) ∧
      ∀ n (ω : SmoothTorusOneForm basis), areaDensityBoundary ω.val ω.property (u n) =
        vectorMeasureOneFormEval (torusPathVectorMeasure x γ hx) ω.val -
          vectorMeasureOneFormEval (torusDyadicArcChain x γ hx n).val ω.val := by
  let _ := torusAmbientPolyhedralFlatGroup basis
  obtain ⟨y, hy, _⟩ := exists_torusDyadicArcChain_ambientLimit x γ hx hγ
  choose u hInt hBound hTrace using fun n => exists_integral_torus_filling_of_arc_sub_dyadicPolygon x γ hx hγ n
  have hZero := squeeze_zero_norm hBound (tendsto_dyadicArcFillingBound_zero K)
  have h : HasTorusAmbientArcApproximation (torusPathVectorMeasure x γ hx) y :=
    ⟨torusDyadicArcChain x γ hx, u, hy, hZero, hInt, hTrace⟩
  rw [(hasTorusAmbientArcApproximation_torusArcGeneratedInAmbientCompletion ⟨_, hArc⟩).unique h]
  exact ⟨u, hy, hZero, hInt, hTrace⟩

/-- A finite oriented arc chain has polyhedral approximants preserving
its oriented endpoint chain and total vector, with vanishing integer filling errors. -/
theorem ArcGeneratedMeasure.exists_endpointPreserving_polyhedralApproximation
    {U : VectorMeasure (Torus basis) Plane} (hU : ArcGeneratedMeasure (univ : Set (Torus basis)) U) :
    letI := torusAmbientPolyhedralFlatGroup basis
    ∃ (P : ℕ → torusPolyhedralOneChains basis) (u : ℕ → Lp ℝ 1 (latticeArea basis)),
      (∀ n, torusPolyhedralEndpoint basis (P n) = torusArcGeneratedEndpoint basis ⟨U, hU⟩ ∧
        (P n).val univ = U univ) ∧
      Tendsto (fun n => (torusPolyhedralOneChainModTwo basis (P n) : TorusAmbientFlatChains basis)) atTop
        (𝓝 (torusArcGeneratedInAmbientCompletion basis ⟨U, hU⟩)) ∧
      Tendsto u atTop (𝓝 0) ∧ (∀ n, ∀ᵐ q ∂latticeArea basis, ∃ k : ℤ, u n q = k) ∧
      ∀ n (ω : SmoothTorusOneForm basis), areaDensityBoundary ω.val ω.property (u n) =
        vectorMeasureOneFormEval U ω.val - vectorMeasureOneFormEval (P n).val ω.val := by
  let _ := torusAmbientPolyhedralFlatGroup basis
  induction hU with
  | zero =>
    refine ⟨fun _ => 0, fun _ => 0, fun _ => ?_, ?_, tendsto_const_nhds, fun _ => ?_, fun _ ω => ?_⟩
    · exact ⟨by change torusPolyhedralEndpoint basis 0 = torusArcGeneratedEndpoint basis 0; rw [map_zero, map_zero], rfl⟩
    · change Tendsto (fun _ : ℕ => (torusPolyhedralOneChainModTwo basis 0 : TorusAmbientFlatChains basis))
        atTop (𝓝 (torusArcGeneratedInAmbientCompletion basis 0))
      rw [map_zero, map_zero, Completion.coe_zero]
      exact tendsto_const_nhds
    · filter_upwards [Lp.coeFn_zero ℝ 1 (latticeArea basis)] with q hq
      exact ⟨0, by simpa only [Pi.zero_apply, Int.cast_zero] using hq⟩
    · change areaDensityBoundary ω.val ω.property 0 =
        vectorMeasureOneFormEval 0 ω.val - vectorMeasureOneFormEval 0 ω.val
      rw [map_zero, sub_self]
  | @arc x a b γ hx K hγ hSimple hCar =>
    let hArc := ArcGeneratedMeasure.arc x hx hγ hSimple hCar
    obtain ⟨u, hP, hu, hInt, hTrace⟩ := exists_integerApproximation_torusDyadicArcChain x γ hx hγ hArc
    refine ⟨torusDyadicArcChain x γ hx, u, fun n => ?_, hP, hu, hInt, hTrace⟩
    exact ⟨by rw [endpoint_torusDyadicArcChain, torusArcGeneratedEndpoint_arc x γ hx hγ hArc],
      totalVector_torusDyadicArcChain x γ hx hγ n⟩
  | @add U V hU hV ihU ihV =>
    obtain ⟨P, u, hPE, hP, hu, hUInt, hUT⟩ := ihU
    obtain ⟨Q, v, hQE, hQ, hv, hVInt, hVT⟩ := ihV
    let B : torusArcGeneratedOneChains basis := ⟨U, hU⟩
    let C : torusArcGeneratedOneChains basis := ⟨V, hV⟩
    refine ⟨fun n => P n + Q n, fun n => u n + v n, fun n => ?_, ?_, ?_,
      fun n => ae_integerDensity_add (hUInt n) (hVInt n), fun n ω => ?_⟩
    · constructor
      · change torusPolyhedralEndpoint basis (P n + Q n) = torusArcGeneratedEndpoint basis (B + C)
        rw [map_add, map_add, (hPE n).1, (hQE n).1]
      · change (P n).val univ + (Q n).val univ = U univ + V univ
        rw [(hPE n).2, (hQE n).2]
    · change Tendsto (fun n => (torusPolyhedralOneChainModTwo basis (P n + Q n) : TorusAmbientFlatChains basis))
        atTop (𝓝 (torusArcGeneratedInAmbientCompletion basis (B + C)))
      simpa only [map_add, Completion.coe_add] using hP.add hQ
    · simpa only [add_zero] using hu.add hv
    · let _ := hU.isFiniteMeasure_variation
      let _ := hV.isFiniteMeasure_variation
      change areaDensityBoundary ω.val ω.property (u n + v n) = vectorMeasureOneFormEval (U + V) ω.val -
        vectorMeasureOneFormEval ((P n).val + (Q n).val) ω.val
      rw [map_add, hUT n ω, hVT n ω,
        vectorMeasureOneFormEval_add U V ω.val.continuous.measurable ω.val.norm_coe_le_norm,
        vectorMeasureOneFormEval_add (P n).val (Q n).val ω.val.continuous.measurable ω.val.norm_coe_le_norm]
      ring
  | @neg U hU ih =>
    obtain ⟨P, u, hPE, hP, hu, hInt, hT⟩ := ih
    let B : torusArcGeneratedOneChains basis := ⟨U, hU⟩
    refine ⟨fun n => -P n, fun n => -u n, fun n => ?_, ?_, ?_, fun n => ae_integerDensity_neg (hInt n),
      fun n ω => ?_⟩
    · constructor
      · change torusPolyhedralEndpoint basis (-P n) = torusArcGeneratedEndpoint basis (-B)
        rw [map_neg, map_neg, (hPE n).1]
      · change -(P n).val univ = -U univ
        rw [(hPE n).2]
    · change Tendsto (fun n => (torusPolyhedralOneChainModTwo basis (-P n) : TorusAmbientFlatChains basis))
        atTop (𝓝 (torusArcGeneratedInAmbientCompletion basis (-B)))
      simpa only [map_neg, Completion.coe_neg] using hP.neg
    · simpa only [neg_zero] using hu.neg
    · change areaDensityBoundary ω.val ω.property (-u n) = vectorMeasureOneFormEval (-U) ω.val -
        vectorMeasureOneFormEval (-(P n).val) ω.val
      rw [map_neg, hT n ω, vectorMeasureOneFormEval_neg, vectorMeasureOneFormEval_neg, neg_sub]
      ring

/-- The continuous endpoint of a finite arc chain is represented by any
polyhedral chain with the same finite endpoint coefficients modulo two. -/
theorem torusAmbientEndpoint_eq_of_same_arc_endpoint (U : torusArcGeneratedOneChains basis)
    (P : torusPolyhedralOneChains basis)
    (hP : torusPolyhedralEndpointModTwo basis (torusPolyhedralOneChainModTwo basis P) =
      (torusArcGeneratedEndpoint basis U).mapRange (Int.castAddHom (ZMod 2)) (map_zero _)) :
    letI := torusAmbientPolyhedralFlatGroup basis
    torusAmbientEndpoint basis (torusArcGeneratedInAmbientCompletion basis U) =
      torusAmbientEndpoint basis (torusPolyhedralOneChainModTwo basis P : TorusAmbientFlatChains basis) := by
  let _ := torusAmbientPolyhedralFlatGroup basis
  obtain ⟨Q, _, hQE, hQ, _, _, _⟩ := U.property.exists_endpointPreserving_polyhedralApproximation
  let M := torusPolyhedralOneChainModTwo basis
  let E := torusAmbientEndpoint basis
  have hConst (n : ℕ) : E (M (Q n) : TorusAmbientFlatChains basis) = E (M P : TorusAmbientFlatChains basis) := by
    change (torusPolyhedralEndpointQuotientNormed basis).completion (M (Q n) : TorusAmbientFlatChains basis) =
      (torusPolyhedralEndpointQuotientNormed basis).completion (M P : TorusAmbientFlatChains basis)
    rw [NormedAddGroupHom.completion_coe, NormedAddGroupHom.completion_coe]
    apply congrArg (fun y : TorusPolyhedralEndpointGroup basis => (y : TorusEndpointFlatChains basis))
    apply (torusPolyhedralEndpointQuotient_eq_iff _ _).mpr
    rw [hP, torusPolyhedralEndpointModTwo_mk]
    change (torusPolyhedralEndpoint basis (Q n)).mapRange (Int.castAddHom (ZMod 2)) (map_zero _) = _
    rw [(hQE n).1]
  have hT : Tendsto (fun n => E (M (Q n) : TorusAmbientFlatChains basis)) atTop
      (𝓝 (E (M P : TorusAmbientFlatChains basis))) := by
    simp_rw [hConst]
    exact tendsto_const_nhds
  exact tendsto_nhds_unique (E.continuous.continuousAt.tendsto.comp hQ) hT

/-- Vanishing finite endpoint coefficients modulo two make a finite arc
chain a cycle in the ambient flat completion. -/
theorem torusAmbientEndpoint_eq_zero_of_even_arc_endpoint (U : torusArcGeneratedOneChains basis)
    (h : (torusArcGeneratedEndpoint basis U).mapRange (Int.castAddHom (ZMod 2)) (map_zero _) = 0) :
    torusAmbientEndpoint basis (torusArcGeneratedInAmbientCompletion basis U) = 0 := by
  let _ := torusAmbientPolyhedralFlatGroup basis
  have h₀ : torusPolyhedralEndpointModTwo basis (torusPolyhedralOneChainModTwo basis 0) =
      (torusArcGeneratedEndpoint basis U).mapRange (Int.castAddHom (ZMod 2)) (map_zero _) := by
    rw [map_zero, map_zero, h]
  rw [torusAmbientEndpoint_eq_of_same_arc_endpoint U 0 h₀, map_zero, Completion.coe_zero, map_zero]

/-- A finite arc chain differs from a polyhedral representative with
the same oriented endpoints and total vector by an ambient indicator boundary. -/
theorem torusArcGeneratedInAmbientCompletion_sub_polyhedral_mem_boundarySubgroup
    (U : torusArcGeneratedOneChains basis) (P : torusPolyhedralOneChains basis)
    (hEnd : torusPolyhedralEndpoint basis P = torusArcGeneratedEndpoint basis U)
    (hVec : P.val univ = U.val univ) :
    letI := torusAmbientPolyhedralFlatGroup basis
    torusArcGeneratedInAmbientCompletion basis U -
      (torusPolyhedralOneChainModTwo basis P : TorusAmbientFlatChains basis) ∈ torusAmbientBoundarySubgroup basis := by
  let _ := torusAmbientPolyhedralFlatGroup basis
  obtain ⟨Q, _, hQE, hQ, _, _, _⟩ := U.property.exists_endpointPreserving_polyhedralApproximation
  let M := torusPolyhedralOneChainModTwo basis
  let J := torusAmbientBoundarySubgroup basis
  have hB (n : ℕ) : (M (Q n) : TorusAmbientFlatChains basis) - (M P : TorusAmbientFlatChains basis) ∈ J := by
    have h : Q n - P ∈ TorusPolyhedralBoundaries basis :=
      (mem_torusPolyhedralBoundaries_iff_endpoint_and_totalVector_eq_zero _).mpr (by
        constructor
        · rw [map_sub, (hQE n).1, hEnd, sub_self]
        · change (Q n).val univ - P.val univ = 0
          rw [(hQE n).2, hVec, sub_self])
    obtain ⟨a, ha⟩ := h
    change (M (Q n) : TorusAmbientFlatChains basis) - (M P : TorusAmbientFlatChains basis) ∈
      closure (range (torusPolyhedralBoundaryInAmbientCompletion basis))
    apply subset_closure
    refine ⟨torusPolyhedralBoundaryModTwo basis a, ?_⟩
    change (torusPolyhedralBoundaryInclusion basis (torusPolyhedralBoundaryModTwo basis a) : TorusAmbientFlatChains basis) = _
    rw [torusPolyhedralBoundaryInclusion_boundaryModTwo, ha, map_sub, Completion.coe_sub]
  have hClosed : IsClosed (J : Set (TorusAmbientFlatChains basis)) := isClosed_closure
  exact hClosed.mem_of_tendsto (hQ.sub tendsto_const_nhds) (Eventually.of_forall hB)

/-- For a finite oriented arc cycle, membership in the ambient indicator
boundary subgroup is equivalent to even lattice winding. -/
theorem torusArcGeneratedInAmbientCompletion_mem_boundarySubgroup_iff_even_winding
    (U : torusArcGeneratedOneChains basis) (hEnd : torusArcGeneratedEndpoint basis U = 0) :
    letI := torusAmbientPolyhedralFlatGroup basis
    torusArcGeneratedInAmbientCompletion basis U ∈ torusAmbientBoundarySubgroup basis ↔
      ∃ z : lattice basis, U.val univ = (z : Plane) + (z : Plane) := by
  let _ := torusAmbientPolyhedralFlatGroup basis
  obtain ⟨Q, _, hQE, _, _, _, _⟩ := U.property.exists_endpointPreserving_polyhedralApproximation
  let P := Q 0
  let M := torusPolyhedralOneChainModTwo basis
  let J := torusAmbientBoundarySubgroup basis
  let y := torusArcGeneratedInAmbientCompletion basis U
  let p := (M P : TorusAmbientFlatChains basis)
  have hPE : torusPolyhedralEndpoint basis P = torusArcGeneratedEndpoint basis U := (hQE 0).1
  have hPV : P.val univ = U.val univ := (hQE 0).2
  have hCoset : y - p ∈ J := torusArcGeneratedInAmbientCompletion_sub_polyhedral_mem_boundarySubgroup U P hPE hPV
  have hEq : y ∈ J ↔ p ∈ J := by
    constructor
    · intro h
      have he : p = y - (y - p) := by abel
      rw [he]
      exact J.sub_mem h hCoset
    · intro h
      have he : (y - p) + p = y := sub_add_cancel y p
      exact he ▸ J.add_mem hCoset h
  have hPoly : torusPolyhedralEndpoint basis P = 0 := hPE.trans hEnd
  change y ∈ J ↔ _
  rw [hEq, ← hPV, ← mem_range_torusPolyhedralBoundaryInclusion_iff_even_winding P hPoly]
  constructor
  · intro hp
    apply mem_range_torusPolyhedralBoundaryInclusion_of_ambientBoundary _
    · rw [torusPolyhedralEndpointModTwo_mk, hPoly, map_zero]
    · exact coe_torusAmbientBoundarySubgroup ▸ hp
  · rintro ⟨a, ha⟩
    change p ∈ closure (range (torusPolyhedralBoundaryInAmbientCompletion basis))
    exact subset_closure ⟨a, congrArg (fun z : TorusPolyhedralOneChainsModTwo basis => (z : TorusAmbientFlatChains basis)) ha⟩

end MinMax.FlatTorus
