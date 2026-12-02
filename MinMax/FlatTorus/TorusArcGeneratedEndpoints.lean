import MinMax.FlatTorus.TorusArcGeneratedAmbient

/-! # Finite endpoint chains of oriented Lipschitz arcs -/

namespace MinMax.FlatTorus

open Filter MeasureTheory Set Topology UniformSpace
open scoped NNReal

variable {basis : LatticeBasis}

private noncomputable def arcEndpointChain (U : torusArcGeneratedOneChains basis) : Torus basis →₀ ℤ :=
  U.property.existsUnique_endpoint_chain.exists.choose

private theorem arcEndpointChain_eq_iff (U : torusArcGeneratedOneChains basis) (d : Torus basis →₀ ℤ) :
    arcEndpointChain U = d ↔ ∀ ψ : C(Torus basis, ℝ), ψ ∈ differentiableTestAlgebra basis →
      vectorMeasureOneFormEval U.val (testDerivative ψ) = endpointEval ψ d := by
  have h := U.property.existsUnique_endpoint_chain
  exact ⟨fun hd => hd ▸ h.exists.choose_spec, fun hd =>
    (h.unique hd h.exists.choose_spec).symm⟩

/-- The finite oriented endpoint chain of a sum of Lipschitz arcs. -/
noncomputable def torusArcGeneratedEndpoint (basis : LatticeBasis) :
    torusArcGeneratedOneChains basis →+ (Torus basis →₀ ℤ) where
  toFun := arcEndpointChain
  map_zero' := (arcEndpointChain_eq_iff _ _).mpr (fun ψ _ => by simp)
  map_add' U V := (arcEndpointChain_eq_iff _ _).mpr (by
    intro ψ hψ
    let ω : ContinuousOneForm basis := ⟨testDerivative ψ, continuous_testDerivative hψ⟩
    let _ := U.property.isFiniteMeasure_variation
    let _ := V.property.isFiniteMeasure_variation
    change vectorMeasureOneFormEval (U.val + V.val) ω = _
    rw [vectorMeasureOneFormEval_add U.val V.val ω.continuous.measurable ω.norm_coe_le_norm]
    change vectorMeasureOneFormEval U.val (testDerivative ψ) +
      vectorMeasureOneFormEval V.val (testDerivative ψ) = _
    rw [
      (arcEndpointChain_eq_iff U _).mp rfl ψ hψ, (arcEndpointChain_eq_iff V _).mp rfl ψ hψ, map_add])

theorem torusArcGeneratedEndpoint_polyhedral (P : torusPolyhedralOneChains basis) :
    torusArcGeneratedEndpoint basis ⟨P.val, arcGeneratedMeasure_of_torusPolyhedralOneChain P⟩ =
      torusPolyhedralEndpoint basis P :=
  (arcEndpointChain_eq_iff _ _).mpr (torusPolyhedralEndpoint_spec P)

/-- An oriented arc contributes its terminal endpoint minus its initial endpoint. -/
theorem torusArcGeneratedEndpoint_arc (x : Plane) {a b : Torus basis} (γ : Path a b)
    (hx : (x : Torus basis) = a) {K : ℝ≥0} (hγ : LipschitzWith K γ)
    (hU : ArcGeneratedMeasure (univ : Set (Torus basis)) (torusPathVectorMeasure x γ hx)) :
    torusArcGeneratedEndpoint basis ⟨_, hU⟩ = Finsupp.single b 1 - Finsupp.single a 1 := by
  apply (arcEndpointChain_eq_iff _ _).mpr
  intro ψ hψ
  simpa only [map_sub, endpointEval_single, one_zsmul] using
    vectorMeasureOneFormEval_torusPath_exact x γ hx hγ ψ hψ

/-- The completed endpoint of a simple Lipschitz arc agrees with the endpoint
of the projected chord joining its lifted endpoints. -/
theorem torusAmbientEndpoint_torusArcGeneratedInAmbientCompletion_arc (x : Plane)
    {a b : Torus basis} (γ : Path a b) (hx : (x : Torus basis) = a) {K : ℝ≥0} (hγ : LipschitzWith K γ)
    (hU : ArcGeneratedMeasure (univ : Set (Torus basis)) (torusPathVectorMeasure x γ hx)) :
    letI := torusAmbientPolyhedralFlatGroup basis
    torusAmbientEndpoint basis (torusArcGeneratedInAmbientCompletion basis ⟨_, hU⟩) =
      torusAmbientEndpoint basis
        (torusPolyhedralOneChainModTwo basis (torusPolyhedralSegment basis x (liftTorusPath basis x γ hx 1))) := by
  let _ := torusAmbientPolyhedralFlatGroup basis
  obtain ⟨y, hy, hEnd⟩ := exists_torusDyadicArcChain_ambientLimit x γ hx hγ
  choose u hInt hBound hTrace using fun n => exists_integral_torus_filling_of_arc_sub_dyadicPolygon x γ hx hγ n
  have h : HasTorusAmbientArcApproximation (torusPathVectorMeasure x γ hx) y :=
    ⟨torusDyadicArcChain x γ hx, u, hy, squeeze_zero_norm hBound (tendsto_dyadicArcFillingBound_zero K), hInt, hTrace⟩
  rw [(hasTorusAmbientArcApproximation_torusArcGeneratedInAmbientCompletion ⟨_, hU⟩).unique h]
  exact hEnd

end MinMax.FlatTorus
