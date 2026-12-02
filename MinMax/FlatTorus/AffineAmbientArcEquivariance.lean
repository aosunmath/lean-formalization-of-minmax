import MinMax.FlatTorus.AffineAmbientPolyhedralFlatAction
import MinMax.FlatTorus.AffineInessentialCarriers
import MinMax.FlatTorus.TorusArcGeneratedAmbient

/-! # Equivariance of geometric arc chains in the ambient flat completion -/

namespace MinMax.FlatTorus.AffineTorusAction

open Filter MeasureTheory Set Topology UniformSpace

variable {G : Type*} [Group G] {basis : LatticeBasis} (A : AffineTorusAction G basis)

/-- An affine image of a finite oriented arc chain is again a finite arc chain. -/
noncomputable def pushArcGeneratedOneChain (g : G) :
    torusArcGeneratedOneChains basis →+ torusArcGeneratedOneChains basis where
  toFun U := ⟨A.pushVectorMeasure g U.val, (A.arcGeneratedMeasure_pushVectorMeasure g U.property).mono (subset_univ _)⟩
  map_zero' := Subtype.ext (map_zero (A.pushVectorMeasure g))
  map_add' U V := Subtype.ext (map_add (A.pushVectorMeasure g) U.val V.val)

/-- Every ambient approximation by polyhedral arcs transports under any affine isometry. -/
theorem hasTorusAmbientArcApproximation_push (g : G) (U : VectorMeasure (Torus basis) Plane)
    [IsFiniteMeasure U.variation] {y : TorusAmbientFlatChains basis} (hy : HasTorusAmbientArcApproximation U y) :
    letI := torusAmbientPolyhedralFlatGroup basis
    HasTorusAmbientArcApproximation (A.pushVectorMeasure g U) (A.pushAmbientFlatChain g y) := by
  let _ := torusAmbientPolyhedralFlatGroup basis
  obtain ⟨P, u, hP, hu, hInt, hTrace⟩ := hy
  let δ := LinearMap.det (A.linear g).toLinearMap
  let L : Lp ℝ 1 (latticeArea basis) →ₗᵢ[ℝ] Lp ℝ 1 (latticeArea basis) :=
    Lp.compMeasurePreservingₗᵢ ℝ (A.smulHomeomorph g⁻¹) (A.measurePreserving_flatArea_torusMulAction g⁻¹)
  have hδ : δ = 1 ∨ δ = -1 := det_isometry_eq_one_or_neg_one (A.linear g)
  refine ⟨fun n => A.pushPolyhedralOneChain g (P n), fun n => A.transportDensity g δ (u n), ?_, ?_, ?_, ?_⟩
  · have hEq : (fun n => (torusPolyhedralOneChainModTwo basis (A.pushPolyhedralOneChain g (P n)) :
        TorusAmbientFlatChains basis)) = A.pushAmbientFlatChain g ∘
          (fun n => (torusPolyhedralOneChainModTwo basis (P n) : TorusAmbientFlatChains basis)) := by
      funext n
      change _ = A.pushAmbientFlatChain g (torusPolyhedralOneChainModTwo basis (P n))
      rw [A.pushAmbientFlatChain_coe, A.pushPolyhedralOneChainModTwo_mk]
    rw [hEq]
    exact (A.pushAmbientFlatChain g).continuous.continuousAt.tendsto.comp hP
  · have hL : Tendsto (fun n => L (u n)) atTop (𝓝 0) := by
      change Tendsto (L ∘ u) atTop (𝓝 0)
      rw [← L.map_zero]
      exact L.continuous.continuousAt.tendsto.comp hu
    change Tendsto (fun n => δ • L (u n)) atTop (𝓝 0)
    simpa only [smul_zero] using hL.const_smul δ
  · intro n
    have hmp := A.measurePreserving_flatArea_torusMulAction g⁻¹
    filter_upwards [A.ae_transportDensity g δ (u n), hmp.quasiMeasurePreserving.ae (hInt n)] with x hx ⟨k, hk⟩
    change u n (A.smulHomeomorph g⁻¹ x) = (k : ℝ) at hk
    rcases hδ with h | h
    · exact ⟨k, by rw [hx, hk, h, one_mul]⟩
    · exact ⟨-k, by rw [hx, hk, h, neg_one_mul, Int.cast_neg]⟩
  · intro n ω
    have hδ₂ : δ * δ = 1 := by rcases hδ with h | h <;> rw [h] <;> norm_num
    change areaDensityBoundary ω.val ω.property (A.transportDensity g δ (u n)) =
      vectorMeasureOneFormEval (A.pushVectorMeasure g U) ω.val -
        vectorMeasureOneFormEval (A.pushVectorMeasure g (P n).val) ω.val
    rw [A.transportDensity_boundary, show δ * LinearMap.det (A.linear g).toLinearMap = 1 from hδ₂, one_mul,
      hTrace n (A.pullbackSmoothOneForm g ω), A.vectorMeasureOneFormEval_pushVectorMeasure,
      A.vectorMeasureOneFormEval_pushVectorMeasure]
    rfl

/-- The map from oriented arc chains to mod-two ambient flat chains is affine-equivariant. -/
theorem torusArcGeneratedInAmbientCompletion_push (g : G) (U : torusArcGeneratedOneChains basis) :
    letI := torusAmbientPolyhedralFlatGroup basis
    torusArcGeneratedInAmbientCompletion basis (A.pushArcGeneratedOneChain g U) =
      A.pushAmbientFlatChain g (torusArcGeneratedInAmbientCompletion basis U) := by
  let _ := torusAmbientPolyhedralFlatGroup basis
  let _ := U.property.isFiniteMeasure_variation
  exact (hasTorusAmbientArcApproximation_torusArcGeneratedInAmbientCompletion (A.pushArcGeneratedOneChain g U)).unique
    (A.hasTorusAmbientArcApproximation_push g U.val
      (hasTorusAmbientArcApproximation_torusArcGeneratedInAmbientCompletion U))

end MinMax.FlatTorus.AffineTorusAction
