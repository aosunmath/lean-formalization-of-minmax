import MinMax.FlatTorus.TorusAmbientEndpointCompletion
import MinMax.FlatTorus.TorusPolygonalArcApproximation
import MinMax.FlatTorus.TorusPolyhedralDensityRecognition

/-! # Ambient flat limits of Lipschitz arc chains -/

namespace MinMax.FlatTorus

open Filter MeasureTheory Metric Set Topology UniformSpace
open scoped NNReal

variable {basis : LatticeBasis}

/-- The area bound for a dyadic Lipschitz arc approximation tends to zero. -/
theorem tendsto_dyadicArcFillingBound_zero (K : ℝ≥0) :
    Tendsto (fun n : ℕ => (K : ℝ)^2 / (4 * (2 : ℝ)^n)) atTop (𝓝 0) := by
  have hPow : Tendsto (fun n : ℕ => (1 / 2 : ℝ)^n) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  have h := hPow.const_mul ((K : ℝ)^2 / 4)
  rw [mul_zero] at h
  convert h using 1
  funext n
  rw [div_pow, one_pow, mul_one_div, div_div]

/-- Polygonal approximants to a common oriented measure are flat-close
when their integer filling errors are small. -/
theorem dist_polyhedral_approximation_le (U : VectorMeasure (Torus basis) Plane)
    (P Q : torusPolyhedralOneChains basis) (u v : Lp ℝ 1 (latticeArea basis))
    (hu : ∀ᵐ q ∂latticeArea basis, ∃ k : ℤ, u q = k)
    (hv : ∀ᵐ q ∂latticeArea basis, ∃ k : ℤ, v q = k)
    (hP : ∀ ω : SmoothTorusOneForm basis, areaDensityBoundary ω.val ω.property u =
      vectorMeasureOneFormEval U ω.val - vectorMeasureOneFormEval P.val ω.val)
    (hQ : ∀ ω : SmoothTorusOneForm basis, areaDensityBoundary ω.val ω.property v =
      vectorMeasureOneFormEval U ω.val - vectorMeasureOneFormEval Q.val ω.val) :
    letI := torusAmbientPolyhedralFlatGroup basis
    dist (torusPolyhedralOneChainModTwo basis P : TorusAmbientFlatChains basis)
      (torusPolyhedralOneChainModTwo basis Q : TorusAmbientFlatChains basis) ≤ ‖u‖ + ‖v‖ := by
  let _ := torusAmbientPolyhedralFlatGroup basis
  rw [Completion.dist_eq]
  have hSub (ω : SmoothTorusOneForm basis) : areaDensityBoundary ω.val ω.property (v - u) =
      vectorMeasureOneFormEval P.val ω.val - vectorMeasureOneFormEval Q.val ω.val := by
    rw [map_sub, hP ω, hQ ω]
    ring
  exact (dist_polyhedralModTwo_le_norm_of_integer_density P Q (v - u) (ae_integerDensity_sub hv hu) hSub).trans
    ((norm_sub_le v u).trans_eq (add_comm _ _))

/-- A Lipschitz torus arc has an ambient flat limit of its dyadic segment
chains. The continuous endpoint operator preserves the endpoints. -/
theorem exists_torusDyadicArcChain_ambientLimit (x : Plane) {a b : Torus basis}
    (γ : Path a b) (hx : (x : Torus basis) = a) {K : ℝ≥0} (hγ : LipschitzWith K γ) :
    letI := torusAmbientPolyhedralFlatGroup basis
    ∃ y : TorusAmbientFlatChains basis,
      Tendsto (fun n => (torusPolyhedralOneChainModTwo basis (torusDyadicArcChain x γ hx n) :
        TorusAmbientFlatChains basis)) atTop (𝓝 y) ∧
      torusAmbientEndpoint basis y = torusAmbientEndpoint basis
        (torusPolyhedralOneChainModTwo basis (torusPolyhedralSegment basis x (liftTorusPath basis x γ hx 1))) := by
  let _ := torusAmbientPolyhedralFlatGroup basis
  let F := torusPolyhedralOneChainModTwo basis
  let P (n : ℕ) := torusDyadicArcChain x γ hx n
  let A (n : ℕ) : TorusAmbientFlatChains basis := F (P n)
  let U := torusPathVectorMeasure x γ hx
  choose u hInt hBound hTrace using fun n => exists_integral_torus_filling_of_arc_sub_dyadicPolygon x γ hx hγ n
  have hLim := tendsto_dyadicArcFillingBound_zero K
  have hCauchy : CauchySeq A := by
    apply Metric.cauchySeq_iff.mpr
    intro ε hε
    obtain ⟨N, hN⟩ := eventually_atTop.mp (hLim.eventually_lt_const (half_pos hε))
    refine ⟨N, fun m hm n hn => ?_⟩
    have hD := dist_polyhedral_approximation_le U (P m) (P n) (u m) (u n)
      (hInt m) (hInt n) (hTrace m) (hTrace n)
    exact hD.trans_lt ((add_lt_add ((hBound m).trans_lt (hN m hm))
      ((hBound n).trans_lt (hN n hn))).trans_eq (by ring))
  obtain ⟨y, hy⟩ := cauchySeq_tendsto_of_complete hCauchy
  let R := torusPolyhedralSegment basis x (liftTorusPath basis x γ hx 1)
  have hE (n : ℕ) : torusAmbientEndpoint basis (A n) = torusAmbientEndpoint basis (F R) := by
    change (torusPolyhedralEndpointQuotientNormed basis).completion (F (P n) : TorusAmbientFlatChains basis) =
      (torusPolyhedralEndpointQuotientNormed basis).completion (F R : TorusAmbientFlatChains basis)
    rw [NormedAddGroupHom.completion_coe, NormedAddGroupHom.completion_coe]
    apply congrArg (fun d : TorusPolyhedralEndpointGroup basis => (d : TorusEndpointFlatChains basis))
    change ((F (P n) : TorusPolyhedralOneChainsModTwo basis) : TorusPolyhedralEndpointGroup basis) =
      (F R : TorusPolyhedralEndpointGroup basis)
    apply QuotientAddGroup.eq_iff_sub_mem.mpr
    change torusPolyhedralEndpointModTwo basis (F (P n) - F R) = 0
    dsimp only [P]
    rw [map_sub, torusPolyhedralEndpointModTwo_mk, torusPolyhedralEndpointModTwo_mk,
      endpoint_torusDyadicArcChain]
    have hR : torusPolyhedralEndpoint basis R = Finsupp.single b 1 - Finsupp.single a 1 := by
      change torusPolyhedralEndpoint basis ⟨_, _⟩ = _
      rw [torusPolyhedralEndpoint_segment, coe_liftTorusPath_one, hx]
    rw [hR, sub_self]
  have hConst : Tendsto (fun n => torusAmbientEndpoint basis (A n)) atTop
      (𝓝 (torusAmbientEndpoint basis (F R))) := by
    simp_rw [hE]
    exact tendsto_const_nhds
  exact ⟨y, hy, tendsto_nhds_unique ((torusAmbientEndpoint basis).continuous.continuousAt.tendsto.comp hy) hConst⟩

end MinMax.FlatTorus
