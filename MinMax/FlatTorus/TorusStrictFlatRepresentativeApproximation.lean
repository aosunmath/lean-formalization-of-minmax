import MinMax.FlatTorus.TorusStrictPolyhedralApproximation

/-! # Flat convergence from strict rectifiable approximation -/

namespace MinMax.FlatTorus

open MeasureTheory Set

variable {basis : LatticeBasis}

attribute [local instance] torusAmbientPolyhedralFlatGroup

/-- An oriented decomposition by a rectifiable remainder and an integer
density bounds the completed mod-two flat distance by their masses. -/
theorem ambientFlatDist_le_of_oriented_rectifiable_decomposition
    (R : TorusIntegerRectifiableOne basis) (P : torusPolyhedralOneChains basis)
    (E : torusIntegerRectifiableOneMeasures basis) (u : torusIntegerAreaDensities basis)
    (h : ∀ ω : SmoothTorusOneForm basis, vectorMeasureOneFormEval R.toVectorMeasure ω.val -
      vectorMeasureOneFormEval P.val ω.val = vectorMeasureOneFormEval E.val ω.val +
        areaDensityBoundary ω.val ω.property u.val) :
    dist R.modTwoClass (torusPolyhedralOneChainModTwo basis P : TorusAmbientFlatChains basis) ≤
      E.val.variation.real univ + ‖u.val‖ := by
  let P' : torusIntegerRectifiableOneMeasures basis := ⟨P.val, torusPolyhedralOneChains_le_integerRectifiable P.property⟩
  let B := R.toRectifiableMeasure - P'
  let Z := B - E
  have hB : IsFiniteMeasure (R.toVectorMeasure - P.val).variation := by
    obtain ⟨Q, hQ⟩ := B.property
    change Q.toVectorMeasure = R.toVectorMeasure - P.val at hQ
    rw [← hQ]
    infer_instance
  let _ := hB
  obtain ⟨W, hW⟩ := Z.property
  have hTrace (ω : SmoothTorusOneForm basis) : areaDensityBoundary ω.val ω.property u.val =
      vectorMeasureOneFormEval W.toVectorMeasure ω.val := by
    rw [hW]
    change _ = vectorMeasureOneFormEval ((R.toVectorMeasure - P.val) - E.val) ω.val
    rw [vectorMeasureOneFormEval_sub, vectorMeasureOneFormEval_sub, h ω]
    ring
  let ρ := torusIntegerRectifiableOneReduction basis
  let b := torusIntegerDensityAmbientBoundary basis u
  have hZ : ρ Z = b := by
    rw [show Z = W.toRectifiableMeasure from Subtype.ext hW.symm]
    exact (torusIntegerRectifiableOneReduction_of_presentation W).trans
      (W.modTwoClass_eq_integerDensityAmbientBoundary u hTrace)
  have hP : ρ P' = (torusPolyhedralOneChainModTwo basis P : TorusAmbientFlatChains basis) := by
    exact (torusIntegerRectifiableOneReduction_eq_of_embeddedArcSpan P.val
      (torusPolyhedralOneChains_le_embeddedArcMeasures P.property)).trans
      (torusArcGeneratedInAmbientCompletion_polyhedral P)
  have hEq : R.modTwoClass - (torusPolyhedralOneChainModTwo basis P : TorusAmbientFlatChains basis) = ρ E + b := by
    change ρ (R.toRectifiableMeasure - P' - E) = b at hZ
    rw [map_sub, map_sub, torusIntegerRectifiableOneReduction_of_presentation, hP] at hZ
    rw [← hZ]
    abel
  rw [dist_eq_norm, hEq]
  exact (norm_add_le _ _).trans (add_le_add (norm_torusIntegerRectifiableOneReduction_le_mass E)
    (norm_torusIntegerDensityAmbientBoundary_le u))

/-- For a rectifiable torus current with finite signed endpoints, the
polyhedral approximations may be chosen close in the ambient flat metric
while preserving endpoints and controlling oriented mass. -/
theorem TorusIntegerRectifiableOne.exists_polyhedral_approximation_exact_endpoint_and_flat_error
    (R : TorusIntegerRectifiableOne basis) (d : Torus basis →₀ ℤ)
    (hR : HasTorusFiniteOrientedBoundary R.toVectorMeasure d) {ε : ℝ} (hε : 0 < ε) :
    ∃ P : torusPolyhedralOneChains basis, torusPolyhedralEndpoint basis P = d ∧
      P.val.variation.real univ < R.toVectorMeasure.variation.real univ + ε ∧
      dist R.modTwoClass (torusPolyhedralOneChainModTwo basis P : TorusAmbientFlatChains basis) < ε := by
  obtain ⟨P, E, u, hEnd, hMass, hE, hu, hTrace⟩ := R.exists_polyhedral_approximation_exact_endpoint d hR (half_pos hε)
  refine ⟨P, hEnd, hMass.trans_le (by linarith), ?_⟩
  exact (ambientFlatDist_le_of_oriented_rectifiable_decomposition R P E u hTrace).trans_lt (by linarith)

end MinMax.FlatTorus
