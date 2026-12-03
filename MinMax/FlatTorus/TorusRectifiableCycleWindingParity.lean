import MinMax.FlatTorus.TorusAmbientWindingSeparation
import MinMax.FlatTorus.TorusRectifiableCycleLoopDecomposition

/-! # Winding and the ambient mod-two class of a rectifiable cycle -/

namespace MinMax.FlatTorus

open MeasureTheory Set UniformSpace

variable {basis : LatticeBasis}

attribute [local instance] torusAmbientPolyhedralFlatGroup

set_option maxHeartbeats 1000000 in
/-- A relative integer density expresses the ambient mod-two class of a
rectifiable torus cycle as its lattice reference plus the binary boundary. -/
theorem TorusIntegerRectifiableOne.modTwoClass_eq_reference_add_boundary
    (R : TorusIntegerRectifiableOne basis) (z : lattice basis) (hz : R.toVectorMeasure univ = (z : Plane))
    (u : torusIntegerAreaDensities basis) (hu : HasTorusRelativeDensity R.toVectorMeasure u.val) :
    R.modTwoClass = (torusPolyhedralOneChainModTwo basis (torusPolyhedralLatticeReference basis z) :
      TorusAmbientFlatChains basis) + torusIntegerDensityAmbientBoundary basis u := by
  let P := torusPolyhedralLatticeReference basis z
  let P' : torusIntegerRectifiableOneMeasures basis := ⟨P.val, torusPolyhedralOneChains_le_integerRectifiable P.property⟩
  let B := R.toRectifiableMeasure - P'
  obtain ⟨W, hW⟩ := B.property
  have hTrace (ω : SmoothTorusOneForm basis) : areaDensityBoundary ω.val ω.property u.val =
      vectorMeasureOneFormEval W.toVectorMeasure ω.val := by
    rw [hW]
    change _ = vectorMeasureOneFormEval (R.toVectorMeasure - P.val) ω.val
    rw [vectorMeasureOneFormEval_sub, hu.2 ω.val ω.property, hz]
    exact congrArg (vectorMeasureOneFormEval R.toVectorMeasure ω.val - ·)
      (eval_torusPolyhedralLatticeReference z ω.val).symm
  let ρ := torusIntegerRectifiableOneReduction basis
  have hB : ρ B = torusIntegerDensityAmbientBoundary basis u := by
    rw [show B = W.toRectifiableMeasure from Subtype.ext hW.symm]
    exact (torusIntegerRectifiableOneReduction_of_presentation W).trans
      (W.modTwoClass_eq_integerDensityAmbientBoundary u hTrace)
  have hP : ρ P' = (torusPolyhedralOneChainModTwo basis P : TorusAmbientFlatChains basis) :=
    (torusIntegerRectifiableOneReduction_eq_of_embeddedArcSpan P.val
      (torusPolyhedralOneChains_le_embeddedArcMeasures P.property)).trans
      (torusArcGeneratedInAmbientCompletion_polyhedral P)
  change ρ (R.toRectifiableMeasure - P') = _ at hB
  rw [map_sub, torusIntegerRectifiableOneReduction_of_presentation, hP] at hB
  change R.modTwoClass = (torusPolyhedralOneChainModTwo basis P : TorusAmbientFlatChains basis) +
    torusIntegerDensityAmbientBoundary basis u
  exact (sub_eq_iff_eq_add.mp hB).trans (add_comm _ _)

/-- In even winding the ambient mod-two class is the boundary of the
parity of the relative density. -/
theorem TorusIntegerRectifiableOne.modTwoClass_eq_boundary_of_even_winding
    (R : TorusIntegerRectifiableOne basis) (w : lattice basis)
    (hw : R.toVectorMeasure univ = (w : Plane) + (w : Plane))
    (u : torusIntegerAreaDensities basis) (hu : HasTorusRelativeDensity R.toVectorMeasure u.val) :
    R.modTwoClass = torusIntegerDensityAmbientBoundary basis u := by
  have h := R.modTwoClass_eq_reference_add_boundary (w + w) hw u hu
  rwa [map_add, map_add, add_self_torusPolyhedralOneChainsModTwo, Completion.coe_zero, zero_add] at h

/-- A closed oriented integer rectifiable torus current reduces to a
completed mod-two boundary exactly when its lattice winding is even. -/
theorem TorusIntegerRectifiableOne.modTwoClass_mem_ambientBoundary_iff_even_winding
    (R : TorusIntegerRectifiableOne basis) (hR : HasTorusFiniteOrientedBoundary R.toVectorMeasure 0) :
    R.modTwoClass ∈ range (torusIndicatorBoundaryInAmbientCompletion basis) ↔
      ∃ w : lattice basis, R.toVectorMeasure univ = (w : Plane) + (w : Plane) := by
  obtain ⟨hz, u, hu⟩ := R.exists_relativeDensity_of_cycle hR
  let z : lattice basis := ⟨R.toVectorMeasure univ, hz⟩
  let U : torusIntegerAreaDensities basis := ⟨u, hu.1⟩
  let P := torusPolyhedralLatticeReference basis z
  let c := torusPolyhedralOneChainModTwo basis P
  let b := torusIntegerDensityAmbientBoundary basis U
  have hEq : R.modTwoClass = (c : TorusAmbientFlatChains basis) + b :=
    R.modTwoClass_eq_reference_add_boundary z rfl U hu
  have hb : b ∈ range (torusIndicatorBoundaryInAmbientCompletion basis) :=
    ⟨IndicatorFilling.project _ (densityParityFilling U.val U.property), rfl⟩
  constructor
  · intro hm
    have hRef : (c : TorusAmbientFlatChains basis) ∈ range (torusIndicatorBoundaryInAmbientCompletion basis) := by
      rw [← coe_torusAmbientBoundarySubgroup] at hm hb ⊢
      have hSub := (torusAmbientBoundarySubgroup basis).sub_mem hm hb
      rwa [hEq, add_sub_cancel_right] at hSub
    have hEnd : torusPolyhedralEndpoint basis P = 0 := torusPolyhedralEndpoint_latticeReference z
    have hc : torusPolyhedralEndpointModTwo basis c = 0 := by
      rw [show c = torusPolyhedralOneChainModTwo basis P from rfl, torusPolyhedralEndpointModTwo_mk, hEnd, map_zero]
    obtain ⟨w, hw⟩ := (mem_range_torusPolyhedralBoundaryInclusion_iff_even_winding P hEnd).mp
      (mem_range_torusPolyhedralBoundaryInclusion_of_ambientBoundary c hc hRef)
    refine ⟨w, ?_⟩
    rw [show R.toVectorMeasure univ = (z : Plane) from rfl, ← totalVector_torusPolyhedralLatticeReference]
    exact hw
  · rintro ⟨w, hw⟩
    rw [R.modTwoClass_eq_boundary_of_even_winding w hw U hu]
    exact hb

end MinMax.FlatTorus
