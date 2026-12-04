import MinMax.FlatTorus.AffineAmbientPolyhedralFlatAction
import MinMax.FlatTorus.AffinePolyhedralEndpoints
import MinMax.FlatTorus.TorusAmbientCyclesRectifiable
import MinMax.FlatTorus.TorusOrientedRectifiableFlatCompactness
import MinMax.FlatTorus.TorusRectifiableCycleParityRigidity

/-! # Affine pushforward of closed rectifiable torus currents -/

namespace MinMax.FlatTorus.AffineTorusAction

open Filter MeasureTheory Set Topology

variable {G : Type*} [Group G] {basis : LatticeBasis} (A : AffineTorusAction G basis)

attribute [local instance] torusAmbientPolyhedralFlatGroup

/-- A torus polyhedral current has a rectifiable presentation with the same mod-two class. -/
theorem exists_rectifiable_presentation_of_polyhedral (P : torusPolyhedralOneChains basis) :
    ∃ R : TorusIntegerRectifiableOne basis, R.toVectorMeasure = P.val ∧
      R.modTwoClass = (torusPolyhedralOneChainModTwo basis P : TorusAmbientFlatChains basis) := by
  obtain ⟨R, hR⟩ := torusPolyhedralOneChains_le_integerRectifiable P.property
  have h : R.toRectifiableMeasure = ⟨P.val, torusPolyhedralOneChains_le_integerRectifiable P.property⟩ :=
    Subtype.ext hR
  refine ⟨R, hR, ?_⟩
  rw [← torusIntegerRectifiableOneReduction_of_presentation, h]
  exact (torusIntegerRectifiableOneReduction_eq_of_embeddedArcSpan P.val
    (torusPolyhedralOneChains_le_embeddedArcMeasures P.property)).trans
    (torusArcGeneratedInAmbientCompletion_polyhedral P)

/-- An affine isometry pushes a closed oriented rectifiable current to a
closed rectifiable current, and reduction modulo two commutes with the push. -/
theorem exists_rectifiableCycle_push (g : G) (R : TorusIntegerRectifiableOne basis)
    (hR : HasTorusFiniteOrientedBoundary R.toVectorMeasure 0) :
    ∃ S : TorusIntegerRectifiableOne basis,
      S.toVectorMeasure = A.pushVectorMeasure g R.toVectorMeasure ∧
      HasTorusFiniteOrientedBoundary S.toVectorMeasure 0 ∧
      S.modTwoClass = A.pushAmbientFlatChain g R.modTwoClass := by
  obtain ⟨P, hEnd, hMass, hWeak⟩ := R.exists_strict_polyhedral_approximation 0 hR
  choose E hE hEclass using fun n => exists_rectifiable_presentation_of_polyhedral (P n)
  have hEC (n : ℕ) : HasTorusFiniteOrientedBoundary (E n).toVectorMeasure 0 := by
    rw [hE n, ← hEnd n]
    exact torusPolyhedralEndpoint_spec (P n)
  obtain ⟨B, hB⟩ := hMass.bddAbove_range
  have hEMass (n : ℕ) : (E n).toVectorMeasure.variation.real univ ≤ B := by
    rw [hE n]
    exact hB (mem_range_self n)
  have hEWeak (ω : ContinuousOneForm basis) (hω : ContDiff ℝ 1 (fun p : Plane => ω (p : Torus basis))) :
      Tendsto (fun n => vectorMeasureOneFormEval (E n).toVectorMeasure ω) atTop
        (𝓝 (vectorMeasureOneFormEval R.toVectorMeasure ω)) := by
    simpa only [hE] using hWeak ⟨ω, hω⟩
  have hEFlat := tendsto_modTwoClass_of_orientedRectifiableFlatNorm E R
    (tendsto_orientedRectifiableFlatNorm_of_weak_fixed_endpoints E R 0 hEC hEMass hEWeak)
  let W (n : ℕ) := A.pushPolyhedralOneChain g (P n)
  choose F hF hFclass using fun n => exists_rectifiable_presentation_of_polyhedral (W n)
  have hFC (n : ℕ) : HasTorusFiniteOrientedBoundary (F n).toVectorMeasure 0 := by
    rw [hF n]
    have h : torusPolyhedralEndpoint basis (W n) = 0 := by
      change torusPolyhedralEndpoint basis (A.pushPolyhedralOneChain g (P n)) = 0
      rw [A.endpoint_pushPolyhedralOneChain, hEnd n, Finsupp.mapDomain_zero]
    rw [← h]
    exact torusPolyhedralEndpoint_spec (W n)
  have hFMass (n : ℕ) : (F n).toVectorMeasure.variation.real univ ≤ B := by
    rw [hF n, show W n = A.pushPolyhedralOneChain g (P n) from rfl,
      A.mass_pushPolyhedralOneChain, ← hE n]
    exact hEMass n
  have hFWeak (ω : ContinuousOneForm basis) (hω : ContDiff ℝ 1 (fun p : Plane => ω (p : Torus basis))) :
      Tendsto (fun n => vectorMeasureOneFormEval (F n).toVectorMeasure ω) atTop
        (𝓝 (vectorMeasureOneFormEval (A.pushVectorMeasure g R.toVectorMeasure) ω)) := by
    have hEval (n : ℕ) : vectorMeasureOneFormEval (F n).toVectorMeasure ω =
        vectorMeasureOneFormEval (E n).toVectorMeasure (A.pullbackOneForm g ω) := by
      rw [hF n, hE n]
      exact A.vectorMeasureOneFormEval_pushVectorMeasure g (P n).val ω
    simpa only [hEval, A.vectorMeasureOneFormEval_pushVectorMeasure g R.toVectorMeasure ω] using
      hEWeak (A.pullbackOneForm g ω) (A.contDiff_pullbackOneForm g ⟨ω, hω⟩)
  have hPushClass (n : ℕ) : (F n).modTwoClass = A.pushAmbientFlatChain g (E n).modTwoClass := by
    rw [hFclass n, hEclass n, A.pushAmbientFlatChain_coe, A.pushPolyhedralOneChainModTwo_mk]
  obtain ⟨S, k, _, hk, hS, _, _, hSubWeak, _, _, hSubFlat⟩ :=
    exists_subseq_rectifiableCycles_with_integral_flatFillings F hFC hFMass
  let _ := A.finiteVariation_pushVectorMeasure g R.toVectorMeasure
  refine ⟨S, ?_, hS, ?_⟩
  · apply torusVectorMeasure_ext_of_smooth_tests
    intro ω hω
    exact tendsto_nhds_unique (hSubWeak ω) ((hFWeak ω hω).comp hk.tendsto_atTop)
  · have hFflat : Tendsto (fun n => (F n).modTwoClass) atTop
        (𝓝 (A.pushAmbientFlatChain g R.modTwoClass)) := by
      simpa only [hPushClass, Function.comp_def] using
        ((A.pushAmbientFlatChain g).continuous.tendsto _).comp hEFlat
    exact tendsto_nhds_unique hSubFlat (hFflat.comp hk.tendsto_atTop)

/-- If an ambient class is invariant under an affine isometry, so is the
variation measure of every mass-attaining closed rectifiable representative. -/
theorem variation_pushVectorMeasure_eq_of_ambientMass_minimal (g : G)
    (R : TorusIntegerRectifiableOne basis) (hR : HasTorusFiniteOrientedBoundary R.toVectorMeasure 0)
    (hInv : A.pushAmbientFlatChain g R.modTwoClass = R.modTwoClass)
    (hMass : R.toVectorMeasure.variation.real univ ≤ sInf {b | HasTorusAmbientMassBound R.modTwoClass b}) :
    (A.pushVectorMeasure g R.toVectorMeasure).variation = R.toVectorMeasure.variation := by
  obtain ⟨S, hS, hSC, hClass⟩ := A.exists_rectifiableCycle_push g R hR
  rw [hInv] at hClass
  have hSMass : S.toVectorMeasure.variation.real univ ≤ sInf {b | HasTorusAmbientMassBound S.modTwoClass b} := by
    rw [hClass, hS, Measure.real_def, A.variation_pushVectorMeasure,
      Measure.map_apply (A.smulHomeomorph g).continuous.measurable MeasurableSet.univ, preimage_univ]
    exact hMass
  rw [← hS, S.variation_eq_restrict_oddCarrier_of_ambientMass_minimal hSMass,
    R.variation_eq_restrict_oddCarrier_of_ambientMass_minimal hMass]
  exact Measure.restrict_congr_set (oddCarrier_ae_eq_of_modTwoClass_eq_of_same_endpoints S R 0 hSC hR hClass)

end MinMax.FlatTorus.AffineTorusAction
