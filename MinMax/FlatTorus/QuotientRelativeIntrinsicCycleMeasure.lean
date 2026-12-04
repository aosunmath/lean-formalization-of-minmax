import MinMax.FlatTorus.QuotientRelativeIntrinsicBoundaryMeasure
import MinMax.FlatTorus.TorusPolyhedralModTwoOrientations

/-! # Intrinsic measures of finite-mass relative cycles -/

namespace MinMax.FlatTorus.AffineTorusAction

open Filter MeasureTheory Set UniformSpace
open scoped ENNReal symmDiff

variable {G : Type*} [Group G] [Fintype G] {basis : LatticeBasis} (A : AffineTorusAction G basis)

attribute [local instance] torusAmbientPolyhedralFlatGroup

private theorem exists_intrinsicCarrier_of_relativePolyhedralCycle
    (hEffective : ∀ g : G, A.linear g = 1 → A.translation g = 0 → g = 1)
    (p : A.RelativePolyhedralOneChains) (hp : A.relativePolyhedralBoundaryOne p = 0) :
    letI := A.torusMulAction
    letI := A.orbitMetric
    ∃ (T : Set (TorusOrbit G basis)) (R : TorusIntegerRectifiableOne basis),
      MeasurableSet T ∧ A.HasQuotientRegularCarrierClass T (p : Completion A.RelativePolyhedralOneChains) ∧
      HasTorusFiniteOrientedBoundary R.toVectorMeasure 0 ∧
      R.modTwoClass = A.relativePolyhedralTransferOneCompletion (p : Completion A.RelativePolyhedralOneChains) ∧
      R.oddCarrier =ᵐ[(μH[1] : Measure (Torus basis))] torusOrbitProjection G basis ⁻¹' T := by
  let _ := A.torusMulAction
  let _ := A.orbitMetric
  obtain ⟨T, hT, _, hTC, _, hTVar⟩ :=
    A.exists_hasQuotientRegularCarrierClass_relativePolyhedralVariation_and_ambientVariation hEffective p
  let x := A.relativePolyhedralTransferOne p
  have hRE : A.relativeEndpointCompletion (p : Completion A.RelativePolyhedralOneChains) = 0 :=
    (A.relativeEndpointCompletion_eq_zero_iff _).mpr (subset_closure ⟨p, hp, rfl⟩)
  have hE0 := A.torusAmbientEndpoint_relativePolyhedralTransferOneCompletion_eq_zero _ hRE
  rw [A.relativePolyhedralTransferOneCompletion_coe] at hE0
  have hEnd : torusPolyhedralEndpointModTwo basis x = 0 := (torusAmbientEndpoint_polyhedral_eq_zero_iff x).mp hE0
  obtain ⟨U, hU, hUV⟩ := exists_torusPolyhedralModTwoVariation_realization x
  obtain ⟨V, hVE, hV, hVM⟩ := exists_closed_polyhedral_reorientation_le_mass U (hU.symm ▸ hEnd)
  have hClass : torusPolyhedralOneChainModTwo basis V = x := hV.trans hU
  have hVar : V.val.variation = torusPolyhedralModTwoVariation x := by
    symm
    have hLe := torusPolyhedralModTwoVariation_le x V hClass
    apply Measure.eq_of_le_of_measure_univ_eq hLe
    apply le_antisymm (hLe univ)
    apply (ENNReal.toReal_le_toReal (measure_ne_top _ _) (measure_ne_top _ _)).mp
    change V.val.variation.real univ ≤ (torusPolyhedralModTwoVariation x).real univ
    rwa [hUV] at hVM
  obtain ⟨R, hR, hRClass⟩ := exists_rectifiable_presentation_of_polyhedral V
  have hRC : HasTorusFiniteOrientedBoundary R.toVectorMeasure 0 := by
    rw [hR, ← hVE]
    exact torusPolyhedralEndpoint_spec V
  let E := torusOrbitProjection G basis ⁻¹' T
  let μ := (μH[1] : Measure (Torus basis))
  have hRVar : R.toVectorMeasure.variation = μ.restrict E := by rw [hR, hVar]; exact hTVar
  have hE : MeasurableSet E := hT.preimage (continuous_torusOrbitProjection G basis).measurable
  have hEL : μ E < ∞ := by
    rw [← Measure.restrict_apply_univ, ← hRVar]
    exact measure_lt_top _ _
  have hRect := (hTC.transfer A).arcRectifiableCarrier
  obtain ⟨w, hw⟩ := hRect.exists_rectifiableOrientation hE
  let _ : IsFiniteMeasure (μ.restrict E) := ⟨by rwa [Measure.restrict_apply_univ]⟩
  let Q : TorusIntegerRectifiableOne basis := ⟨E, hE, hEL, hRect, fun _ => 1, measurable_const, w, hw, by
    simp only [Int.cast_one, one_smul]
    exact Integrable.of_bound hw.measurable.aestronglyMeasurable 1 (Eventually.of_forall fun q => (hw.unit q).le)⟩
  have hQV : Q.toVectorMeasure.variation = μ.restrict E := by
    rw [Q.variation_toVectorMeasure]
    change (μ.restrict E).withDensity (fun _ => ((1 : ℤ).natAbs : ℝ≥0∞)) = _
    simp only [Int.natAbs_one, Nat.cast_one]
    exact withDensity_one
  have hQOdd : Q.oddCarrier = E := by ext q; simp [Q, TorusIntegerRectifiableOne.oddCarrier, oddMultiplicityCarrier]
  have hROdd := R.oddCarrier_ae_eq_of_variation_eq Q (hRVar.trans hQV.symm)
  rw [hQOdd] at hROdd
  refine ⟨T, R, hT, hTC, hRC, ?_, hROdd⟩
  rw [hRClass, hClass, A.relativePolyhedralTransferOneCompletion_coe]

/-- A completed relative cycle with finite-mass transfer has an intrinsic
representative whose length is its exact relative mass. The full lift gives
the odd carrier of a mass-attaining torus transfer representative. -/
theorem exists_intrinsic_quotientRelativeCycleCarrier
    (hEffective : ∀ g : G, A.linear g = 1 → A.translation g = 0 → g = 1)
    (x : Completion A.RelativePolyhedralOneChains) (hx : x ∈ A.completedRelativeCycles)
    {B : ℝ} (hB : HasTorusAmbientMassBound (A.relativePolyhedralTransferOneCompletion x) B) :
    letI := A.torusMulAction
    letI := A.orbitMetric
    ∃ (T : Set (TorusOrbit G basis)) (R : TorusIntegerRectifiableOne basis),
      MeasurableSet T ∧ A.HasQuotientRegularCarrierClass T x ∧
      HasTorusFiniteOrientedBoundary R.toVectorMeasure 0 ∧
      R.modTwoClass = A.relativePolyhedralTransferOneCompletion x ∧
      R.toVectorMeasure.variation.real univ = sInf {b | HasTorusAmbientMassBound R.modTwoClass b} ∧
      A.normalizedOrbitMeasure R.toVectorMeasure.variation = (μH[1] : Measure (TorusOrbit G basis)).restrict T ∧
      (∀ D : ℝ, A.HasRelativePolyhedralMassBound x D ↔ (μH[1] : Measure (TorusOrbit G basis)).real T ≤ D) := by
  let _ := A.torusMulAction
  let _ := A.orbitMetric
  obtain ⟨p, y, hp, hX⟩ := A.exists_finitePerimeterBoundary_add_polyhedralCycle hEffective x hx hB
  obtain ⟨T, W, hT, hTC, hW, hWClass, _, hWOdd⟩ :=
    A.exists_intrinsic_quotientRelativeBoundaryCarrier_with_transfer hEffective y
  obtain ⟨S, V, hS, hSC, hV, hVClass, hVOdd⟩ :=
    A.exists_intrinsicCarrier_of_relativePolyhedralCycle hEffective p hp
  obtain ⟨U, hU, hUOdd, hUClass⟩ := W.exists_add V
  let K := A.relativePolyhedralTransferOneCompletion
  have hUC : HasTorusFiniteOrientedBoundary U.toVectorMeasure 0 := by
    intro ψ hψ
    let ω : ContinuousOneForm basis := ⟨testDerivative ψ, continuous_testDerivative hψ⟩
    change vectorMeasureOneFormEval U.toVectorMeasure ω = _
    rw [hU, vectorMeasureOneFormEval_add _ _ ω.continuous.measurable ω.norm_coe_le_norm]
    change vectorMeasureOneFormEval W.toVectorMeasure (testDerivative ψ) +
      vectorMeasureOneFormEval V.toVectorMeasure (testDerivative ψ) = _
    rw [hW ψ hψ, hV ψ hψ, map_zero, add_zero]
  have hUK : U.modTwoClass = K x := by rw [hUClass, hWClass, hVClass, ← map_add, hX]
  obtain ⟨R, hR, hRClass, hRMin, _⟩ := exists_rectifiable_cycle_attaining_ambientMass (K x)
    (A.torusAmbientEndpoint_relativePolyhedralTransferOneCompletion_eq_zero x hx) hB
  have hMin : R.toVectorMeasure.variation.real univ = sInf {b | HasTorusAmbientMassBound R.modTwoClass b} := by
    rwa [hRClass]
  let C := T ∆ S
  have hC : MeasurableSet C := hT.symmDiff hS
  have hCC : A.HasQuotientRegularCarrierClass C x := hX ▸ hTC.symmDiff A hT hS hSC
  obtain ⟨hCReg, _⟩ := hCC.exists_lipschitz_cover A
  have hROdd := oddCarrier_ae_eq_of_modTwoClass_eq_of_same_endpoints R U 0 hR hUC (hRClass.trans hUK.symm)
  have hOdd : R.oddCarrier =ᵐ[(μH[1] : Measure (Torus basis))] torusOrbitProjection G basis ⁻¹' C := by
    rw [hUOdd] at hROdd
    exact hROdd.trans (ae_eq_set_symmDiff hWOdd hVOdd)
  obtain ⟨z, hz, _, hMeasure, hMass⟩ :=
    A.exists_relativeRegularCarrier_of_massAttaining_oddCarrier R hMin.le C hC hCReg hOdd
  exact ⟨C, R, hC, hCC, hR, hRClass, hMin, hMeasure, hz.unique A hCC ▸ hMass⟩

/-- On completed relative cycles, transfer scales the relaxed mass by the
number of sheets and detects finiteness of the mass. -/
theorem hasRelativePolyhedralMassBound_iff_transfer
    (hEffective : ∀ g : G, A.linear g = 1 → A.translation g = 0 → g = 1)
    (x : Completion A.RelativePolyhedralOneChains) (hx : x ∈ A.completedRelativeCycles) (B : ℝ) :
    A.HasRelativePolyhedralMassBound x B ↔
      HasTorusAmbientMassBound (A.relativePolyhedralTransferOneCompletion x) ((Fintype.card G : ℝ) * B) := by
  let _ := A.torusMulAction
  let _ := A.orbitMetric
  refine ⟨fun h => h.transfer A, ?_⟩
  intro h
  obtain ⟨T, R, _, _, _, hRClass, hMin, hRM, hMass⟩ :=
    A.exists_intrinsic_quotientRelativeCycleCarrier hEffective x hx h
  have hN : (0 : ℝ) < Fintype.card G := Nat.cast_pos.mpr Fintype.card_pos
  have hLength : (μH[1] : Measure (TorusOrbit G basis)).real T =
      R.toVectorMeasure.variation.real univ / (Fintype.card G : ℝ) := by
    have hEq := congrArg (fun μ : Measure (TorusOrbit G basis) => μ univ) hRM
    rw [A.normalizedOrbitMeasure_apply _ _ MeasurableSet.univ, preimage_univ, Measure.restrict_apply_univ] at hEq
    rw [measureReal_def, ← hEq, ENNReal.toReal_div, ENNReal.toReal_natCast, Nat.card_eq_fintype_card]
    rfl
  have hBound := csInf_le (bddBelow_torusAmbientMassBounds (A.relativePolyhedralTransferOneCompletion x)) h
  rw [hRClass] at hMin
  apply (hMass B).mpr
  rw [hLength, div_le_iff₀ hN, mul_comm B]
  exact hMin.le.trans hBound

/-- Transfer is injective on relative cycles of finite mass. -/
theorem relativePolyhedralTransferOneCompletion_injOn_finiteMassCycles
    (hEffective : ∀ g : G, A.linear g = 1 → A.translation g = 0 → g = 1) :
    InjOn A.relativePolyhedralTransferOneCompletion
      {x | x ∈ A.completedRelativeCycles ∧ ∃ B, A.HasRelativePolyhedralMassBound x B} := by
  let _ := A.torusMulAction
  let _ := A.orbitMetric
  rintro x ⟨hx, B, hB⟩ y ⟨hy, D, hD⟩ he
  obtain ⟨T, R, hT, hTC, hR, hRClass, hRMin, hRM, _⟩ :=
    A.exists_intrinsic_quotientRelativeCycleCarrier hEffective x hx (hB.transfer A)
  obtain ⟨S, V, hS, hSC, hV, hVClass, hVMin, hVM, _⟩ :=
    A.exists_intrinsic_quotientRelativeCycleCarrier hEffective y hy (hD.transfer A)
  have hOdd := oddCarrier_ae_eq_of_modTwoClass_eq_of_same_endpoints R V 0 hR hV
    (hRClass.trans (he.trans hVClass.symm))
  have hVar : R.toVectorMeasure.variation = V.toVectorMeasure.variation := by
    rw [R.variation_eq_restrict_oddCarrier_of_ambientMass_minimal hRMin.le,
      V.variation_eq_restrict_oddCarrier_of_ambientMass_minimal hVMin.le]
    exact Measure.restrict_congr_set hOdd
  have hμ := hRM.symm.trans ((congrArg A.normalizedOrbitMeasure hVar).trans hVM)
  have hAE := ae_eq_of_restrict_eq (μH[1] : Measure (TorusOrbit G basis)) hT hS hμ
  obtain ⟨hReg, _⟩ := hSC.exists_lipschitz_cover A
  exact (HasQuotientRegularCarrierClass.of_ae_eq A hT hS hReg hTC hAE).unique A hSC

/-- Transfer detects every completed relative cycle. If the transfer of a
difference vanishes, exact mass scaling gives the difference mass zero. -/
theorem relativePolyhedralTransferOneCompletion_injOn_completedRelativeCycles
    (hEffective : ∀ g : G, A.linear g = 1 → A.translation g = 0 → g = 1) :
    InjOn A.relativePolyhedralTransferOneCompletion A.completedRelativeCycles := by
  let _ := A.torusMulAction
  let _ := A.orbitMetric
  intro x hx y hy he
  have hd : x - y ∈ A.completedRelativeCycles := by
    change A.relativeEndpointCompletion (x - y) = 0
    change A.relativeEndpointCompletion x = 0 at hx
    change A.relativeEndpointCompletion y = 0 at hy
    rw [map_sub, hx, hy, sub_zero]
  have hz : A.relativePolyhedralTransferOneCompletion (x - y) = 0 := by
    rw [map_sub, he, sub_self]
  have hm : A.HasRelativePolyhedralMassBound (x - y) 0 := by
    apply (A.hasRelativePolyhedralMassBound_iff_transfer hEffective (x - y) hd 0).mpr
    rw [hz, mul_zero]
    exact hasTorusAmbientMassBound_zero basis
  exact sub_eq_zero.mp (norm_le_zero_iff.mp (A.norm_le_of_hasRelativePolyhedralMassBound _ hm))

end MinMax.FlatTorus.AffineTorusAction
