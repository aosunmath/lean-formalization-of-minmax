import MinMax.FlatTorus.QuotientBoundaryOrbitParity
import MinMax.FlatTorus.QuotientRelativeCompletedCarrier
import MinMax.FlatTorus.QuotientRelativeCycleRegularSupport

/-! # The intrinsic carrier and mass of a completed relative boundary -/

namespace MinMax.FlatTorus.AffineTorusAction

open Filter MeasureTheory Set UniformSpace
open scoped ENNReal

variable {G : Type*} [Group G] [Fintype G] {basis : LatticeBasis} (A : AffineTorusAction G basis)

attribute [local instance] torusAmbientPolyhedralFlatGroup

/-- The intrinsic relative carrier lifts to the odd carrier of a minimizing
closed representative of the transferred torus boundary. -/
theorem exists_intrinsic_quotientRelativeBoundaryCarrier_with_transfer
    (hEffective : ∀ g : G, A.linear g = 1 → A.translation g = 0 → g = 1) :
    letI := A.torusMulAction
    letI := A.orbitMetric
    ∀ x : A.FinitePerimeterQuotientRelativeBoundary hEffective,
      ∃ (T : Set (TorusOrbit G basis)) (W : TorusIntegerRectifiableOne basis),
        MeasurableSet T ∧ A.HasQuotientRegularCarrierClass T x.val.val ∧
        HasTorusFiniteOrientedBoundary W.toVectorMeasure 0 ∧
        W.modTwoClass = A.relativePolyhedralTransferOneCompletion x.val.val ∧
        W.toVectorMeasure.variation.real univ = sInf {b | HasTorusAmbientMassBound W.modTwoClass b} ∧
        W.oddCarrier =ᵐ[(μH[1] : Measure (Torus basis))] torusOrbitProjection G basis ⁻¹' T := by
  let _ := A.torusMulAction
  let _ := A.orbitMetric
  let _ := quotientLiftedIndicatorFlatMetric (G := G) (basis := basis)
  intro x
  let e := A.relativePolyhedralBoundaryCompletionIsometry hEffective
  let c : FinitePerimeterQuotientIndicatorClass G basis := ⟨e x.val, x.property⟩
  obtain ⟨f, hf⟩ := A.quotientMassClass_surjective c
  let a : FinitePerimeterFilling basis := ⟨liftTorusOrbitFilling f.val, f.property⟩
  have hInv (g : G) : A.transportIndicatorFilling g a.val = a.val := by
    apply Subtype.ext
    apply Lp.ext
    filter_upwards [A.ae_transportDensity g 1 a.val.val, A.ae_affineInvariant_liftTorusOrbitFilling g f.val]
      with q hTransport hInvariant
    change A.transportDensity g 1 a.val.val q = a.val.val q
    rw [hTransport, one_mul]
    exact hInvariant
  let J (v : IndicatorFilling (latticeArea basis)) :=
    torusIndicatorBoundaryInAmbientCompletion basis (IndicatorFilling.project (latticeArea basis) v)
  have hC : IndicatorFilling.project (torusOrbitArea G basis) f.val = e x.val :=
    congrArg FinitePerimeterQuotientIndicatorClass.val hf
  have hTor : J a.val = A.relativePolyhedralTransferOneCompletion x.val.val := by
    rw [← A.quotientAmbientBoundary_relativePolyhedralBoundaryCompletionIsometry hEffective x.val, ← hC]
    change J a.val = torusIndicatorBoundaryInAmbientCompletion basis
      (liftTorusOrbitFillingClass (IndicatorFilling.project (torusOrbitArea G basis) f.val))
    rw [liftTorusOrbitFillingClass_project]
  obtain ⟨u, hU⟩ := A.exists_finitePerimeterFilling_unsignedOrbitSum_eq hEffective a hInv
  let P := A.projectRelativePolyhedralOneCompletion
  let K := A.relativePolyhedralTransferOneCompletion
  have hBound : P (J u.val) ∈ A.completedRelativePolyhedralBoundaries :=
    A.projectRelativePolyhedralOneCompletion_indicatorBoundary_mem _
  have hTransfer : K (P (J u.val)) = J a.val :=
    A.relativeProjection_transfer_indicatorBoundary_eq_of_unsignedOrbitSum u.val a.val hU
  have hProj : P (J u.val) = x.val.val := by
    have hEq : (⟨P (J u.val), hBound⟩ : A.completedRelativePolyhedralBoundaries) = x.val :=
      (A.isClosedEmbedding_relativePolyhedralBoundaryTransfer hEffective).injective (hTransfer.trans hTor)
    exact congrArg Subtype.val hEq
  obtain ⟨R, W, hR, hW, hRB, hWB, hWV, hOdd⟩ :=
    A.exists_rectifiableBoundaries_oddCarrier_eq_finiteParity u a hU
  have hClass (v : IndicatorFilling (latticeArea basis)) (V : TorusIntegerRectifiableOne basis)
      (hV : ∀ ω : SmoothTorusOneForm basis, areaDensityBoundary ω.val ω.property v.val =
        vectorMeasureOneFormEval V.toVectorMeasure ω.val) : V.modTwoClass = J v := by
    obtain ⟨hRep, _⟩ := isTorusDensityRepresentative_of_indicatorBoundary v V.toVectorMeasure hV
    have hAmbient := (isTorusDensityRepresentative_iff_exists_rectifiable V.toVectorMeasure _ _).mp hRep
    obtain ⟨Z, hZ, _, hZClass, _⟩ := hAmbient
    exact (V.modTwoClass_eq_of_toVectorMeasure_eq Z hZ.symm).trans hZClass
  have hRClass := hClass u.val R hRB
  have hWClass := (hClass a.val W hWB).trans hTor
  have hWMin : W.toVectorMeasure.variation.real univ = sInf {b | HasTorusAmbientMassBound W.modTwoClass b} := by
    rw [hClass a.val W hWB, sInf_torusAmbientMassBounds_indicatorBoundary a.val W.toVectorMeasure hWB]
  have hCarrier : HasTorusRectifiableCarrierClass R.oddCarrier (J u.val) := hRClass ▸ R.modTwoClass_spec
  obtain ⟨T, hT, hTC, hParity⟩ := A.exists_quotientRegularCarrierClass_of_projectedCarrier hEffective
    R.oddCarrier R.measurableSet_oddCarrier R.length_oddCarrier_lt_top hCarrier
  rw [hProj] at hTC
  let q := torusOrbitProjection G basis
  let E := q ⁻¹' A.regularOrbitLocus
  let μ := (μH[1] : Measure (Torus basis))
  have hRegNull : W.toVectorMeasure.variation Eᶜ = 0 :=
    A.variation_singular_eq_zero_of_relativeCycleTransfer_minimal hEffective x.val.val
      (A.relativeEndpointCompletion_eq_zero_of_mem_completedBoundaries x.val.property) W hW hWClass hWMin.le
  have hRegAE : ∀ᵐ p ∂μ.restrict W.oddCarrier, p ∈ E := by
    rw [← hWV, ae_iff]
    exact hRegNull
  have hWReg : W.oddCarrier =ᵐ[μ] W.oddCarrier ∩ E :=
    ((ae_restrict_iff' W.measurableSet_oddCarrier).mp hRegAE).mono fun p hp =>
      propext ⟨fun h => ⟨h, hp h⟩, And.left⟩
  have hEq : W.oddCarrier =ᵐ[μ] q ⁻¹' T := by
    rw [hParity]
    exact hWReg.trans (hOdd.mono fun p hp => propext ⟨fun h => ⟨hp.mp h.1, h.2⟩, fun h => ⟨hp.mpr h.1, h.2⟩⟩)
  exact ⟨T, W, hT, hTC, hW, hWClass, hWMin, hEq⟩

/-- The intrinsic regular carrier of a completed finite-perimeter relative
boundary represents that boundary, gives its perimeter measure, and attains
its relaxed relative mass. -/
theorem exists_intrinsic_quotientRelativeBoundaryCarrier
    (hEffective : ∀ g : G, A.linear g = 1 → A.translation g = 0 → g = 1) :
    letI := A.torusMulAction
    letI := A.orbitMetric
    ∀ x : A.FinitePerimeterQuotientRelativeBoundary hEffective,
      ∃ T : Set (TorusOrbit G basis), MeasurableSet T ∧
        A.HasQuotientRegularCarrierClass T x.val.val ∧
        A.quotientRelativeBoundaryMeasure hEffective x = (μH[1] : Measure (TorusOrbit G basis)).restrict T ∧
        ∀ B : ℝ, A.HasRelativePolyhedralMassBound x.val.val B ↔ (μH[1] : Measure (TorusOrbit G basis)).real T ≤ B := by
  let _ := A.torusMulAction
  let _ := A.orbitMetric
  intro x
  obtain ⟨T, W, hT, hTC, hW, hWClass, hWMin, hEq⟩ :=
    A.exists_intrinsic_quotientRelativeBoundaryCarrier_with_transfer hEffective x
  obtain ⟨hReg, _⟩ := hTC.exists_lipschitz_cover A
  obtain ⟨hMeasure, hMass⟩ := A.quotientRegularCarrier_measure_and_mass_of_transfer_oddCarrier hEffective
    x W T hW hWClass hWMin hT hReg hTC hEq
  exact ⟨T, hT, hTC, hMeasure, hMass⟩

end MinMax.FlatTorus.AffineTorusAction
