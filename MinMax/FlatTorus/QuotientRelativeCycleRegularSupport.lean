import MinMax.FlatTorus.QuotientRectifiableBoundaryMeasure
import MinMax.FlatTorus.QuotientRelativeBoundaryCarrier
import MinMax.FlatTorus.QuotientRelativePolyhedralMeasure
import MinMax.FlatTorus.QuotientRelativeRegularMassDescent
import MinMax.FlatTorus.QuotientRelativeZeroComponent

/-! # Regular support of mass-attaining relative cycle transfers -/

namespace MinMax.FlatTorus.AffineTorusAction

open MeasureTheory Set UniformSpace
open scoped ENNReal

variable {G : Type*} [Group G] [Fintype G] {basis : LatticeBasis} (A : AffineTorusAction G basis)

attribute [local instance] torusAmbientPolyhedralFlatGroup

private theorem quotientRelativeBoundaryMeasure_singular_eq_zero
    (hEffective : ∀ g : G, A.linear g = 1 → A.translation g = 0 → g = 1) :
    letI := A.torusMulAction
    letI := A.orbitMetric
    ∀ x : A.FinitePerimeterQuotientRelativeBoundary hEffective,
      A.quotientRelativeBoundaryMeasure hEffective x A.regularOrbitLocusᶜ = 0 := by
  let _ := A.torusMulAction
  let _ := A.orbitMetric
  let _ := quotientLiftedIndicatorFlatMetric (G := G) (basis := basis)
  intro x
  let c : FinitePerimeterQuotientIndicatorClass G basis :=
    ⟨A.relativePolyhedralBoundaryCompletionIsometry hEffective x.val, x.property⟩
  obtain ⟨f, hf⟩ := A.quotientMassClass_surjective c
  obtain ⟨W, hFinite, hW⟩ := (torusAreaDensityPerimeter_ne_top_iff _).mp f.property
  let _ := hFinite
  obtain ⟨D, _, _, _, hDR, hDVar, _⟩ := A.exists_relativeSheetCarrier_of_indicatorBoundary hEffective
    (liftTorusOrbitFilling f.val) (fun g => A.ae_affineInvariant_liftTorusOrbitFilling g f.val) W hW
  change A.quotientClassBoundaryMeasure c A.regularOrbitLocusᶜ = 0
  rw [← hf, A.quotientClassBoundaryMeasure_quotientMassClass f W hW, hDVar,
    Measure.restrict_apply A.isOpen_regularOrbitLocus.measurableSet.compl]
  exact measure_mono_null (show A.regularOrbitLocusᶜ ∩ D ⊆ ∅ from fun _ hx => (hx.1 (hDR hx.2)).elim)
    measure_empty

/-- Every closed, mass-attaining rectifiable representative of a completed
relative cycle transfer has zero variation over the singular quotient orbits. -/
theorem variation_singular_eq_zero_of_relativeCycleTransfer_minimal
    (hEffective : ∀ g : G, A.linear g = 1 → A.translation g = 0 → g = 1)
    (x : Completion A.RelativePolyhedralOneChains) (hx : x ∈ A.completedRelativeCycles)
    (R : TorusIntegerRectifiableOne basis) (hR : HasTorusFiniteOrientedBoundary R.toVectorMeasure 0)
    (hClass : R.modTwoClass = A.relativePolyhedralTransferOneCompletion x)
    (hMin : R.toVectorMeasure.variation.real univ ≤ sInf {b | HasTorusAmbientMassBound R.modTwoClass b}) :
    letI := A.torusMulAction
    letI := A.orbitMetric
    R.toVectorMeasure.variation (torusOrbitProjection G basis ⁻¹' A.regularOrbitLocus)ᶜ = 0 := by
  let _ := A.torusMulAction
  let _ := A.orbitMetric
  let _ := quotientLiftedIndicatorFlatMetric (G := G) (basis := basis)
  let T := A.relativePolyhedralTransferOneCompletion
  let N := (torusOrbitProjection G basis ⁻¹' A.regularOrbitLocus)ᶜ
  obtain ⟨u, _, hu⟩ := A.exists_polyhedralCycle_sub_mem_completedRelativeBoundaries hEffective x hx
  obtain ⟨P, hP, hVarP⟩ := exists_torusPolyhedralModTwoVariation_realization (A.relativePolyhedralTransferOne u)
  obtain ⟨Q, hQ⟩ := torusPolyhedralOneChains_le_integerRectifiable P.property
  have hQClass : Q.modTwoClass = T (u : Completion A.RelativePolyhedralOneChains) := by
    let P' : torusIntegerRectifiableOneMeasures basis := ⟨P.val, torusPolyhedralOneChains_le_integerRectifiable P.property⟩
    rw [← torusIntegerRectifiableOneReduction_of_presentation, show Q.toRectifiableMeasure = P' from Subtype.ext hQ]
    rw [(torusIntegerRectifiableOneReduction_eq_of_embeddedArcSpan P.val
      (torusPolyhedralOneChains_le_embeddedArcMeasures P.property)).trans
        (torusArcGeneratedInAmbientCompletion_polyhedral P), hP, A.relativePolyhedralTransferOneCompletion_coe]
  have hQNull : Q.toVectorMeasure.variation N = 0 := by
    rw [hQ, hVarP]
    exact A.torusPolyhedralModTwoVariation_relativeTransfer_singular_eq_zero hEffective u
  let y : A.completedRelativePolyhedralBoundaries := ⟨x - (u : Completion A.RelativePolyhedralOneChains), hu⟩
  have hYClass : T y.val = R.modTwoClass + Q.modTwoClass := by
    rw [show y.val = x - (u : Completion A.RelativePolyhedralOneChains) from rfl, map_sub, ← hClass,
      ← hQClass, sub_eq_add_neg, neg_eq_iff_add_eq_zero.mpr (torusAmbientFlatChains_add_self _)]
  have hMass : HasTorusAmbientMassBound (T y.val)
      (R.toVectorMeasure.variation.real univ + Q.toVectorMeasure.variation.real univ) := by
    rw [hYClass]
    exact R.hasAmbientMassBound_modTwoClass.add Q.hasAmbientMassBound_modTwoClass
  let e := A.relativePolyhedralBoundaryCompletionIsometry hEffective
  have hYIndicator : torusIndicatorBoundaryInAmbientCompletion basis (liftTorusOrbitFillingClass (e y)) =
      T y.val := A.quotientAmbientBoundary_relativePolyhedralBoundaryCompletionIsometry hEffective y
  have hYFinite : torusIndicatorClassPerimeter (liftTorusOrbitFillingClass (e y)) ≠ ∞ := by
    rw [← hYIndicator] at hMass
    have hLe := (hasTorusAmbientMassBound_iff_indicatorPerimeter_le _ (add_nonneg measureReal_nonneg measureReal_nonneg)).mp hMass
    exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top hLe
  let b : A.FinitePerimeterQuotientRelativeBoundary hEffective := ⟨y, hYFinite⟩
  obtain ⟨S, hS, hSClass, _, hSMin, hSMeasure⟩ := A.exists_rectifiableCycle_for_relativeBoundaryMeasure hEffective b
  have hSNull : S.toVectorMeasure.variation N = 0 := by
    have h := congrArg (fun μ : Measure (TorusOrbit G basis) => μ A.regularOrbitLocusᶜ)
      (hSMeasure S hS rfl hSMin)
    rw [A.quotientRelativeBoundaryMeasure_singular_eq_zero hEffective b,
      A.normalizedOrbitMeasure_apply _ _ A.isOpen_regularOrbitLocus.measurableSet.compl,
      preimage_compl, div_eq_mul_inv] at h
    exact (mul_eq_zero.mp h).resolve_right (ENNReal.inv_ne_zero.mpr (ENNReal.natCast_ne_top _))
  obtain ⟨U, hU, _, hUClass⟩ := S.exists_add Q
  have hUEnd : HasTorusFiniteOrientedBoundary U.toVectorMeasure (torusPolyhedralEndpoint basis P) := by
    intro ψ hψ
    let ω : ContinuousOneForm basis := ⟨testDerivative ψ, continuous_testDerivative hψ⟩
    change vectorMeasureOneFormEval U.toVectorMeasure ω = _
    rw [hU, vectorMeasureOneFormEval_add _ _ ω.continuous.measurable ω.norm_coe_le_norm]
    change vectorMeasureOneFormEval S.toVectorMeasure (testDerivative ψ) +
      vectorMeasureOneFormEval Q.toVectorMeasure (testDerivative ψ) = _
    rw [hS ψ hψ, hQ, torusPolyhedralEndpoint_spec P ψ hψ, map_zero, zero_add]
  have hEq : U.modTwoClass = R.modTwoClass := by
    rw [hUClass, hSClass, show b.val = y from rfl, hYClass, add_assoc, torusAmbientFlatChains_add_self, add_zero]
  have hOdd := oddCarrier_ae_eq_of_modTwoClass_eq_of_finite_endpoints R U 0 _ hR hUEnd hEq.symm
  have hUNull : U.toVectorMeasure.variation N = 0 := by
    apply nonpos_iff_eq_zero.mp
    rw [hU]
    exact (VectorMeasure.variation_add_le N).trans_eq (by rw [Measure.add_apply, hSNull, hQNull, add_zero])
  rw [R.variation_eq_restrict_oddCarrier_of_ambientMass_minimal hMin, Measure.restrict_congr_set hOdd]
  exact nonpos_iff_eq_zero.mp ((U.restrict_oddCarrier_le_variation N).trans_eq hUNull)

end MinMax.FlatTorus.AffineTorusAction
