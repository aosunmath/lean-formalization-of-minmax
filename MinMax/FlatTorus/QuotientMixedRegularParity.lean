import MinMax.FlatTorus.QuotientIntegralFlatOrbitTransfer
import MinMax.FlatTorus.QuotientRelativeIntrinsicBoundaryMeasure
import MinMax.FlatTorus.TorusRectifiableCycleParityRigidity

/-! # Descent of the regular parity comparison for mixed currents -/

namespace MinMax.FlatTorus.AffineTorusAction

open Function MeasureTheory Set UniformSpace
open scoped ENNReal symmDiff

variable {G : Type*} [Group G] [Fintype G] {basis : LatticeBasis} (A : AffineTorusAction G basis)

attribute [local instance] torusAmbientPolyhedralFlatGroup

private theorem ae_eq_quotientCarrier_of_preimage_ae_eq :
      letI := A.torusMulAction
      letI := A.orbitMetric
      ∀ S T : Set (TorusOrbit G basis),
        (torusOrbitProjection G basis ⁻¹' S =ᵐ[(μH[1] : Measure (Torus basis))]
          torusOrbitProjection G basis ⁻¹' T) → S =ᵐ[(μH[1] : Measure (TorusOrbit G basis))] T := by
  let _ := A.torusMulAction
  let _ := A.orbitMetric
  intro S T h
  let q := torusOrbitProjection G basis
  have hPre : (μH[1] : Measure (Torus basis)) (q ⁻¹' (S ∆ T)) = 0 := by
    rw [preimage_symmDiff]
    exact measure_symmDiff_eq_zero_iff.mpr h
  have hImage : q '' (q ⁻¹' (S ∆ T)) = S ∆ T :=
    Set.image_preimage_eq _ Quotient.mk''_surjective
  have hLen := A.lipschitzWith_orbitProjection.hausdorffMeasure_image_le (d := 1)
    zero_le_one (q ⁻¹' (S ∆ T))
  change (μH[1] : Measure (TorusOrbit G basis)) (q '' (q ⁻¹' (S ∆ T))) ≤ _ at hLen
  rw [hImage, hPre, mul_zero] at hLen
  exact measure_symmDiff_eq_zero_iff.mp (nonpos_iff_eq_zero.mp hLen)

/-- If the odd carriers of the signed orbit remainder and the parity
boundary agree on the regular locus, their projected mixed flat class is
zero. Only the boundary term uses injectivity of transfer. -/
theorem projectRelative_mixed_eq_zero_of_regular_parity
    (hEffective : ∀ g : G, A.linear g = 1 → A.translation g = 0 → g = 1)
    (R S V : TorusIntegerRectifiableOne basis) (u v : torusIntegerAreaDensities basis)
    (hS : S.toVectorMeasure = ∑ g : G, A.pushVectorMeasure g R.toVectorMeasure)
    (hV : v.val = ∑ g : G, A.transportDensity g (LinearMap.det (A.linear g).toLinearMap) u.val)
    (hVClosed : HasTorusFiniteOrientedBoundary V.toVectorMeasure 0)
    (hVClass : V.modTwoClass = torusIntegerDensityAmbientBoundary basis v) :
    letI := A.torusMulAction
    letI := A.orbitMetric
    let O := torusOrbitProjection G basis ⁻¹' A.regularOrbitLocus
    S.oddCarrier ∩ O =ᵐ[(μH[1] : Measure (Torus basis))] V.oddCarrier ∩ O →
    A.projectRelativePolyhedralOneCompletion (R.modTwoClass + torusIntegerDensityAmbientBoundary basis u) = 0 := by
  classical
  let _ := A.torusMulAction
  let _ := A.orbitMetric
  let _ := quotientLiftedIndicatorFlatMetric (G := G) (basis := basis)
  let q := torusOrbitProjection G basis
  let O := q ⁻¹' A.regularOrbitLocus
  change S.oddCarrier ∩ O =ᵐ[(μH[1] : Measure (Torus basis))] V.oddCarrier ∩ O → _
  intro hParity
  obtain ⟨T, hT, hTClass, hFiber⟩ := A.exists_quotientRegularCarrierClass_of_projectedCarrier hEffective
    R.oddCarrier R.measurableSet_oddCarrier R.length_oddCarrier_lt_top R.modTwoClass_spec
  choose Q hQ hOdd using fun g : G => A.exists_integerRectifiableOne_push g R
  obtain ⟨P, hP, hPOdd⟩ := TorusIntegerRectifiableOne.exists_finite_sum_with_oddCarrier Finset.univ Q
  have hp : S.toVectorMeasure = P.toVectorMeasure := by
    rw [hS, hP]
    exact Finset.sum_congr rfl fun g _ => (hQ g).symm
  have hSOdd := S.oddCarrier_ae_eq_of_variation_eq P (congrArg VectorMeasure.variation hp)
  have hTP : q ⁻¹' T =ᵐ[(μH[1] : Measure (Torus basis))] S.oddCarrier ∩ O := by
    have hP' : P.oddCarrier ∩ O = q ⁻¹' T := by
      change P.oddCarrier ∩ (torusOrbitProjection G basis ⁻¹' A.regularOrbitLocus) =
        torusOrbitProjection G basis ⁻¹' T
      rw [hPOdd, hFiber]
      simp only [hOdd]
    rw [← hP']
    exact ae_eq_set_inter hSOdd.symm Filter.EventuallyEq.rfl
  let D := A.projectRelativePolyhedralOneCompletion (torusIntegerDensityAmbientBoundary basis u)
  have hDB : D ∈ A.completedRelativePolyhedralBoundaries :=
    A.projectRelativePolyhedralOneCompletion_indicatorBoundary_mem _
  let y : A.completedRelativePolyhedralBoundaries := ⟨D, hDB⟩
  have hTransfer : A.relativePolyhedralTransferOneCompletion D = V.modTwoClass :=
    (A.relativeTransfer_projectedDensityBoundary_eq_of_signedOrbitSum u v hV).trans hVClass.symm
  let e := A.relativePolyhedralBoundaryCompletionIsometry hEffective
  have hY := A.quotientAmbientBoundary_relativePolyhedralBoundaryCompletionIsometry hEffective y
  change torusIndicatorBoundaryInAmbientCompletion basis (liftTorusOrbitFillingClass (e y)) =
    A.relativePolyhedralTransferOneCompletion D at hY
  have hYMass : HasTorusAmbientMassBound
      (torusIndicatorBoundaryInAmbientCompletion basis (liftTorusOrbitFillingClass (e y)))
        ((μH[1] : Measure (Torus basis)).real V.oddCarrier) := by
    rw [hY, hTransfer]
    exact V.modTwoClass_spec.hasAmbientMassBound V.measurableSet_oddCarrier V.length_oddCarrier_lt_top
  have hYFinite : torusIndicatorClassPerimeter (liftTorusOrbitFillingClass (e y)) ≠ ∞ := by
    have hNonneg := (norm_nonneg _).trans (norm_le_of_hasTorusAmbientMassBound _ hYMass)
    exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top ((hasTorusAmbientMassBound_iff_indicatorPerimeter_le _ hNonneg).mp hYMass)
  let b : A.FinitePerimeterQuotientRelativeBoundary hEffective := ⟨y, hYFinite⟩
  obtain ⟨C, W, hC, hCClass, hW, hWClass, _, hWOdd⟩ :=
    A.exists_intrinsic_quotientRelativeBoundaryCarrier_with_transfer hEffective b
  have hVWOdd := oddCarrier_ae_eq_of_modTwoClass_eq_of_same_endpoints V W 0 hVClosed hW
    (hTransfer.symm.trans hWClass.symm)
  obtain ⟨hCReg, _⟩ := hCClass.exists_lipschitz_cover A
  have hCO : q ⁻¹' C ⊆ O := preimage_mono hCReg
  have hTCP : q ⁻¹' T =ᵐ[(μH[1] : Measure (Torus basis))] q ⁻¹' C := by
    have h : V.oddCarrier ∩ O =ᵐ[(μH[1] : Measure (Torus basis))] q ⁻¹' C ∩ O :=
      ae_eq_set_inter (hVWOdd.trans hWOdd) Filter.EventuallyEq.rfl
    rw [inter_eq_left.mpr hCO] at h
    exact hTP.trans (hParity.trans h)
  have hTC := A.ae_eq_quotientCarrier_of_preimage_ae_eq T C hTCP
  have hEqual := (HasQuotientRegularCarrierClass.of_ae_eq A hT hC hCReg hTClass hTC).unique A hCClass
  rw [map_add, hEqual]
  change A.projectRelativePolyhedralOneCompletion (torusIntegerDensityAmbientBoundary basis u) +
    A.projectRelativePolyhedralOneCompletion (torusIntegerDensityAmbientBoundary basis u) = 0
  rw [← map_add, torusAmbientFlatChains_add_self, map_zero]

end MinMax.FlatTorus.AffineTorusAction
