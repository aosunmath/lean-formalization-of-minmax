import MinMax.FlatTorus.QuotientBoundaryCarrier
import MinMax.FlatTorus.QuotientRegularBorelSection
import MinMax.FlatTorus.QuotientRelativeCarrierTransfer
import MinMax.FlatTorus.QuotientRelativeBoundaryMass
import MinMax.FlatTorus.TorusIndicatorCarrierCompatibility

/-! # Rectifiable sheet representatives of quotient indicator boundaries -/

namespace MinMax.FlatTorus.AffineTorusAction

open Filter MeasureTheory Set
open scoped ENNReal

variable {G : Type*} [Group G] [Fintype G] {basis : LatticeBasis} (A : AffineTorusAction G basis)

attribute [local instance] torusAmbientPolyhedralFlatGroup

/-- The quotient boundary measure of an invariant finite-perimeter filling
is Hausdorff length on a regular carrier with a rectifiable one-sheet lift.
The relative class of the sheet transfers to the original torus boundary
and has relaxed mass equal to the length of the quotient carrier. -/
theorem exists_relativeSheetCarrier_of_indicatorBoundary
    (hEffective : ∀ g : G, A.linear g = 1 → A.translation g = 0 → g = 1)
    (f : IndicatorFilling (latticeArea basis))
    (hf : ∀ g : G, ∀ᵐ x ∂latticeArea basis, f.val (A.smulHomeomorph g⁻¹ x) = f.val x)
    (U : VectorMeasure (Torus basis) Plane) [IsFiniteMeasure U.variation]
    (hU : ∀ ω : SmoothTorusOneForm basis, areaDensityBoundary ω.val ω.property f.val =
      vectorMeasureOneFormEval U ω.val) :
    letI := A.torusMulAction
    letI := A.orbitMetric
    let q := torusOrbitProjection G basis
    ∃ (T : Set (TorusOrbit G basis)) (V : Set (Torus basis)) (z : TorusAmbientFlatChains basis),
      MeasurableSet T ∧ T ⊆ A.regularOrbitLocus ∧
      A.quotientBoundaryMeasure U = (μH[1] : Measure (TorusOrbit G basis)).restrict T ∧
      MeasurableSet V ∧ (μH[1] : Measure (Torus basis)) V < ∞ ∧ Set.InjOn q V ∧ q '' V = T ∧
      (μH[1] : Measure (Torus basis)) V = (μH[1] : Measure (TorusOrbit G basis)) T ∧
      U.variation univ = (Fintype.card G : ℝ≥0∞) * (μH[1] : Measure (TorusOrbit G basis)) T ∧
      HasTorusRectifiableCarrierClass V z ∧
      (A.relativePolyhedralTransferOneCompletion (A.projectRelativePolyhedralOneCompletion z) =
        torusIndicatorBoundaryInAmbientCompletion basis (IndicatorFilling.project (latticeArea basis) f)) ∧
      ∀ B : ℝ, 0 ≤ B → (A.HasRelativePolyhedralMassBound (A.projectRelativePolyhedralOneCompletion z) B ↔
        ((μH[1] : Measure (TorusOrbit G basis)) T).toReal ≤ B) := by
  let _ := A.torusMulAction
  let _ := A.orbitMetric
  intro q
  let μ := (μH[1] : Measure (Torus basis))
  obtain ⟨S, hS, hSL, hVar, hCarrier⟩ := exists_rectifiableCarrierClass_of_areaIndicatorBoundary f U hU
  obtain ⟨T, hT, hSep, hLength, hSub, hFullVar⟩ :=
    A.exists_quotientBoundaryCarrier_with_full_preimage hEffective f hf U hU S hS hVar
  have hq : Measurable q := (continuous_torusOrbitProjection G basis).measurable
  have hReg : T ⊆ A.regularOrbitLocus := by
    intro y hy
    obtain ⟨x, hx⟩ := (show Function.Surjective q from Quotient.mk''_surjective) y
    refine ⟨x, ?_, hx⟩
    change MulAction.stabilizer G x = ⊥
    apply le_antisymm ?_ bot_le
    intro g hg
    rw [Subgroup.mem_bot]
    by_contra hne
    exact (disjoint_left.mp hSep) hy ⟨x, ⟨g, hne, hg⟩, hx⟩
  let E := q ⁻¹' T
  have hE : MeasurableSet E := hT.preimage hq
  have hEL : μ E < ∞ := (measure_mono hSub).trans_lt hSL
  have hAE' : ∀ᵐ x ∂μ.restrict S, x ∈ E := by
    rw [← hVar, hFullVar]
    exact ae_restrict_mem hE
  have hAE : S =ᵐ[μ] E := by
    filter_upwards [(ae_restrict_iff' hS).mp hAE'] with x hx
    exact propext ⟨hx, fun he => hSub he⟩
  have hFull := hCarrier.of_ae_eq hE hAE
  obtain ⟨F, hF, hFInj, hFImg, hFLength⟩ := A.exists_borel_regularOrbit_sheet
  let V := E ∩ F
  have hV : MeasurableSet V := hE.inter hF
  have hVL : μ V < ∞ := (measure_mono inter_subset_left).trans_lt hEL
  have hInj : Set.InjOn q V := hFInj.mono inter_subset_right
  have hImg : q '' V = T := by
    apply subset_antisymm
    · rintro _ ⟨x, hx, rfl⟩
      exact hx.1
    · intro y hy
      have h : y ∈ q '' F := hFImg.symm ▸ hReg hy
      obtain ⟨x, hx, rfl⟩ := h
      exact mem_image_of_mem q ⟨hy, hx⟩
  have hRect : TorusArcRectifiableCarrier V := hCarrier.arcRectifiableCarrier.mono (inter_subset_left.trans hSub)
  obtain ⟨z, hz, hzMass⟩ := hRect.exists_hasTorusRectifiableCarrierClass hV hVL
  have hLen : μ V = (μH[1] : Measure (TorusOrbit G basis)) T := hFLength T hT hReg
  have hVReg : q '' V ⊆ A.regularOrbitLocus := hImg.symm ▸ hReg
  obtain ⟨hTransfer, hTorLength⟩ := A.relativeCarrierTransfer_of_regular_sheet hV hVL hz hInj hVReg
  change HasTorusRectifiableCarrierClass (q ⁻¹' (q '' V)) _ at hTransfer
  change μ (q ⁻¹' (q '' V)) = _ at hTorLength
  rw [hImg] at hTransfer hTorLength
  have hClass := hTransfer.unique hEL hFull
  have hScale : U.variation univ = (Fintype.card G : ℝ≥0∞) * μ V := by
    rw [hFullVar, Measure.restrict_apply_univ]
    exact hTorLength
  refine ⟨T, V, z, hT, hReg, hLength, hV, hVL, hInj, hImg, hLen, hScale.trans (by rw [hLen]), hz, hClass, ?_⟩
  intro B hB
  have hPer : torusAreaDensityPerimeter f.val = (Fintype.card G : ℝ≥0∞) * μ V := by
    rw [torusAreaDensityPerimeter_eq_variation_univ f.val U hU, hScale]
  have hN : 0 < (Fintype.card G : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  constructor
  · intro h
    have hMass := h.transfer A
    rw [hClass] at hMass
    have hBound := (hasTorusAmbientMassBound_iff_indicatorPerimeter_le _ (mul_nonneg hN.le hB)).mp hMass
    rw [torusIndicatorClassPerimeter_project, hPer] at hBound
    have hReal := ENNReal.toReal_mono ENNReal.ofReal_ne_top hBound
    rw [ENNReal.toReal_mul, ENNReal.toReal_natCast, ENNReal.toReal_ofReal (mul_nonneg hN.le hB), hLen] at hReal
    exact le_of_mul_le_mul_left hReal hN
  · intro h ε hε
    obtain ⟨W, hDist, hMass⟩ := A.hasRelativePolyhedralMassBound_project hzMass ε hε
    refine ⟨W, hDist, hMass.trans_le (add_le_add ?_ le_rfl)⟩
    change (μ V).toReal ≤ B
    rwa [hLen]

end MinMax.FlatTorus.AffineTorusAction
