import MinMax.FlatTorus.QuotientRegularBorelSection
import MinMax.FlatTorus.QuotientRegularCarrierClass
import MinMax.FlatTorus.QuotientRegularInvariantCarrier
import MinMax.FlatTorus.QuotientRegularMeasureDescent
import MinMax.FlatTorus.QuotientRelativeRectifiableCycleTransfer

/-! # Exact mass of the relative class descended from a regular carrier -/

namespace MinMax.FlatTorus.AffineTorusAction

open MeasureTheory Set UniformSpace
open scoped ENNReal

variable {G : Type*} [Group G] [Fintype G] {basis : LatticeBasis} (A : AffineTorusAction G basis)

attribute [local instance] torusAmbientPolyhedralFlatGroup

/-- When a mass-attaining torus representative has a carrier equal in measure to
the full preimage of a regular quotient set, the relative class of a single sheet
transfers to that representative. The normalized measure and relaxed mass of the
relative class agree with Hausdorff length on the quotient set. -/
theorem exists_relativeRegularCarrier_of_massAttaining_oddCarrier
    (R : TorusIntegerRectifiableOne basis)
    (hMin : R.toVectorMeasure.variation.real univ ≤ sInf {b | HasTorusAmbientMassBound R.modTwoClass b}) :
    letI := A.torusMulAction
    letI := A.orbitMetric
    ∀ (T : Set (TorusOrbit G basis)), MeasurableSet T → T ⊆ A.regularOrbitLocus →
      (R.oddCarrier =ᵐ[(μH[1] : Measure (Torus basis))] torusOrbitProjection G basis ⁻¹' T) →
      ∃ y : Completion A.RelativePolyhedralOneChains,
        A.HasQuotientRegularCarrierClass T y ∧ A.relativePolyhedralTransferOneCompletion y = R.modTwoClass ∧
        A.normalizedOrbitMeasure R.toVectorMeasure.variation = (μH[1] : Measure (TorusOrbit G basis)).restrict T ∧
        ∀ B : ℝ, A.HasRelativePolyhedralMassBound y B ↔ (μH[1] : Measure (TorusOrbit G basis)).real T ≤ B := by
  let _ := A.torusMulAction
  let _ := A.orbitMetric
  intro T hT hReg hEq
  let q := torusOrbitProjection G basis
  let μ := (μH[1] : Measure (Torus basis))
  let E := q ⁻¹' T
  have hE : MeasurableSet E := hT.preimage (continuous_torusOrbitProjection G basis).measurable
  have hEL : μ E < ∞ := by
    rw [← measure_congr hEq]
    exact R.length_oddCarrier_lt_top
  have hCarrier : HasTorusRectifiableCarrierClass E R.modTwoClass := R.modTwoClass_spec.of_ae_eq hE hEq
  have hVar : R.toVectorMeasure.variation = μ.restrict E :=
    (R.variation_eq_restrict_oddCarrier_of_ambientMass_minimal hMin).trans (Measure.restrict_congr_set hEq)
  have hStable (g : G) : (A.smulHomeomorph g) '' E = E := by
    ext x
    constructor
    · rintro ⟨w, hw, rfl⟩
      change q (A.smulHomeomorph g w) ∈ T
      have he : q (A.smulHomeomorph g w) = q w := A.torusOrbitProjection_affine g w
      exact he.symm ▸ hw
    · intro hx
      obtain ⟨w, rfl⟩ := (A.smulHomeomorph g).surjective x
      refine ⟨w, ?_, rfl⟩
      change q w ∈ T
      change q (A.smulHomeomorph g w) ∈ T at hx
      have he : q (A.smulHomeomorph g w) = q w := A.torusOrbitProjection_affine g w
      exact he ▸ hx
  have hFree (x : Torus basis) (hx : x ∈ E) (g : G) (hg : A.smulHomeomorph g x = x) : g = 1 := by
    have hStab := A.stabilizer_eq_bot_of_projection_mem_regularOrbitLocus x (hReg hx)
    have h : g ∈ MulAction.stabilizer G x := hg
    rwa [hStab, Subgroup.mem_bot] at h
  have hImage : q '' E = T := image_preimage_eq T Quotient.mk''_surjective
  have hOrbitMeasure : A.normalizedOrbitMeasure R.toVectorMeasure.variation =
      (μH[1] : Measure (TorusOrbit G basis)).restrict T := by
    rw [hVar, A.normalizedOrbitMeasure_hausdorff_restrict E hE hStable hFree, hImage]
  obtain ⟨F, hF, hFInj, hFImg, hFLength⟩ := A.exists_borel_regularOrbit_sheet
  let V := E ∩ F
  have hV : MeasurableSet V := hE.inter hF
  have hVL : μ V < ∞ := (measure_mono inter_subset_left).trans_lt hEL
  have hVInj : Set.InjOn q V := hFInj.mono inter_subset_right
  have hVImg : q '' V = T := by
    apply subset_antisymm
    · rintro _ ⟨w, hw, rfl⟩
      exact hw.1
    · intro t ht
      obtain ⟨w, hw, rfl⟩ := (show t ∈ q '' F from hFImg.symm ▸ hReg ht)
      exact mem_image_of_mem q ⟨ht, hw⟩
  have hVLength : μ V = (μH[1] : Measure (TorusOrbit G basis)) T := hFLength T hT hReg
  obtain ⟨z, hz, _⟩ := (hCarrier.arcRectifiableCarrier.mono inter_subset_left).exists_hasTorusRectifiableCarrierClass hV hVL
  let y := A.projectRelativePolyhedralOneCompletion z
  have hYCarrier : A.HasQuotientRegularCarrierClass T y := ⟨V, z, hV, hVL, hVInj, hVImg, hReg, hz, rfl⟩
  have hClass : A.relativePolyhedralTransferOneCompletion y = R.modTwoClass :=
    (hYCarrier.transfer A).unique hEL hCarrier
  obtain ⟨_, hScale⟩ := A.relativeCarrierTransfer_of_regular_sheet hV hVL hz hVInj (hVImg.symm ▸ hReg)
  change μ (q ⁻¹' (q '' V)) = (Fintype.card G : ℝ≥0∞) * μ V at hScale
  rw [hVImg, hVLength] at hScale
  refine ⟨y, hYCarrier, hClass, hOrbitMeasure, fun B => ?_⟩
  constructor
  · intro h
    have hBound := h.transfer A
    rw [hClass] at hBound
    have hLower := hMin.trans (csInf_le (bddBelow_torusAmbientMassBounds _) hBound)
    rw [hVar, measureReal_def, Measure.restrict_apply_univ, hScale, ENNReal.toReal_mul, ENNReal.toReal_natCast] at hLower
    exact le_of_mul_le_mul_left hLower (Nat.cast_pos.mpr Fintype.card_pos)
  · intro h ε hε
    obtain ⟨U, hd, hMass⟩ := hYCarrier.massBound A hT ε hε
    exact ⟨U, hd, hMass.trans_le (add_le_add h le_rfl)⟩

/-- An affine-invariant ambient cycle with a mass-attaining rectifiable representative
carried over regular orbits descends to a regular relative carrier of exact relaxed mass. -/
theorem exists_relativeRegularCarrier_of_invariant_massAttaining_cycle
    (R : TorusIntegerRectifiableOne basis) (hR : HasTorusFiniteOrientedBoundary R.toVectorMeasure 0)
    (hInv : ∀ g : G, A.pushAmbientFlatChain g R.modTwoClass = R.modTwoClass)
    (hMin : R.toVectorMeasure.variation.real univ ≤ sInf {b | HasTorusAmbientMassBound R.modTwoClass b}) :
    letI := A.torusMulAction
    letI := A.orbitMetric
    let q := torusOrbitProjection G basis
    R.toVectorMeasure.variation (q ⁻¹' A.regularOrbitLocus)ᶜ = 0 →
    ∃ (T : Set (TorusOrbit G basis)) (y : Completion A.RelativePolyhedralOneChains),
      MeasurableSet T ∧ T ⊆ A.regularOrbitLocus ∧
      A.HasQuotientRegularCarrierClass T y ∧ A.relativePolyhedralTransferOneCompletion y = R.modTwoClass ∧
      A.normalizedOrbitMeasure R.toVectorMeasure.variation = (μH[1] : Measure (TorusOrbit G basis)).restrict T ∧
      ∀ B : ℝ, A.HasRelativePolyhedralMassBound y B ↔ (μH[1] : Measure (TorusOrbit G basis)).real T ≤ B := by
  let _ := A.torusMulAction
  let _ := A.orbitMetric
  intro q hReg
  let μ := (μH[1] : Measure (Torus basis))
  let E := q ⁻¹' A.regularOrbitLocus
  let S := R.oddCarrier ∩ E
  have hE : MeasurableSet E := A.isOpen_regularOrbitLocus.measurableSet.preimage
    (continuous_torusOrbitProjection G basis).measurable
  have hS : MeasurableSet S := R.measurableSet_oddCarrier.inter hE
  have hSL : μ S < ∞ := (measure_mono inter_subset_left).trans_lt R.length_oddCarrier_lt_top
  have hVar := R.variation_eq_restrict_oddCarrier_of_ambientMass_minimal hMin
  have hAE' : ∀ᵐ x ∂μ.restrict R.oddCarrier, x ∈ E := by
    rw [← hVar, ae_iff]
    exact hReg
  have hAE : R.oddCarrier =ᵐ[μ] S := ((ae_restrict_iff' R.measurableSet_oddCarrier).mp hAE').mono fun x hx =>
    propext ⟨fun h => ⟨h, hx h⟩, fun h => h.1⟩
  have hVarS : R.toVectorMeasure.variation = μ.restrict S := hVar.trans (Measure.restrict_congr_set hAE)
  have hInvS (g : G) : (μ.restrict S).map (A.smulHomeomorph g) = μ.restrict S := by
    rw [← hVarS, ← A.variation_pushVectorMeasure]
    exact A.variation_pushVectorMeasure_eq_of_ambientMass_minimal g R hR (hInv g) hMin
  obtain ⟨E', T, _, hT, hTR, hET, _, hES, _, _⟩ := A.exists_saturated_regularCarrier S hS
    inter_subset_right hSL hInvS
  have hEq : R.oddCarrier =ᵐ[μ] q ⁻¹' T := by
    rw [← hET]
    exact hAE.trans hES.symm
  obtain ⟨y, hY, hClass, hMeasure, hMass⟩ :=
    A.exists_relativeRegularCarrier_of_massAttaining_oddCarrier R hMin T hT hTR hEq
  exact ⟨T, y, hT, hTR, hY, hClass, hMeasure, hMass⟩

end MinMax.FlatTorus.AffineTorusAction
