import MinMax.FlatTorus.QuotientFinitePerimeterFundamentalTransfer
import MinMax.FlatTorus.QuotientRectifiableBoundaryMeasure
import MinMax.FlatTorus.QuotientRegularCarrierProjection
import MinMax.FlatTorus.QuotientRelativeBoundarySpectrum
import MinMax.FlatTorus.QuotientRelativePolyhedralCarrierClass
import MinMax.FlatTorus.QuotientRelativeRegularMassDescent
import MinMax.FlatTorus.QuotientRelativeZeroComponent
import MinMax.FlatTorus.TorusIndicatorCarrierCompatibility

/-! # Intrinsic regular carriers of completed relative quotient cycles -/

namespace MinMax.FlatTorus.AffineTorusAction

open Filter MeasureTheory Set UniformSpace
open scoped ENNReal symmDiff

variable {G : Type*} [Group G] [Fintype G] {basis : LatticeBasis} (A : AffineTorusAction G basis)

attribute [local instance] torusAmbientPolyhedralFlatGroup

/-- A completed relative boundary of finite perimeter is the projection of
the boundary of a finite-perimeter torus filling. -/
theorem exists_finitePerimeterFilling_of_completedRelativeBoundary
    (hEffective : ∀ g : G, A.linear g = 1 → A.translation g = 0 → g = 1) :
    letI := A.torusMulAction
    letI := A.orbitMetric
    ∀ x : A.FinitePerimeterQuotientRelativeBoundary hEffective,
      ∃ u : FinitePerimeterFilling basis,
        A.projectRelativePolyhedralOneCompletion (torusIndicatorBoundaryInAmbientCompletion basis
          (IndicatorFilling.project (latticeArea basis) u.val)) = x.val.val := by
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
  have hClass : IndicatorFilling.project (torusOrbitArea G basis) f.val = e x.val :=
    congrArg FinitePerimeterQuotientIndicatorClass.val hf
  let J (v : IndicatorFilling (latticeArea basis)) :=
    torusIndicatorBoundaryInAmbientCompletion basis (IndicatorFilling.project (latticeArea basis) v)
  have hTor : J a.val = A.relativePolyhedralTransferOneCompletion x.val.val := by
    rw [← A.quotientAmbientBoundary_relativePolyhedralBoundaryCompletionIsometry hEffective x.val, ← hClass]
    change J a.val = torusIndicatorBoundaryInAmbientCompletion basis
      (liftTorusOrbitFillingClass (IndicatorFilling.project (torusOrbitArea G basis) f.val))
    rw [liftTorusOrbitFillingClass_project]
  obtain ⟨u, hu, hTransfer⟩ :=
    A.exists_finitePerimeterFilling_relativeProjection_transfer_eq_indicatorBoundary hEffective a hInv
  have hu' : A.projectRelativePolyhedralOneCompletion (J u.val) ∈ A.completedRelativePolyhedralBoundaries := hu
  have hTransfer' : A.relativePolyhedralTransferOneCompletion (A.projectRelativePolyhedralOneCompletion (J u.val)) =
      J a.val := hTransfer
  let y : A.completedRelativePolyhedralBoundaries := ⟨A.projectRelativePolyhedralOneCompletion (J u.val), hu'⟩
  have hY : y = x.val :=
    (A.isClosedEmbedding_relativePolyhedralBoundaryTransfer hEffective).injective (hTransfer'.trans hTor)
  exact ⟨u, congrArg Subtype.val hY⟩

/-- A finite-perimeter completed relative boundary has a measurable
rectifiable carrier representing the original relative class. -/
theorem exists_quotientRegularCarrierClass_of_completedRelativeBoundary
    (hEffective : ∀ g : G, A.linear g = 1 → A.translation g = 0 → g = 1) :
    letI := A.torusMulAction
    letI := A.orbitMetric
    ∀ x : A.FinitePerimeterQuotientRelativeBoundary hEffective,
      ∃ T : Set (TorusOrbit G basis), MeasurableSet T ∧ A.HasQuotientRegularCarrierClass T x.val.val := by
  let _ := A.torusMulAction
  let _ := A.orbitMetric
  intro x
  obtain ⟨u, hUClass⟩ := A.exists_finitePerimeterFilling_of_completedRelativeBoundary hEffective x
  obtain ⟨U, hUfin, hU⟩ := (torusAreaDensityPerimeter_ne_top_iff u.val.val).mp u.property
  let _ := hUfin
  obtain ⟨S, hS, hSL, _, hSC⟩ := exists_rectifiableCarrierClass_of_areaIndicatorBoundary u.val U hU
  obtain ⟨T, hT, hTC, _⟩ := A.exists_quotientRegularCarrierClass_of_projectedCarrier hEffective S hS hSL hSC
  exact ⟨T, hT, hUClass ▸ hTC⟩

/-- A relative cycle with finite-mass torus transfer is the sum of a closed
relative polyhedral chain and a completed relative boundary of finite perimeter. -/
theorem exists_finitePerimeterBoundary_add_polyhedralCycle
    (hEffective : ∀ g : G, A.linear g = 1 → A.translation g = 0 → g = 1)
    (x : Completion A.RelativePolyhedralOneChains) (hx : x ∈ A.completedRelativeCycles)
    {B : ℝ} (hB : HasTorusAmbientMassBound (A.relativePolyhedralTransferOneCompletion x) B) :
    letI := A.torusMulAction
    ∃ (p : A.RelativePolyhedralOneChains) (y : A.FinitePerimeterQuotientRelativeBoundary hEffective),
      A.relativePolyhedralBoundaryOne p = 0 ∧ y.val.val + (p : Completion A.RelativePolyhedralOneChains) = x := by
  let _ := A.torusMulAction
  let _ := A.orbitMetric
  let _ := quotientLiftedIndicatorFlatMetric (G := G) (basis := basis)
  obtain ⟨p, hPcycle, hp⟩ := A.exists_polyhedralCycle_sub_mem_completedRelativeBoundaries hEffective x hx
  let X := A.relativePolyhedralTransferOneCompletion
  let y : A.completedRelativePolyhedralBoundaries := ⟨x - (p : Completion A.RelativePolyhedralOneChains), hp⟩
  obtain ⟨Q, hQ, _⟩ := exists_torusPolyhedralModTwoVariation_realization (A.relativePolyhedralTransferOne p)
  have hP : HasTorusAmbientMassBound (X (p : Completion A.RelativePolyhedralOneChains)) (Q.val.variation.real univ) := by
    intro δ hδ
    refine ⟨Q, ?_, lt_add_of_pos_right _ hδ⟩
    rw [hQ]
    change dist (A.relativePolyhedralTransferOne p : TorusAmbientFlatChains basis)
      (A.relativePolyhedralTransferOneCompletion (p : Completion A.RelativePolyhedralOneChains)) < δ
    simpa only [A.relativePolyhedralTransferOneCompletion_coe, dist_self] using hδ
  have hy : HasTorusAmbientMassBound (X y.val) (B + Q.val.variation.real univ) := by
    rw [show X y.val = X x + X (p : Completion A.RelativePolyhedralOneChains) by
      change X (x - (p : Completion A.RelativePolyhedralOneChains)) = _
      rw [map_sub, sub_eq_add_neg, neg_eq_iff_add_eq_zero.mpr (torusAmbientFlatChains_add_self _)]]
    exact hB.add hP
  let e := A.relativePolyhedralBoundaryCompletionIsometry hEffective
  have hY : torusIndicatorBoundaryInAmbientCompletion basis (liftTorusOrbitFillingClass (e y)) = X y.val :=
    A.quotientAmbientBoundary_relativePolyhedralBoundaryCompletionIsometry hEffective y
  have hYFinite : torusIndicatorClassPerimeter (liftTorusOrbitFillingClass (e y)) ≠ ∞ := by
    rw [← hY] at hy
    have hNonneg := (norm_nonneg _).trans (norm_le_of_hasTorusAmbientMassBound _ hy)
    exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top ((hasTorusAmbientMassBound_iff_indicatorPerimeter_le _ hNonneg).mp hy)
  exact ⟨p, ⟨y, hYFinite⟩, hPcycle, sub_add_cancel _ _⟩

/-- Every finite-mass completed relative cycle is the relative class of a
measurable rectifiable carrier in the regular quotient. -/
theorem exists_quotientRegularCarrierClass_of_finiteMassRelativeCycle
    (hEffective : ∀ g : G, A.linear g = 1 → A.translation g = 0 → g = 1)
    (x : Completion A.RelativePolyhedralOneChains) (hx : x ∈ A.completedRelativeCycles)
    {B : ℝ} (hB : A.HasRelativePolyhedralMassBound x B) :
    letI := A.torusMulAction
    letI := A.orbitMetric
    ∃ T : Set (TorusOrbit G basis), MeasurableSet T ∧ A.HasQuotientRegularCarrierClass T x := by
  let _ := A.torusMulAction
  let _ := A.orbitMetric
  let _ := quotientLiftedIndicatorFlatMetric (G := G) (basis := basis)
  obtain ⟨p, y, _, hX⟩ := A.exists_finitePerimeterBoundary_add_polyhedralCycle hEffective x hx (hB.transfer A)
  obtain ⟨T, hT, hTC⟩ := A.exists_quotientRegularCarrierClass_of_completedRelativeBoundary hEffective y
  obtain ⟨S, hS, _, hSC, _⟩ := A.exists_hasQuotientRegularCarrierClass_relativePolyhedralVariation hEffective p
  exact ⟨T ∆ S, hT.symmDiff hS, hX ▸ hTC.symmDiff A hT hS hSC⟩

/-- If the full preimage of a regular carrier agrees with the odd carrier
of a minimizing transfer representative, its Hausdorff measure gives the
boundary measure and its length is the exact relaxed relative mass. -/
theorem quotientRegularCarrier_measure_and_mass_of_transfer_oddCarrier
    (hEffective : ∀ g : G, A.linear g = 1 → A.translation g = 0 → g = 1) :
    letI := A.torusMulAction
    letI := A.orbitMetric
    ∀ (x : A.FinitePerimeterQuotientRelativeBoundary hEffective)
      (R : TorusIntegerRectifiableOne basis) (T : Set (TorusOrbit G basis)),
      HasTorusFiniteOrientedBoundary R.toVectorMeasure 0 →
      R.modTwoClass = A.relativePolyhedralTransferOneCompletion x.val.val →
      R.toVectorMeasure.variation.real univ = sInf {b | HasTorusAmbientMassBound R.modTwoClass b} →
      MeasurableSet T → T ⊆ A.regularOrbitLocus → A.HasQuotientRegularCarrierClass T x.val.val →
      R.oddCarrier =ᵐ[(μH[1] : Measure (Torus basis))] torusOrbitProjection G basis ⁻¹' T →
      A.quotientRelativeBoundaryMeasure hEffective x = (μH[1] : Measure (TorusOrbit G basis)).restrict T ∧
      ∀ B : ℝ, A.HasRelativePolyhedralMassBound x.val.val B ↔ (μH[1] : Measure (TorusOrbit G basis)).real T ≤ B := by
  let _ := A.torusMulAction
  let _ := A.orbitMetric
  intro x R T hR hClass hMin hT hReg hTC hEq
  obtain ⟨y, hY, _, hMeasure, hMass⟩ :=
    A.exists_relativeRegularCarrier_of_massAttaining_oddCarrier R hMin.le T hT hReg hEq
  have hModel := A.quotientRelativeBoundaryMeasure_eq_normalizedOrbitMeasure_of_rectifiableTransfer
    hEffective x R hR hClass hMin
  exact ⟨hModel.trans hMeasure, hY.unique A hTC ▸ hMass⟩

end MinMax.FlatTorus.AffineTorusAction
