import MinMax.FlatTorus.QuotientRelativeBoundarySpectrum
import MinMax.FlatTorus.TorusAmbientCyclesRectifiable
import MinMax.FlatTorus.TorusRectifiableRepresentativeEquivalence

/-! # Boundary mass measures from rectifiable representatives -/

namespace MinMax.FlatTorus

open MeasureTheory Set
open scoped ENNReal

variable {basis : LatticeBasis}

attribute [local instance] torusAmbientPolyhedralFlatGroup

/-- The least relaxed ambient mass of a finite-perimeter indicator boundary
equals the mass of its oriented distributional boundary. -/
theorem sInf_torusAmbientMassBounds_indicatorBoundary
    (f : IndicatorFilling (latticeArea basis)) (W : VectorMeasure (Torus basis) Plane)
    [IsFiniteMeasure W.variation]
    (hW : ∀ ω : SmoothTorusOneForm basis, areaDensityBoundary ω.val ω.property f.val =
      vectorMeasureOneFormEval W ω.val) :
    sInf {b | HasTorusAmbientMassBound
      (torusIndicatorBoundaryInAmbientCompletion basis (IndicatorFilling.project (latticeArea basis) f)) b} =
        W.variation.real univ := by
  let p := IndicatorFilling.project (latticeArea basis) f
  let x := torusIndicatorBoundaryInAmbientCompletion basis p
  have hPer : torusIndicatorClassPerimeter p = W.variation univ := by
    rw [torusIndicatorClassPerimeter_project, torusAreaDensityPerimeter_eq_variation_univ f.val W hW]
  have hUpper : HasTorusAmbientMassBound x (W.variation.real univ) := by
    apply (hasTorusAmbientMassBound_iff_indicatorPerimeter_le p measureReal_nonneg).mpr
    rw [hPer, measureReal_def, ENNReal.ofReal_toReal (measure_ne_top _ _)]
  have hInf := hasTorusAmbientMassBound_sInf x hUpper
  have hPos : 0 ≤ sInf {b | HasTorusAmbientMassBound x b} :=
    (norm_nonneg x).trans (norm_le_of_hasTorusAmbientMassBound x hInf)
  have hLower := (hasTorusAmbientMassBound_iff_indicatorPerimeter_le p hPos).mp hInf
  rw [hPer] at hLower
  have hReal := ENNReal.toReal_mono ENNReal.ofReal_ne_top hLower
  rw [ENNReal.toReal_ofReal hPos] at hReal
  exact le_antisymm (csInf_le (bddBelow_torusAmbientMassBounds x) hUpper) hReal

/-- Every mass-attaining closed rectifiable representative of an indicator
boundary has the same variation measure as the indicator's oriented boundary. -/
theorem TorusIntegerRectifiableOne.variation_eq_of_indicatorBoundary_ambientMass_minimal
    (R : TorusIntegerRectifiableOne basis) (hR : HasTorusFiniteOrientedBoundary R.toVectorMeasure 0)
    (f : IndicatorFilling (latticeArea basis)) (W : VectorMeasure (Torus basis) Plane)
    [IsFiniteMeasure W.variation]
    (hW : ∀ ω : SmoothTorusOneForm basis, areaDensityBoundary ω.val ω.property f.val =
      vectorMeasureOneFormEval W ω.val)
    (hClass : R.modTwoClass = torusIndicatorBoundaryInAmbientCompletion basis (IndicatorFilling.project (latticeArea basis) f))
    (hMin : R.toVectorMeasure.variation.real univ = sInf {b | HasTorusAmbientMassBound R.modTwoClass b}) :
    R.toVectorMeasure.variation = W.variation := by
  have hMass : R.toVectorMeasure.variation.real univ = W.variation.real univ := by
    rw [hMin, hClass, sInf_torusAmbientMassBounds_indicatorBoundary f W hW]
  have h := (R.isTorusDensityRepresentative_iff_ambientBoundary hR _ _).mpr ⟨hClass, hMass⟩
  obtain ⟨z, hz⟩ := h.evenLabel
  exact parityRepresentative_variation_eq R.toVectorMeasure W z hz f h.parity hW hMass

namespace AffineTorusAction

variable {G : Type*} [Group G] [Fintype G] (A : AffineTorusAction G basis)

/-- The perimeter measure of a relative zero-component boundary is the
normalized orbit measure of every mass-attaining rectifiable torus transfer.
Such a representative exists, with zero oriented winding for the boundary
of a selected indicator filling. -/
theorem exists_rectifiableCycle_for_relativeBoundaryMeasure
    (hEffective : ∀ g : G, A.linear g = 1 → A.translation g = 0 → g = 1) :
    letI := A.torusMulAction
    ∀ x : A.FinitePerimeterQuotientRelativeBoundary hEffective,
      ∃ R : TorusIntegerRectifiableOne basis, HasTorusFiniteOrientedBoundary R.toVectorMeasure 0 ∧
        R.modTwoClass = A.relativePolyhedralTransferOneCompletion x.val.val ∧ R.toVectorMeasure univ = 0 ∧
        R.toVectorMeasure.variation.real univ = sInf {b | HasTorusAmbientMassBound R.modTwoClass b} ∧
        ∀ S : TorusIntegerRectifiableOne basis, HasTorusFiniteOrientedBoundary S.toVectorMeasure 0 →
          S.modTwoClass = R.modTwoClass →
          S.toVectorMeasure.variation.real univ = sInf {b | HasTorusAmbientMassBound S.modTwoClass b} →
          A.normalizedOrbitMeasure S.toVectorMeasure.variation = A.quotientRelativeBoundaryMeasure hEffective x := by
  let _ := A.torusMulAction
  let _ := quotientLiftedIndicatorFlatMetric (G := G) (basis := basis)
  intro x
  let e := A.relativePolyhedralBoundaryCompletionIsometry hEffective
  let c : FinitePerimeterQuotientIndicatorClass G basis := ⟨e x.val, x.property⟩
  obtain ⟨f, hf⟩ := A.quotientMassClass_surjective c
  let a := liftTorusOrbitFilling f.val
  obtain ⟨W, hFinite, hW⟩ := (torusAreaDensityPerimeter_ne_top_iff a.val).mp f.property
  let _ := hFinite
  have hFilling : IndicatorFilling.project (torusOrbitArea G basis) f.val = e x.val :=
    congrArg FinitePerimeterQuotientIndicatorClass.val hf
  have hTransfer : torusIndicatorBoundaryInAmbientCompletion basis (IndicatorFilling.project (latticeArea basis) a) =
      A.relativePolyhedralTransferOneCompletion x.val.val := by
    rw [← A.quotientAmbientBoundary_relativePolyhedralBoundaryCompletionIsometry hEffective x.val, ← hFilling]
    change _ = torusIndicatorBoundaryInAmbientCompletion basis
      (liftTorusOrbitFillingClass (IndicatorFilling.project (torusOrbitArea G basis) f.val))
    rw [liftTorusOrbitFillingClass_project]
  obtain ⟨hRep, hWind⟩ := isTorusDensityRepresentative_of_indicatorBoundary a W hW
  obtain ⟨R, hR, hClosed, hClass, hMass⟩ := (isTorusDensityRepresentative_iff_exists_rectifiable W _ _).mp hRep
  have hM : R.toVectorMeasure.variation.real univ = sInf {b | HasTorusAmbientMassBound R.modTwoClass b} := by
    rw [hClass, sInf_torusAmbientMassBounds_indicatorBoundary a W hW, hMass]
  refine ⟨R, hClosed, hClass.trans hTransfer, hR ▸ hWind, hM, fun S hSC hS hMin => ?_⟩
  have hVariation := S.variation_eq_of_indicatorBoundary_ambientMass_minimal hSC a W hW (hS.trans hClass) hMin
  have hMeasure := A.quotientClassBoundaryMeasure_quotientMassClass f W hW
  change A.quotientClassBoundaryMeasure (A.quotientMassClass f) = A.normalizedOrbitMeasure W.variation at hMeasure
  change A.normalizedOrbitMeasure S.toVectorMeasure.variation = A.quotientClassBoundaryMeasure c
  rw [hVariation, ← hMeasure, hf]

theorem quotientRelativeBoundaryMeasure_eq_normalizedOrbitMeasure_of_rectifiableTransfer
    (hEffective : ∀ g : G, A.linear g = 1 → A.translation g = 0 → g = 1) :
    letI := A.torusMulAction
    ∀ (x : A.FinitePerimeterQuotientRelativeBoundary hEffective) (R : TorusIntegerRectifiableOne basis),
      HasTorusFiniteOrientedBoundary R.toVectorMeasure 0 →
      R.modTwoClass = A.relativePolyhedralTransferOneCompletion x.val.val →
      R.toVectorMeasure.variation.real univ = sInf {b | HasTorusAmbientMassBound R.modTwoClass b} →
      A.quotientRelativeBoundaryMeasure hEffective x = A.normalizedOrbitMeasure R.toVectorMeasure.variation := by
  let _ := A.torusMulAction
  intro x R hR hClass hMass
  obtain ⟨S, _, hS, _, _, hMeasure⟩ := A.exists_rectifiableCycle_for_relativeBoundaryMeasure hEffective x
  exact (hMeasure R hR (hClass.trans hS.symm) hMass).symm

end AffineTorusAction

end MinMax.FlatTorus
