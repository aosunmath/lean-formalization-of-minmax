import MinMax.FlatTorus.IndicatorBoundaryMultiplicityOne
import MinMax.FlatTorus.QuotientBoundaryCarrier
import MinMax.FlatTorus.QuotientDensityLiftObstruction
import MinMax.FlatTorus.TorusDensityPerimeter

/-!
# Polygon lower bounds from finite-perimeter indicator families

Finiteness of test-defined perimeter supplies the boundary measure.
The multiplicity-one theorem supplies its measurable length carrier.
-/

namespace MinMax.FlatTorus

open MeasureTheory Set TopologicalSpace
open scoped ENNReal

variable {basis : LatticeBasis}

/-- A detecting torus indicator family with continuous finite perimeter
reaches the polygon width. -/
theorem exists_polygonWidth_le_perimeter_of_indicator_detection
    {X Z : Type*} [TopologicalSpace X] [CompactSpace X] [T2Space X] [PseudoMetrizableSpace X]
    [TopologicalSpace Z] [CompactSpace Z] [T2Space Z] [AddAction (ZMod 2) Z]
    (π : C(Z, X)) (hπ : IsAddQuotientCoveringMap π (ZMod 2)) (n : ℕ)
    (hDetect : ProjectiveSignSimplices.DetectsCoverPower hπ n (ContinuousMap.id X))
    (f : X → IndicatorFilling (latticeArea basis))
    (hClass : Continuous fun x => IndicatorFilling.project (latticeArea basis) (f x))
    (E : C(Z, IndicatorFilling (latticeArea basis)))
    (hE : ∀ z, IndicatorFilling.project (latticeArea basis) (E z) =
      IndicatorFilling.project (latticeArea basis) (f (π z)))
    (hComp : ∀ z, E ((1 : ZMod 2) +ᵥ z) = IndicatorFilling.complement (latticeArea basis) (E z))
    (hFinite : ∀ x, torusAreaDensityPerimeter (f x).val ≠ ∞)
    (hm : Continuous fun x => (torusAreaDensityPerimeter (f x).val).toReal) :
    ∃ x, polygonWidth basis (n + 1) ≤ torusAreaDensityPerimeter (f x).val := by
  choose W hWf hW using fun x => (torusAreaDensityPerimeter_ne_top_iff (f x).val).mp (hFinite x)
  let _ := hWf
  have hMass (x : X) : torusAreaDensityPerimeter (f x).val = (W x).variation univ :=
    torusAreaDensityPerimeter_eq_variation_univ (f x).val (W x) (hW x)
  have hm' : Continuous fun x => (W x).variation.real univ := by
    simpa only [hMass, Measure.real_def] using hm
  choose S hS _ hCarrier using fun x =>
    exists_multiplicityOne_carrier_of_areaIndicatorBoundary (f x) (W x) (hW x)
  obtain ⟨x, hx⟩ := exists_polygonWidth_le_mass_of_torusDensity_detection π hπ n hDetect
    f hClass E hE hComp W hW hm' S hS hCarrier
  exact ⟨x, (hMass x).symm ▸ hx⟩

namespace AffineTorusAction

variable {G : Type*} [Group G] [Finite G] (A : AffineTorusAction G basis)

/-- Every effective affine quotient boundary obtained from an invariant finite
indicator boundary has a measurable multiplicity-one regular carrier. -/
theorem exists_quotientBoundaryMeasure_eq_hausdorff_of_invariant_indicator
    (hEffective : ∀ g : G, A.linear g = 1 → A.translation g = 0 → g = 1)
    (f : IndicatorFilling (latticeArea basis))
    (hf : ∀ g : G, ∀ᵐ x ∂latticeArea basis, f.val (A.smulHomeomorph g⁻¹ x) = f.val x)
    (U : VectorMeasure (Torus basis) Plane) [IsFiniteMeasure U.variation]
    (hU : ∀ ω : SmoothTorusOneForm basis, areaDensityBoundary ω.val ω.property f.val =
      vectorMeasureOneFormEval U ω.val) :
    letI := A.torusMulAction
    letI := A.orbitMetric
    ∃ T : Set (TorusOrbit G basis), MeasurableSet T ∧
      Disjoint T (torusOrbitProjection G basis '' {x | ∃ g : G, g ≠ 1 ∧ A.smulHomeomorph g x = x}) ∧
      A.quotientBoundaryMeasure U = (μH[1] : Measure (TorusOrbit G basis)).restrict T := by
  obtain ⟨S, hS, _, hCarrier⟩ := exists_multiplicityOne_carrier_of_areaIndicatorBoundary f U hU
  exact A.exists_quotientBoundaryMeasure_eq_hausdorff_restrict hEffective f hf U hU S hS hCarrier

/-- A detecting quotient indicator family whose lifted perimeter is finite
and continuous reaches the quotient polygon width in the quotient normalization. -/
theorem exists_quotientPolygonWidth_le_perimeter_of_indicator_detection
    {X Z : Type*} [TopologicalSpace X] [CompactSpace X] [T2Space X] [PseudoMetrizableSpace X]
    [TopologicalSpace Z] [CompactSpace Z] [T2Space Z] [AddAction (ZMod 2) Z]
    (π : C(Z, X)) (hπ : IsAddQuotientCoveringMap π (ZMod 2)) (n : ℕ)
    (hDetect : ProjectiveSignSimplices.DetectsCoverPower hπ n (ContinuousMap.id X)) :
    letI := A.torusMulAction
    let ν := torusOrbitArea G basis
    ∀ (f : X → IndicatorFilling ν)
      (_ : Continuous fun x => IndicatorFilling.project ν (f x))
      (E : C(Z, IndicatorFilling ν))
      (_ : ∀ z, IndicatorFilling.project ν (E z) = IndicatorFilling.project ν (f (π z)))
      (_ : ∀ z, E ((1 : ZMod 2) +ᵥ z) = IndicatorFilling.complement ν (E z))
      (_ : ∀ x, torusAreaDensityPerimeter (liftTorusOrbitFilling (f x)).val ≠ ∞)
      (_ : Continuous fun x => (torusAreaDensityPerimeter (liftTorusOrbitFilling (f x)).val).toReal),
    letI := A.frequencyMulAction
    ∃ x, quotientPolygonWidth A.frequencyPhase (n + 1) ≤
      torusAreaDensityPerimeter (liftTorusOrbitFilling (f x)).val / (Nat.card G : ℝ≥0∞) := by
  let _ := A.torusMulAction
  intro ν f hClass E hE hComp hFinite hm
  let _ := A.frequencyMulAction
  let F := fun x => liftTorusOrbitFilling (f x)
  choose W hWf hW using fun x => (torusAreaDensityPerimeter_ne_top_iff (F x).val).mp (hFinite x)
  let _ := hWf
  have hMass (x : X) : torusAreaDensityPerimeter (F x).val = (W x).variation univ :=
    torusAreaDensityPerimeter_eq_variation_univ (F x).val (W x) (hW x)
  have hQuot (x : X) : A.quotientBoundaryMeasure (W x) univ =
      torusAreaDensityPerimeter (F x).val / (Nat.card G : ℝ≥0∞) := by
    rw [A.quotientBoundaryMeasure_apply (W x) _ MeasurableSet.univ, preimage_univ, hMass]
  have hCont : Continuous fun x => (A.quotientBoundaryMeasure (W x)).real univ := by
    simp only [Measure.real_def, hQuot, ENNReal.toReal_div, ENNReal.toReal_natCast]
    exact hm.div_const _
  choose S hS _ hCarrier using fun x =>
    exists_multiplicityOne_carrier_of_areaIndicatorBoundary (F x) (W x) (hW x)
  obtain ⟨x, hx⟩ := A.exists_quotientPolygonWidth_le_quotientBoundaryMeasure_of_detection
    π hπ n hDetect f hClass E hE hComp W hW hCont S hS hCarrier
  exact ⟨x, hQuot x ▸ hx⟩

end AffineTorusAction

end MinMax.FlatTorus
