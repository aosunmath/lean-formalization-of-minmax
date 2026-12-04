import MinMax.FlatTorus.QuotientMixedRegularParity
import MinMax.FlatTorus.QuotientMixedRegularTransfer
import MinMax.FlatTorus.QuotientProjectedMixedFlatCosts
import MinMax.FlatTorus.QuotientProjectedNormalFlatCompletion
import MinMax.FlatTorus.TorusLocalDensityBoundaryComparison
import MinMax.FlatTorus.TorusLocalIntegerDensityReplacement
import MinMax.FlatTorus.TorusParityPerimeterAcrossAffineSingularStrata
import Mathlib.Topology.Compactness.Lindelof

/-! # Detection of projected mixed flat classes by relative metric tests -/

namespace MinMax.FlatTorus.AffineTorusAction

open Filter Function MeasureTheory Set UniformSpace
open MinMax.MetricCurrent

variable {G : Type*} [Group G] [Fintype G] {basis : LatticeBasis} (A : AffineTorusAction G basis)

attribute [local instance] torusAmbientPolyhedralFlatGroup

private theorem ae_eq_inter_of_eq_on_open_neighborhoods {X : Type*} [TopologicalSpace X]
    [SecondCountableTopology X] [MeasurableSpace X] {μ : Measure X} {O S T : Set X}
    (hO : MeasurableSet O)
    (hLocal : ∀ x ∈ O, ∃ U : Set X, IsOpen U ∧ x ∈ U ∧ U ⊆ O ∧ S =ᵐ[μ.restrict U] T) :
    S ∩ O =ᵐ[μ] T ∩ O := by
  choose U hOpen hMem hSub hAe using fun x : O => hLocal x x.property
  have hCover : O ⊆ ⋃ x : O, U x := fun x hx => mem_iUnion.mpr ⟨⟨x, hx⟩, hMem ⟨x, hx⟩⟩
  obtain ⟨s, hs, hCov⟩ := (HereditarilyLindelofSpace.isLindelof O).elim_countable_subcover U hOpen hCover
  have hEq : O = ⋃ x ∈ s, U x := hCov.antisymm (iUnion₂_subset fun x _ => hSub x)
  have hAgreement : S =ᵐ[μ.restrict O] T := by
    rw [hEq]
    exact (ae_restrict_biUnion_iff U hs _).mpr fun x _ => hAe x
  filter_upwards [(ae_restrict_iff' hO).mp hAgreement] with x hx
  change (x ∈ S ∧ x ∈ O) = (x ∈ T ∧ x ∈ O)
  by_cases h : x ∈ O
  · simpa only [h, and_true] using hx h
  · simp [h]

private theorem exists_closed_rectifiable_parityBoundary
    (hEffective : ∀ g : G, A.linear g = 1 → A.translation g = 0 → g = 1)
    (S : TorusIntegerRectifiableOne basis) (v : torusIntegerAreaDensities basis)
    (hLocal : letI := A.torusMulAction
      ∀ ω : SmoothTorusOneForm basis,
        tsupport (fun x => ω.val x) ⊆ torusOrbitProjection G basis ⁻¹' A.regularOrbitLocus →
        areaDensityBoundary ω.val ω.property v.val = vectorMeasureOneFormEval S.toVectorMeasure ω.val) :
    ∃ V : TorusIntegerRectifiableOne basis,
      HasTorusFiniteOrientedBoundary V.toVectorMeasure 0 ∧
      V.modTwoClass = torusIntegerDensityAmbientBoundary basis v ∧
      (∀ ω : SmoothTorusOneForm basis,
        areaDensityBoundary ω.val ω.property (densityParity v.val) =
          vectorMeasureOneFormEval V.toVectorMeasure ω.val) ∧
      V.toVectorMeasure.variation = (μH[1] : Measure (Torus basis)).restrict V.oddCarrier := by
  obtain ⟨U, hFin, hU⟩ := A.exists_densityParityFillingBoundary_of_regular_boundary hEffective
    v.val v.property S.toVectorMeasure hLocal
  let f := densityParityFilling v.val v.property
  let g : FinitePerimeterFilling basis := ⟨f, (torusAreaDensityPerimeter_ne_top_iff f.val).mpr ⟨U, hFin, hU⟩⟩
  obtain ⟨V, hClosed, hBoundary, hVariation⟩ := exists_rectifiableBoundary_with_oddCarrier g
  have hInt : ∀ᵐ x ∂latticeArea basis, ∃ k : ℤ, f.val x = k := f.property.mono fun _ h =>
    h.elim (fun h₀ => ⟨0, by simpa only [Int.cast_zero] using h₀⟩)
      (fun h₁ => ⟨1, by simpa only [Int.cast_one] using h₁⟩)
  have hClass := V.modTwoClass_eq_integerDensityAmbientBoundary ⟨f.val, hInt⟩ hBoundary
  change V.modTwoClass = torusIndicatorBoundaryInAmbientCompletion basis
    (IndicatorFilling.project (latticeArea basis) (densityParityFilling f.val hInt)) at hClass
  rw [show densityParityFilling f.val hInt = f from Subtype.ext (densityParity_eq_of_indicator f)] at hClass
  exact ⟨V, hClosed, hClass, hBoundary, hVariation⟩

theorem relativeProjectedMixedReduction_eq_zero_of_tests_of_parity
    (hEffective : ∀ g : G, A.linear g = 1 → A.translation g = 0 → g = 1) :
    letI := A.torusMulAction
    letI := A.orbitMetric
    let O := torusOrbitProjection G basis ⁻¹' A.regularOrbitLocus
    (∀ (S : TorusIntegerRectifiableOne basis) (v : torusIntegerAreaDensities basis),
      (∀ ω : SmoothTorusOneForm basis, tsupport (fun x => ω.val x) ⊆ O →
        areaDensityBoundary ω.val ω.property v.val = vectorMeasureOneFormEval S.toVectorMeasure ω.val) →
      ∃ V : TorusIntegerRectifiableOne basis,
        HasTorusFiniteOrientedBoundary V.toVectorMeasure 0 ∧
        V.modTwoClass = torusIntegerDensityAmbientBoundary basis v ∧
        S.oddCarrier ∩ O =ᵐ[(μH[1] : Measure (Torus basis))] V.oddCarrier ∩ O) →
    ∀ P : TorusIntegerFlatPresentation basis,
      A.relativeProjectedMixedAction P = 0 → A.relativeProjectedMixedReduction P = 0 := by
  let _ := A.torusMulAction
  let _ := A.orbitMetric
  dsimp only
  intro hParity P hP
  obtain ⟨R, hR⟩ := P.1.property
  let u := P.2
  have hPRep : P = (R.toRectifiableMeasure, u) :=
    Prod.ext (Subtype.ext hR.symm) rfl
  have hTest : ∀ f π, A.IsRelativeCoefficientTest f →
      (A.quotientRectifiableMetricOneCurrent R).action f π +
        A.quotientMetricAreaAction u.val (LipschitzTest.const 1) f π = 0 := by
    intro f π hf
    simpa only [hPRep, A.relativeProjectedMixedAction_apply, Pi.zero_apply] using
      congrFun (congrFun hP ⟨f, hf⟩) π
  obtain ⟨S, v, hS, hV, hSInv, hVInv, _⟩ := A.exists_integralFlatOrbitSum_presentation R u
  have hOrbitTest := A.relativeMetricTests_vanish_of_integralFlatOrbitSum R S u v hS hV hTest
  have hLocal := A.mixedDeRhamEval_eq_zero_of_relativeMetricVanishing_on_regular S v.val hSInv hVInv hOrbitTest
  obtain ⟨N, hN⟩ := (-S.toRectifiableMeasure).property
  have hNeg : N.toVectorMeasure = -S.toVectorMeasure := hN
  obtain ⟨V, hVClosed, hVClass, hOdd⟩ := hParity N v (fun ω hω => by
    have h := hLocal ω hω
    rw [hNeg, vectorMeasureOneFormEval_neg]
    linarith only [h])
  have hNOdd := N.oddCarrier_ae_eq_of_variation_eq S (by rw [hNeg, VectorMeasure.variation_neg])
  rw [hPRep, A.relativeProjectedMixedReduction_apply]
  apply A.projectRelative_mixed_eq_zero_of_regular_parity hEffective R S V u v hS hV hVClosed hVClass
  exact (ae_eq_set_inter hNOdd.symm Filter.EventuallyEq.rfl).trans hOdd

/-- A local finite-boundary replacement for the signed density suffices
to detect the class of every mixed relative action by its metric tests. -/
theorem relativeProjectedMixedReduction_eq_zero_of_tests_of_local_replacements
    (hEffective : ∀ g : G, A.linear g = 1 → A.translation g = 0 → g = 1) :
    letI := A.torusMulAction
    letI := A.orbitMetric
    let O := torusOrbitProjection G basis ⁻¹' A.regularOrbitLocus
    (∀ (S : TorusIntegerRectifiableOne basis) (v : torusIntegerAreaDensities basis),
      (∀ ω : SmoothTorusOneForm basis, tsupport (fun x => ω.val x) ⊆ O →
        areaDensityBoundary ω.val ω.property v.val = vectorMeasureOneFormEval S.toVectorMeasure ω.val) →
      ∀ x ∈ O, ∃ (U : Set (Torus basis)) (w : torusIntegerAreaDensities basis)
        (Q : TorusIntegerRectifiableOne basis), IsOpen U ∧ x ∈ U ∧ U ⊆ O ∧
        (∀ᵐ y ∂latticeArea basis, y ∈ U → v.val y = w.val y) ∧
        (∀ ω : SmoothTorusOneForm basis, areaDensityBoundary ω.val ω.property w.val =
          vectorMeasureOneFormEval Q.toVectorMeasure ω.val)) →
    ∀ P : TorusIntegerFlatPresentation basis,
      A.relativeProjectedMixedAction P = 0 → A.relativeProjectedMixedReduction P = 0 := by
  let _ := A.torusMulAction
  let _ := A.orbitMetric
  dsimp only
  intro hReplace
  apply A.relativeProjectedMixedReduction_eq_zero_of_tests_of_parity hEffective
  intro S v hLocal
  let O := torusOrbitProjection G basis ⁻¹' A.regularOrbitLocus
  have hO : IsOpen O := A.isOpen_regularOrbitLocus.preimage (continuous_torusOrbitProjection G basis)
  obtain ⟨V, hClosed, hClass, hV, hVar⟩ := A.exists_closed_rectifiable_parityBoundary hEffective S v hLocal
  refine ⟨V, hClosed, hClass, ae_eq_inter_of_eq_on_open_neighborhoods hO.measurableSet ?_⟩
  intro x hx
  obtain ⟨U, w, Q, hU, hxU, hSub, hAgree, hQ⟩ := hReplace S v hLocal x hx
  obtain ⟨B, hBFin, hB⟩ := A.exists_densityParityFillingBoundary_of_regular_boundary hEffective
    w.val w.property Q.toVectorMeasure (fun ω _ => hQ ω)
  let _ := hBFin
  have hOdd := oddCarrier_inter_ae_eq_of_local_density_replacement v.val w.val w.property S Q V B U hU
    hAgree (fun ω hω => hLocal ω (hω.trans hSub)) hQ hV hB hVar
  have hEq : S.oddCarrier =ᵐ[(μH[1] : Measure (Torus basis)).restrict U] V.oddCarrier := by
    apply (ae_restrict_iff' hU.measurableSet).mpr
    filter_upwards [hOdd] with y hy hyU
    change (y ∈ S.oddCarrier ∧ y ∈ U) = (y ∈ V.oddCarrier ∧ y ∈ U) at hy
    simpa only [hyU, and_true] using hy
  exact ⟨U, hU, hxU, hSub, hEq⟩

/-- If a signed mixed projected action vanishes on all relative Lipschitz
tests, its reduction is zero in the formal relative flat completion. -/
theorem relativeProjectedMixedReduction_eq_zero_of_tests
    (hEffective : ∀ g : G, A.linear g = 1 → A.translation g = 0 → g = 1) :
    letI := A.torusMulAction
    letI := A.orbitMetric
    ∀ P : TorusIntegerFlatPresentation basis,
      A.relativeProjectedMixedAction P = 0 → A.relativeProjectedMixedReduction P = 0 := by
  let _ := A.torusMulAction
  let _ := A.orbitMetric
  apply A.relativeProjectedMixedReduction_eq_zero_of_tests_of_local_replacements hEffective
  intro S v hLocal x hx
  let O := torusOrbitProjection G basis ⁻¹' A.regularOrbitLocus
  have hO : IsOpen O := A.isOpen_regularOrbitLocus.preimage (continuous_torusOrbitProjection G basis)
  exact exists_local_integerDensity_with_rectifiable_boundary v S O hO hLocal x hx

/-- The cost infimum for projected rectifiable actions agrees with the
formal flat norm when the filling ranges over all integer `L¹` densities. -/
theorem sInf_relativeProjectedMixedFlatCosts_eq_formal_norm
    (hEffective : ∀ g : G, A.linear g = 1 → A.translation g = 0 → g = 1)
    (T : TorusIntegerRectifiableOne basis) :
    letI := A.torusMulAction
    letI := A.orbitMetric
    sInf (A.relativeProjectedMixedFlatCosts (T.toRectifiableMeasure, 0)) =
      ‖A.projectRelativePolyhedralOneCompletion T.modTwoClass‖ :=
  A.sInf_relativeProjectedMixedFlatCosts_eq_norm hEffective T
    (A.relativeProjectedMixedReduction_eq_zero_of_tests hEffective)

/-- The unrestricted projected mixed cost induces the same distance on
projected rectifiable relative classes as the formal flat completion. -/
theorem sInf_relativeProjectedMixedFlatCosts_sub_eq_dist
    (hEffective : ∀ g : G, A.linear g = 1 → A.translation g = 0 → g = 1)
    (R S : TorusIntegerRectifiableOne basis) :
    letI := A.torusMulAction
    letI := A.orbitMetric
    letI := A.relativeProjectedNormalFlatGroup hEffective
    sInf (A.relativeProjectedMixedFlatCosts
      ((R.toRectifiableMeasure, 0) - (S.toRectifiableMeasure, 0))) =
      dist (A.relativeProjectedRectifiableMetricClass R) (A.relativeProjectedRectifiableMetricClass S) := by
  let _ := A.torusMulAction
  let _ := A.orbitMetric
  let _ := A.relativeProjectedNormalFlatGroup hEffective
  obtain ⟨D, hD⟩ := (R.toRectifiableMeasure - S.toRectifiableMeasure).property
  have hDR : D.toRectifiableMeasure = R.toRectifiableMeasure - S.toRectifiableMeasure := Subtype.ext hD
  have hDiff : ((R.toRectifiableMeasure, 0) - (S.toRectifiableMeasure, 0) :
      TorusIntegerFlatPresentation basis) = (D.toRectifiableMeasure, 0) := Prod.ext hDR.symm (sub_self _)
  rw [hDiff, A.sInf_relativeProjectedMixedFlatCosts_eq_formal_norm hEffective,
    ← (A.isometry_relativeProjectedRectifiableMetricToCompletion hEffective).dist_eq,
    A.relativeProjectedRectifiableMetricToCompletion_class, A.relativeProjectedRectifiableMetricToCompletion_class,
    dist_eq_norm, ← map_sub]
  congr 2
  rw [← torusIntegerRectifiableOneReduction_of_presentation, hDR, map_sub,
    torusIntegerRectifiableOneReduction_of_presentation, torusIntegerRectifiableOneReduction_of_presentation]

end MinMax.FlatTorus.AffineTorusAction
