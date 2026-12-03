import MinMax.FlatTorus.QuotientRectifiableBoundaryMeasure

/-! # Widths using rectifiable transfer representatives -/

namespace MinMax.FlatTorus.AffineTorusAction

open MeasureTheory Metric ProjectiveSignSimplices Set
open scoped ENNReal

variable {G : Type*} [Group G] [Fintype G] {basis : LatticeBasis} (A : AffineTorusAction G basis)
variable (hEffective : ∀ g : G, A.linear g = 1 → A.translation g = 0 → g = 1)

attribute [local instance] torusAmbientPolyhedralFlatGroup

/-- A relative boundary sweepout whose masses are measured using closed, mass-attaining
integer rectifiable representatives of the torus transfers. -/
structure QuotientRelativeRectifiableSweepout {ι : Type} [Fintype ι] [DecidableEq ι]
    (K : UnitGridComplex ι) (n : ℕ) where
  slice : letI := A.torusMulAction
    K.skeleton (Fintype.card ι) → A.FinitePerimeterQuotientRelativeBoundary hEffective
  continuous_slice : letI := A.torusMulAction
    Continuous fun x => (slice x).val
  detects : letI := A.torusMulAction
    DetectsCoverPower (A.isAddQuotientCoveringMap_quotientRelativeFillingProjection hEffective) n
      ⟨fun x => (slice x).val, continuous_slice⟩
  representative : K.skeleton (Fintype.card ι) → TorusIntegerRectifiableOne basis
  representative_closed : ∀ x, HasTorusFiniteOrientedBoundary (representative x).toVectorMeasure 0
  representative_class : letI := A.torusMulAction
    ∀ x, (representative x).modTwoClass = A.relativePolyhedralTransferOneCompletion (slice x).val.val
  representative_minimal : ∀ x, (representative x).toVectorMeasure.variation.real univ =
    sInf {b | HasTorusAmbientMassBound (representative x).modTwoClass b}
  noConcentration : letI := A.torusMulAction
    letI := A.orbitMetric
    ∀ ε : ℝ, 0 < ε → ∃ r > 0, ∀ x q,
      A.normalizedOrbitMeasure (representative x).toVectorMeasure.variation (ball q r) ≤ ENNReal.ofReal ε

noncomputable def QuotientRelativeRectifiableSweepout.maxMass {ι : Type} [Fintype ι] [DecidableEq ι]
    {K : UnitGridComplex ι} {n : ℕ} (s : A.QuotientRelativeRectifiableSweepout hEffective K n) : ℝ≥0∞ :=
  let _ := A.torusMulAction
  ⨆ x, A.normalizedOrbitMeasure (s.representative x).toVectorMeasure.variation univ

theorem QuotientRelativeRectifiableSweepout.measure_eq {ι : Type} [Fintype ι] [DecidableEq ι]
    {K : UnitGridComplex ι} {n : ℕ} (s : A.QuotientRelativeRectifiableSweepout hEffective K n) :
    letI := A.torusMulAction
    ∀ x, A.quotientRelativeBoundaryMeasure hEffective (s.slice x) =
      A.normalizedOrbitMeasure (s.representative x).toVectorMeasure.variation := by
  let _ := A.torusMulAction
  intro x
  exact A.quotientRelativeBoundaryMeasure_eq_normalizedOrbitMeasure_of_rectifiableTransfer hEffective
    (s.slice x) (s.representative x) (s.representative_closed x) (s.representative_class x) (s.representative_minimal x)

noncomputable def QuotientRelativeRectifiableSweepout.toRelative {ι : Type} [Fintype ι] [DecidableEq ι]
    {K : UnitGridComplex ι} {n : ℕ} (s : A.QuotientRelativeRectifiableSweepout hEffective K n) :
    A.QuotientRelativeSweepout hEffective K n := by
  let _ := A.torusMulAction
  let _ := A.orbitMetric
  refine ⟨s.slice, s.continuous_slice, s.detects, ?_⟩
  intro ε hε
  obtain ⟨r, hr, h⟩ := s.noConcentration ε hε
  exact ⟨r, hr, fun x q => (s.measure_eq A hEffective x).symm ▸ h x q⟩

theorem QuotientRelativeRectifiableSweepout.maxMass_toRelative {ι : Type} [Fintype ι] [DecidableEq ι]
    {K : UnitGridComplex ι} {n : ℕ} (s : A.QuotientRelativeRectifiableSweepout hEffective K n) :
    (s.toRelative A hEffective).maxMass A hEffective = s.maxMass A hEffective := by
  let _ := A.torusMulAction
  exact iSup_congr fun x => congrArg (fun μ : Measure (TorusOrbit G basis) => μ univ) (s.measure_eq A hEffective x)

noncomputable def QuotientRelativeSweepout.toRectifiable {ι : Type} [Fintype ι] [DecidableEq ι]
    {K : UnitGridComplex ι} {n : ℕ} (s : A.QuotientRelativeSweepout hEffective K n) :
    A.QuotientRelativeRectifiableSweepout hEffective K n := by
  let _ := A.torusMulAction
  let _ := A.orbitMetric
  choose R hR hClass _ hMass hMeasure using fun x => A.exists_rectifiableCycle_for_relativeBoundaryMeasure hEffective (s.slice x)
  refine ⟨s.slice, s.continuous_slice, s.detects, R, hR, hClass, hMass, ?_⟩
  intro ε hε
  obtain ⟨r, hr, h⟩ := s.noConcentration ε hε
  exact ⟨r, hr, fun x q => (hMeasure x (R x) (hR x) rfl (hMass x)) ▸ h x q⟩

theorem QuotientRelativeSweepout.maxMass_toRectifiable {ι : Type} [Fintype ι] [DecidableEq ι]
    {K : UnitGridComplex ι} {n : ℕ} (s : A.QuotientRelativeSweepout hEffective K n) :
    (s.toRectifiable A hEffective).maxMass A hEffective = s.maxMass A hEffective :=
  ((s.toRectifiable A hEffective).maxMass_toRelative A hEffective).symm

/-- The quotient width computed from mass-attaining rectifiable transfer representatives. -/
noncomputable def quotientRelativeRectifiableWidth (n : ℕ) : ℝ≥0∞ :=
  sInf {M | ∃ (ι : Type) (f : Fintype ι) (d : DecidableEq ι) (K : @UnitGridComplex ι d),
    ∃ s : @QuotientRelativeRectifiableSweepout _ _ _ _ A hEffective ι f d K n, s.maxMass A hEffective = M}

theorem quotientRelativeRectifiableWidth_eq_quotientRelativeWidth (n : ℕ) :
    A.quotientRelativeRectifiableWidth hEffective n = A.quotientRelativeWidth hEffective n := by
  apply congrArg sInf
  ext M
  constructor
  · rintro ⟨ι, f, d, K, s, hs⟩
    exact ⟨ι, f, d, K, s.toRelative A hEffective, (s.maxMass_toRelative A hEffective).trans hs⟩
  · rintro ⟨ι, f, d, K, s, hs⟩
    exact ⟨ι, f, d, K, s.toRectifiable A hEffective, (s.maxMass_toRectifiable A hEffective).trans hs⟩

/-- The rectifiable transfer computation gives the exact quotient polygon width. -/
theorem quotientRelativeRectifiableWidth_eq_quotientPolygonWidth (n : ℕ) :
    letI := A.frequencyMulAction
    A.quotientRelativeRectifiableWidth hEffective n = quotientPolygonWidth A.frequencyPhase (n + 1) :=
  (A.quotientRelativeRectifiableWidth_eq_quotientRelativeWidth hEffective n).trans
    (A.quotientRelativeWidth_eq_quotientPolygonWidth hEffective n)

end MinMax.FlatTorus.AffineTorusAction

namespace MinMax.FlatTorus

open scoped ENNReal

/-- The rectifiable transfer width for the trivial action agrees with the torus polygon width. -/
theorem torusRectifiableTransferWidth_eq_polygonWidth (basis : LatticeBasis) (n : ℕ) :
    (AffineTorusAction.trivialAction basis).quotientRelativeRectifiableWidth
      (AffineTorusAction.trivialAction_effective basis) n = polygonWidth basis (n + 1) := by
  rw [(AffineTorusAction.trivialAction basis).quotientRelativeRectifiableWidth_eq_quotientPolygonWidth
    (AffineTorusAction.trivialAction_effective basis) n, AffineTorusAction.quotientPolygonWidth_trivialAction]

end MinMax.FlatTorus
