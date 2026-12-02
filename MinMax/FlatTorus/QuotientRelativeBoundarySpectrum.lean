import MinMax.FlatTorus.AmbientBoundarySpectrum
import MinMax.FlatTorus.QuotientRelativeBoundaryIsometry

/-! # Exact widths in the relative polyhedral boundary completion -/

namespace MinMax.FlatTorus.AffineTorusAction

open MeasureTheory Metric ProjectiveSignSimplices Set Topology UnitGridFace
open scoped ENNReal

variable {G : Type*} [Group G] [Fintype G] {basis : LatticeBasis} (A : AffineTorusAction G basis)
variable (hEffective : ∀ g : G, A.linear g = 1 → A.translation g = 0 → g = 1)

attribute [local instance] torusAmbientPolyhedralFlatGroup

private noncomputable def quotientRelativeBoundaryHomeomorph : letI := A.torusMulAction
    IndicatorFilling.ComplementQuotient (torusOrbitArea G basis) ≃ₜ A.completedRelativePolyhedralBoundaries := by
  let _ := A.torusMulAction
  let _ := quotientLiftedIndicatorFlatMetric (G := G) (basis := basis)
  exact (A.relativePolyhedralBoundaryCompletionIsometry hEffective).symm.toHomeomorph

/-- The complementary quotient fillings cover the relative boundary completion. -/
noncomputable def quotientRelativeFillingProjection : letI := A.torusMulAction
    IndicatorFilling (torusOrbitArea G basis) → A.completedRelativePolyhedralBoundaries := by
  let _ := A.torusMulAction
  exact A.quotientRelativeBoundaryHomeomorph hEffective ∘ IndicatorFilling.project (torusOrbitArea G basis)

theorem isAddQuotientCoveringMap_quotientRelativeFillingProjection : letI := A.torusMulAction
    IsAddQuotientCoveringMap (A.quotientRelativeFillingProjection hEffective) (ZMod 2) := by
  let _ := A.torusMulAction
  exact isAddQuotientCoveringMap_comp_homeomorph
    (IndicatorFilling.isAddQuotientCoveringMap_project _ A.torusOrbitArea_ne_zero)
    (A.quotientRelativeBoundaryHomeomorph hEffective)

/-- Relative completed boundaries with finite quotient perimeter. -/
abbrev FinitePerimeterQuotientRelativeBoundary : letI := A.torusMulAction; Type :=
  let _ := A.torusMulAction
  {x : A.completedRelativePolyhedralBoundaries // torusIndicatorClassPerimeter
    (liftTorusOrbitFillingClass ((A.quotientRelativeBoundaryHomeomorph hEffective).symm x)) ≠ ∞}

/-- The quotient perimeter measure of a completed relative boundary. -/
noncomputable def quotientRelativeBoundaryMeasure : letI := A.torusMulAction
    A.FinitePerimeterQuotientRelativeBoundary hEffective → Measure (TorusOrbit G basis) := by
  let _ := A.torusMulAction
  exact fun x => A.quotientClassBoundaryMeasure
    ⟨(A.quotientRelativeBoundaryHomeomorph hEffective).symm x.val, x.property⟩

/-- A cubical sweepout in the relative flat boundary completion. -/
structure QuotientRelativeSweepout {ι : Type} [Fintype ι] [DecidableEq ι]
    (K : UnitGridComplex ι) (n : ℕ) where
  slice : letI := A.torusMulAction
    K.skeleton (Fintype.card ι) → A.FinitePerimeterQuotientRelativeBoundary hEffective
  continuous_slice : letI := A.torusMulAction
    Continuous fun x => (slice x).val
  detects : letI := A.torusMulAction
    DetectsCoverPower (A.isAddQuotientCoveringMap_quotientRelativeFillingProjection hEffective) n
      ⟨fun x => (slice x).val, continuous_slice⟩
  noConcentration : letI := A.torusMulAction
    letI := A.orbitMetric
    ∀ ε : ℝ, 0 < ε → ∃ r > 0, ∀ x q,
      A.quotientRelativeBoundaryMeasure hEffective (slice x) (ball q r) ≤ ENNReal.ofReal ε

noncomputable def QuotientRelativeSweepout.maxMass {ι : Type} [Fintype ι] [DecidableEq ι]
    {K : UnitGridComplex ι} {n : ℕ} (s : A.QuotientRelativeSweepout hEffective K n) : ℝ≥0∞ :=
  let _ := A.torusMulAction
  ⨆ x, A.quotientRelativeBoundaryMeasure hEffective (s.slice x) univ

/-- The widths of the relative polyhedral boundary completion, with
quotient perimeter as the mass of a slice. -/
noncomputable def quotientRelativeWidth (n : ℕ) : ℝ≥0∞ :=
  sInf {M | ∃ (ι : Type) (f : Fintype ι) (d : DecidableEq ι) (K : @UnitGridComplex ι d),
    ∃ s : @QuotientRelativeSweepout _ _ _ _ A hEffective ι f d K n, s.maxMass A hEffective = M}

noncomputable def QuotientRelativeSweepout.toDensity {ι : Type} [Fintype ι] [DecidableEq ι]
    {K : UnitGridComplex ι} {n : ℕ} (s : A.QuotientRelativeSweepout hEffective K n) : A.QuotientDensitySweepout K n := by
  let _ := A.torusMulAction
  let _ := A.orbitMetric
  let e := A.quotientRelativeBoundaryHomeomorph hEffective
  let F (x : K.skeleton (Fintype.card ι)) : FinitePerimeterQuotientIndicatorClass G basis :=
    ⟨e.symm (s.slice x).val, (s.slice x).property⟩
  refine ⟨F, e.symm.continuous.comp s.continuous_slice, ?_, s.noConcentration⟩
  apply DetectsCoverPower.map_baseHomeomorph (A.isAddQuotientCoveringMap_quotientRelativeFillingProjection hEffective)
    _ e.symm (fun z => (e.symm_apply_apply (IndicatorFilling.project (torusOrbitArea G basis) z)).symm) s.detects

theorem QuotientRelativeSweepout.maxMass_toDensity {ι : Type} [Fintype ι] [DecidableEq ι]
    {K : UnitGridComplex ι} {n : ℕ} (s : A.QuotientRelativeSweepout hEffective K n) :
    (s.toDensity A hEffective).maxMass A = s.maxMass A hEffective := rfl

private noncomputable def finitePerimeterQuotientRelativeLift : letI := A.torusMulAction
    FinitePerimeterQuotientIndicatorClass G basis → A.FinitePerimeterQuotientRelativeBoundary hEffective := by
  let _ := A.torusMulAction
  intro u
  let e := A.quotientRelativeBoundaryHomeomorph hEffective
  refine ⟨e u.val, ?_⟩
  change torusIndicatorClassPerimeter (liftTorusOrbitFillingClass (e.symm (e u.val))) ≠ ∞
  rw [e.symm_apply_apply]
  exact u.property

private theorem quotientRelativeBoundaryMeasure_lift : letI := A.torusMulAction
    ∀ u : FinitePerimeterQuotientIndicatorClass G basis,
      A.quotientRelativeBoundaryMeasure hEffective (A.finitePerimeterQuotientRelativeLift hEffective u) =
        A.quotientClassBoundaryMeasure u := by
  let _ := A.torusMulAction
  intro u
  let e := A.quotientRelativeBoundaryHomeomorph hEffective
  change A.quotientClassBoundaryMeasure ⟨e.symm (e u.val), _⟩ = _
  congr 1
  exact FinitePerimeterQuotientIndicatorClass.ext (e.symm_apply_apply u.val)

noncomputable def QuotientDensitySweepout.toRelative {ι : Type} [Fintype ι] [DecidableEq ι]
    {K : UnitGridComplex ι} {n : ℕ} (s : A.QuotientDensitySweepout K n) : A.QuotientRelativeSweepout hEffective K n := by
  let _ := A.torusMulAction
  let _ := A.orbitMetric
  let e := A.quotientRelativeBoundaryHomeomorph hEffective
  let F (x : K.skeleton (Fintype.card ι)) := A.finitePerimeterQuotientRelativeLift hEffective (s.slice x)
  refine ⟨F, e.continuous.comp s.continuous_slice, ?_, ?_⟩
  · let X := K.skeleton (Fintype.card ι)
    let μ := torusOrbitArea G basis
    let b : C(X, IndicatorFilling.ComplementQuotient μ) := ⟨fun x => (s.slice x).val, s.continuous_slice⟩
    let E : C(IndicatorFilling.ComplementQuotient μ, A.completedRelativePolyhedralBoundaries) := ⟨e, e.continuous⟩
    change DetectsCoverPower (A.isAddQuotientCoveringMap_quotientRelativeFillingProjection hEffective) n (E.comp b)
    exact DetectsCoverPower.map_baseHomeomorph (b := b)
      (IndicatorFilling.isAddQuotientCoveringMap_project μ A.torusOrbitArea_ne_zero)
      (A.isAddQuotientCoveringMap_quotientRelativeFillingProjection hEffective) e (fun _ => rfl) s.detects
  · intro ε hε
    obtain ⟨r, hr, hm⟩ := s.noConcentration ε hε
    refine ⟨r, hr, fun x q => ?_⟩
    change A.quotientRelativeBoundaryMeasure hEffective (A.finitePerimeterQuotientRelativeLift hEffective (s.slice x))
      (ball q r) ≤ _
    rw [A.quotientRelativeBoundaryMeasure_lift hEffective]
    exact hm x q

theorem QuotientDensitySweepout.maxMass_toRelative {ι : Type} [Fintype ι] [DecidableEq ι]
    {K : UnitGridComplex ι} {n : ℕ} (s : A.QuotientDensitySweepout K n) :
    (s.toRelative A hEffective).maxMass A hEffective = s.maxMass A := by
  let _ := A.torusMulAction
  unfold QuotientRelativeSweepout.maxMass QuotientDensitySweepout.maxMass
  apply iSup_congr
  intro x
  exact congrArg (fun μ : Measure (TorusOrbit G basis) => μ univ)
    (A.quotientRelativeBoundaryMeasure_lift hEffective (s.slice x))

theorem quotientRelativeWidth_eq_quotientDensityWidth (n : ℕ) :
    A.quotientRelativeWidth hEffective n = A.quotientDensityWidth n := by
  apply le_antisymm <;> apply le_sInf
  · rintro _ ⟨ι, f, d, K, s, rfl⟩
    exact sInf_le ⟨ι, f, d, K, s.toRelative A hEffective, s.maxMass_toRelative A hEffective⟩
  · rintro _ ⟨ι, f, d, K, s, rfl⟩
    exact sInf_le ⟨ι, f, d, K, s.toDensity A hEffective, s.maxMass_toDensity A hEffective⟩

/-- The exact polygon formula for widths in the relative polyhedral boundary completion. -/
theorem quotientRelativeWidth_eq_quotientPolygonWidth (n : ℕ) : letI := A.frequencyMulAction
    A.quotientRelativeWidth hEffective n = quotientPolygonWidth A.frequencyPhase (n + 1) := by
  let _ := A.frequencyMulAction
  rw [A.quotientRelativeWidth_eq_quotientDensityWidth hEffective, A.quotientDensityWidth_eq_quotientPolygonWidth hEffective]

end MinMax.FlatTorus.AffineTorusAction
