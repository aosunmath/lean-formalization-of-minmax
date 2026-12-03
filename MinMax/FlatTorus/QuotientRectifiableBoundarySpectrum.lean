import MinMax.FlatTorus.DensitySpectrumFormula
import MinMax.FlatTorus.QuotientRectifiableFlatCosts

/-! # Quotient widths defined using rectifiable decomposition costs -/

namespace MinMax.FlatTorus.AffineTorusAction

open Filter MeasureTheory Metric ProjectiveSignSimplices Set Topology
open scoped ENNReal

variable {G : Type*} [Group G] [Fintype G] {basis : LatticeBasis} (A : AffineTorusAction G basis)
variable (hEffective : ∀ g : G, A.linear g = 1 → A.translation g = 0 → g = 1)

include hEffective in
theorem continuous_quotientMassClass_iff_rectifiableBoundaryDist {X : Type*} [TopologicalSpace X] :
    letI := A.torusMulAction
    ∀ f : X → A.QuotientFinitePerimeterFilling,
      Continuous (fun x => (A.quotientMassClass (f x)).val) ↔
        ∀ x, ∀ ε > (0 : ℝ), ∀ᶠ y in 𝓝 x, A.quotientRectifiableBoundaryDist (f y) (f x) < ε := by
  let _ := A.torusMulAction
  let _ := quotientLiftedIndicatorFlatMetric (G := G) (basis := basis)
  intro f
  rw [continuous_iff_continuousAt]
  simp only [ContinuousAt, Metric.tendsto_nhds]
  simp only [A.quotientRectifiableBoundaryDist_eq_liftedFlatDist hEffective]
  rfl

/-- A cubical sweepout with continuity measured by rectifiable quotient
decomposition costs. The chosen representative fillings may vary without
a continuous choice of orientation. -/
structure QuotientRectifiableSweepout {ι : Type} [Fintype ι] [DecidableEq ι]
    (K : UnitGridComplex ι) (n : ℕ) where
  filling : K.skeleton (Fintype.card ι) → A.QuotientFinitePerimeterFilling
  flat : ∀ x, ∀ ε > (0 : ℝ), ∀ᶠ y in 𝓝 x, A.quotientRectifiableBoundaryDist (filling y) (filling x) < ε
  detects : letI := A.torusMulAction
    DetectsCoverPower
      (IndicatorFilling.isAddQuotientCoveringMap_project (torusOrbitArea G basis) A.torusOrbitArea_ne_zero) n
      ⟨fun x => (A.quotientMassClass (filling x)).val,
        (A.continuous_quotientMassClass_iff_rectifiableBoundaryDist hEffective filling).mpr flat⟩
  noConcentration : letI := A.torusMulAction
    letI := A.orbitMetric
    ∀ ε : ℝ, 0 < ε → ∃ r > 0, ∀ x q,
      A.quotientClassBoundaryMeasure (A.quotientMassClass (filling x)) (ball q r) ≤ ENNReal.ofReal ε

noncomputable def QuotientRectifiableSweepout.maxMass {ι : Type} [Fintype ι] [DecidableEq ι]
    {K : UnitGridComplex ι} {n : ℕ} (s : A.QuotientRectifiableSweepout hEffective K n) : ℝ≥0∞ :=
  letI := A.torusMulAction
  ⨆ x, A.quotientClassBoundaryMeasure (A.quotientMassClass (s.filling x)) univ

noncomputable def QuotientRectifiableSweepout.toDensity {ι : Type} [Fintype ι] [DecidableEq ι]
    {K : UnitGridComplex ι} {n : ℕ} (s : A.QuotientRectifiableSweepout hEffective K n) :
    A.QuotientDensitySweepout K n := by
  let _ := A.torusMulAction
  exact ⟨fun x => A.quotientMassClass (s.filling x),
    (A.continuous_quotientMassClass_iff_rectifiableBoundaryDist hEffective s.filling).mpr s.flat,
    s.detects, s.noConcentration⟩

noncomputable def QuotientDensitySweepout.toRectifiable {ι : Type} [Fintype ι] [DecidableEq ι]
    {K : UnitGridComplex ι} {n : ℕ} (s : A.QuotientDensitySweepout K n) :
    A.QuotientRectifiableSweepout hEffective K n := by
  let _ := A.torusMulAction
  let _ := A.orbitMetric
  choose f hf using fun x => A.quotientMassClass_surjective (s.slice x)
  have hContinuous : Continuous fun x => (A.quotientMassClass (f x)).val := by
    simpa only [hf] using s.continuous_slice
  refine ⟨f, (A.continuous_quotientMassClass_iff_rectifiableBoundaryDist hEffective f).mp hContinuous, ?_, ?_⟩
  · convert s.detects using 2
    ext x
    exact congrArg FinitePerimeterQuotientIndicatorClass.val (hf x)
  · simpa only [hf] using s.noConcentration

theorem QuotientDensitySweepout.maxMass_toRectifiable {ι : Type} [Fintype ι] [DecidableEq ι]
    {K : UnitGridComplex ι} {n : ℕ} (s : A.QuotientDensitySweepout K n) :
    (s.toRectifiable A hEffective).maxMass A hEffective = s.maxMass A := by
  let _ := A.torusMulAction
  change (⨆ x, A.quotientClassBoundaryMeasure (A.quotientMassClass
    ((A.quotientMassClass_surjective (s.slice x)).choose)) univ) = _
  apply iSup_congr
  intro x
  rw [(A.quotientMassClass_surjective (s.slice x)).choose_spec]

/-- Widths defined using regular rectifiable quotient decomposition costs. -/
noncomputable def quotientRectifiableWidth (n : ℕ) : ℝ≥0∞ :=
  sInf {M | ∃ (ι : Type) (f : Fintype ι) (d : DecidableEq ι) (K : @UnitGridComplex ι d),
    ∃ s : @QuotientRectifiableSweepout _ _ _ _ A hEffective ι f d K n, s.maxMass A hEffective = M}

theorem quotientRectifiableWidth_eq_quotientDensityWidth (n : ℕ) :
    A.quotientRectifiableWidth hEffective n = A.quotientDensityWidth n := by
  apply le_antisymm <;> apply le_sInf
  · rintro _ ⟨ι, f, d, K, s, rfl⟩
    exact sInf_le ⟨ι, f, d, K, s.toRectifiable A hEffective, s.maxMass_toRectifiable A hEffective⟩
  · rintro _ ⟨ι, f, d, K, s, rfl⟩
    exact sInf_le ⟨ι, f, d, K, s.toDensity A hEffective, rfl⟩

/-- The affine polygon formula holds for widths computed with rectifiable
decomposition costs for the flat continuity of boundary sweepouts. -/
theorem quotientRectifiableWidth_eq_quotientPolygonWidth (n : ℕ) : letI := A.frequencyMulAction
    A.quotientRectifiableWidth hEffective n = quotientPolygonWidth A.frequencyPhase (n + 1) := by
  let _ := A.frequencyMulAction
  rw [A.quotientRectifiableWidth_eq_quotientDensityWidth hEffective, A.quotientDensityWidth_eq_quotientPolygonWidth hEffective]

end MinMax.FlatTorus.AffineTorusAction

namespace MinMax.FlatTorus

open scoped ENNReal

/-- Rectifiable boundary widths on the torus are the case of the trivial
affine group. -/
noncomputable def torusRectifiableWidth (basis : LatticeBasis) : ℕ → ℝ≥0∞
  | 0 => 0
  | n + 1 => (AffineTorusAction.trivialAction basis).quotientRectifiableWidth
      (AffineTorusAction.trivialAction_effective basis) n

theorem torusRectifiableWidth_eq_polygonWidth (basis : LatticeBasis) (p : ℕ) :
    torusRectifiableWidth basis p = polygonWidth basis p := by
  rw [← torusDensityWidth_eq_polygonWidth]
  cases p with
  | zero => rfl
  | succ n =>
    exact (AffineTorusAction.trivialAction basis).quotientRectifiableWidth_eq_quotientDensityWidth
      (AffineTorusAction.trivialAction_effective basis) n

end MinMax.FlatTorus
