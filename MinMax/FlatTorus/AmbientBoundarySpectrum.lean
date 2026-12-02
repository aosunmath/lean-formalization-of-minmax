import MinMax.FlatTorus.DensitySpectrumFormula
import MinMax.FlatTorus.QuotientAmbientPolyhedralLift
import MinMax.FlatTorus.TorusAmbientZeroComponent
import MinMax.VolumeSpectrum.CoverPowerBaseHomeomorph

/-! # Widths on the ambient flat boundary spaces -/

namespace MinMax.FlatTorus.AffineTorusAction

open MeasureTheory Metric ProjectiveSignSimplices Set Topology UnitGridFace
open scoped ENNReal

variable {G : Type*} [Group G] [Finite G] {basis : LatticeBasis} (A : AffineTorusAction G basis)

/-- The ambient range of the quotient boundary lift. -/
abbrev QuotientAmbientBoundaryRange : letI := A.torusMulAction; Type :=
  letI := A.torusMulAction
  range A.quotientAmbientBoundary

/-- The quotient filling classes with their lifted topology are
homeomorphic to their ambient flat boundary range. -/
noncomputable def quotientAmbientBoundaryHomeomorph :
    letI := A.torusMulAction
    IndicatorFilling.ComplementQuotient (torusOrbitArea G basis) ≃ₜ A.QuotientAmbientBoundaryRange := by
  letI := A.torusMulAction
  letI := torusAmbientPolyhedralFlatGroup basis
  letI := quotientLiftedIndicatorFlatMetric (G := G) (basis := basis)
  exact A.isClosedEmbedding_quotientAmbientBoundary.isEmbedding.toHomeomorph

/-- The two complementary quotient fillings cover the ambient boundary range. -/
noncomputable def quotientAmbientFillingProjection :
    letI := A.torusMulAction
    IndicatorFilling (torusOrbitArea G basis) → A.QuotientAmbientBoundaryRange := by
  letI := A.torusMulAction
  exact A.quotientAmbientBoundaryHomeomorph ∘ IndicatorFilling.project (torusOrbitArea G basis)

theorem isAddQuotientCoveringMap_quotientAmbientFillingProjection :
    letI := A.torusMulAction
    IsAddQuotientCoveringMap A.quotientAmbientFillingProjection (ZMod 2) := by
  let _ := A.torusMulAction
  exact isAddQuotientCoveringMap_comp_homeomorph
    (IndicatorFilling.isAddQuotientCoveringMap_project _ A.torusOrbitArea_ne_zero)
    A.quotientAmbientBoundaryHomeomorph

/-- Ambient lifted quotient boundaries with finite perimeter. -/
abbrev FinitePerimeterQuotientAmbientBoundary : letI := A.torusMulAction; Type :=
  letI := A.torusMulAction
  {x : A.QuotientAmbientBoundaryRange // torusIndicatorClassPerimeter
    (liftTorusOrbitFillingClass (A.quotientAmbientBoundaryHomeomorph.symm x)) ≠ ∞}

/-- The intrinsic quotient perimeter measure on the lifted boundary. -/
noncomputable def quotientAmbientBoundaryMeasure : letI := A.torusMulAction
    A.FinitePerimeterQuotientAmbientBoundary → Measure (TorusOrbit G basis) := by
  letI := A.torusMulAction
  exact fun c => A.quotientClassBoundaryMeasure ⟨A.quotientAmbientBoundaryHomeomorph.symm c.val, c.property⟩

/-- A finite cubical sweepout with slices in the ambient lifted quotient
boundary space and detection in the transported filling cover. -/
structure QuotientAmbientSweepout {ι : Type} [Fintype ι] [DecidableEq ι]
    (K : UnitGridComplex ι) (n : ℕ) where
  slice : letI := A.torusMulAction
    K.skeleton (Fintype.card ι) → A.FinitePerimeterQuotientAmbientBoundary
  continuous_slice : letI := A.torusMulAction
    Continuous fun x => (slice x).val
  detects : letI := A.torusMulAction
    DetectsCoverPower A.isAddQuotientCoveringMap_quotientAmbientFillingProjection n
      ⟨fun x => (slice x).val, continuous_slice⟩
  noConcentration : letI := A.torusMulAction
    letI := A.orbitMetric
    ∀ ε : ℝ, 0 < ε → ∃ r > 0, ∀ x q, A.quotientAmbientBoundaryMeasure (slice x) (ball q r) ≤ ENNReal.ofReal ε

noncomputable def QuotientAmbientSweepout.maxMass {ι : Type} [Fintype ι] [DecidableEq ι]
    {K : UnitGridComplex ι} {n : ℕ} (s : A.QuotientAmbientSweepout K n) : ℝ≥0∞ :=
  letI := A.torusMulAction
  ⨆ x, A.quotientAmbientBoundaryMeasure (s.slice x) univ

noncomputable def quotientAmbientWidth (n : ℕ) : ℝ≥0∞ :=
  sInf {M | ∃ (ι : Type) (f : Fintype ι) (d : DecidableEq ι) (K : @UnitGridComplex ι d),
    ∃ s : @QuotientAmbientSweepout _ _ _ _ A ι f d K n, s.maxMass A = M}

noncomputable def QuotientAmbientSweepout.toDensity {ι : Type} [Fintype ι] [DecidableEq ι]
    {K : UnitGridComplex ι} {n : ℕ} (s : A.QuotientAmbientSweepout K n) : A.QuotientDensitySweepout K n := by
  letI := A.torusMulAction
  letI := A.orbitMetric
  let e := A.quotientAmbientBoundaryHomeomorph
  let F (x : K.skeleton (Fintype.card ι)) : FinitePerimeterQuotientIndicatorClass G basis :=
    ⟨e.symm (s.slice x).val, (s.slice x).property⟩
  refine ⟨F, e.symm.continuous.comp s.continuous_slice, ?_, s.noConcentration⟩
  apply DetectsCoverPower.map_baseHomeomorph A.isAddQuotientCoveringMap_quotientAmbientFillingProjection _ e.symm
    (fun z => (e.symm_apply_apply (IndicatorFilling.project (torusOrbitArea G basis) z)).symm) s.detects

theorem QuotientAmbientSweepout.maxMass_toDensity {ι : Type} [Fintype ι] [DecidableEq ι]
    {K : UnitGridComplex ι} {n : ℕ} (s : A.QuotientAmbientSweepout K n) :
    (s.toDensity A).maxMass A = s.maxMass A := rfl

private noncomputable def finitePerimeterQuotientBoundaryLift : letI := A.torusMulAction
    FinitePerimeterQuotientIndicatorClass G basis → A.FinitePerimeterQuotientAmbientBoundary := by
  letI := A.torusMulAction
  intro f
  let e := A.quotientAmbientBoundaryHomeomorph
  exact ⟨e f.val, by rw [e.symm_apply_apply]; exact f.property⟩

private theorem quotientAmbientBoundaryMeasure_finitePerimeterLift : letI := A.torusMulAction
    ∀ f : FinitePerimeterQuotientIndicatorClass G basis,
      A.quotientAmbientBoundaryMeasure (A.finitePerimeterQuotientBoundaryLift f) =
        A.quotientClassBoundaryMeasure f := by
  let _ := A.torusMulAction
  intro f
  change A.quotientClassBoundaryMeasure ⟨A.quotientAmbientBoundaryHomeomorph.symm
    (A.quotientAmbientBoundaryHomeomorph f.val), _⟩ = _
  congr 1
  apply FinitePerimeterQuotientIndicatorClass.ext
  exact A.quotientAmbientBoundaryHomeomorph.symm_apply_apply f.val

set_option maxHeartbeats 1200000 in
noncomputable def QuotientDensitySweepout.toAmbient {ι : Type} [Fintype ι] [DecidableEq ι]
    {K : UnitGridComplex ι} {n : ℕ} (s : A.QuotientDensitySweepout K n) : A.QuotientAmbientSweepout K n := by
  letI := A.torusMulAction
  letI := A.orbitMetric
  let e := A.quotientAmbientBoundaryHomeomorph
  let F (x : K.skeleton (Fintype.card ι)) := A.finitePerimeterQuotientBoundaryLift (s.slice x)
  refine ⟨F, e.continuous.comp s.continuous_slice, ?_, ?_⟩
  · let X := K.skeleton (Fintype.card ι)
    let μ := torusOrbitArea G basis
    let b : C(X, IndicatorFilling.ComplementQuotient μ) := ⟨fun x => (s.slice x).val, s.continuous_slice⟩
    let E : C(IndicatorFilling.ComplementQuotient μ, A.QuotientAmbientBoundaryRange) := ⟨e, e.continuous⟩
    have hp : IsAddQuotientCoveringMap (IndicatorFilling.project μ) (ZMod 2) :=
      IndicatorFilling.isAddQuotientCoveringMap_project μ A.torusOrbitArea_ne_zero
    have hq : IsAddQuotientCoveringMap A.quotientAmbientFillingProjection (ZMod 2) :=
      A.isAddQuotientCoveringMap_quotientAmbientFillingProjection
    have hCover (z : IndicatorFilling μ) : A.quotientAmbientFillingProjection z = e (IndicatorFilling.project μ z) := rfl
    change DetectsCoverPower hq n (E.comp b)
    exact DetectsCoverPower.map_baseHomeomorph (b := b) hp hq e hCover s.detects
  · intro ε hε
    obtain ⟨r, hr, hR⟩ := s.noConcentration ε hε
    refine ⟨r, hr, fun x q => ?_⟩
    change A.quotientAmbientBoundaryMeasure (A.finitePerimeterQuotientBoundaryLift (s.slice x)) (ball q r) ≤ _
    rw [A.quotientAmbientBoundaryMeasure_finitePerimeterLift]
    exact hR x q

theorem QuotientDensitySweepout.maxMass_toAmbient {ι : Type} [Fintype ι] [DecidableEq ι]
    {K : UnitGridComplex ι} {n : ℕ} (s : A.QuotientDensitySweepout K n) :
    (s.toAmbient A).maxMass A = s.maxMass A := by
  let _ := A.torusMulAction
  unfold QuotientAmbientSweepout.maxMass QuotientDensitySweepout.maxMass
  congr 1
  funext x
  exact congrArg (fun μ : Measure (TorusOrbit G basis) => μ univ)
    (A.quotientAmbientBoundaryMeasure_finitePerimeterLift (s.slice x))

/-- The ambient and density sweepout problems have identical masses and widths. -/
theorem quotientAmbientWidth_eq_quotientDensityWidth (n : ℕ) :
    A.quotientAmbientWidth n = A.quotientDensityWidth n := by
  apply le_antisymm <;> apply le_sInf
  · rintro _ ⟨ι, f, d, K, s, rfl⟩
    refine sInf_le ⟨ι, f, d, K, s.toAmbient A, ?_⟩
    exact s.maxMass_toAmbient A
  · rintro _ ⟨ι, f, d, K, s, rfl⟩
    refine sInf_le ⟨ι, f, d, K, s.toDensity A, ?_⟩
    exact s.maxMass_toDensity A

theorem quotientAmbientWidth_eq_quotientPolygonWidth [Fintype G]
    (hEffective : ∀ g : G, A.linear g = 1 → A.translation g = 0 → g = 1) (n : ℕ) :
    letI := A.frequencyMulAction
    A.quotientAmbientWidth n = quotientPolygonWidth A.frequencyPhase (n + 1) := by
  let _ := A.frequencyMulAction
  rw [A.quotientAmbientWidth_eq_quotientDensityWidth, A.quotientDensityWidth_eq_quotientPolygonWidth hEffective]

end MinMax.FlatTorus.AffineTorusAction

namespace MinMax.FlatTorus

open Set Topology
open scoped ENNReal

theorem range_quotientAmbientBoundary_trivialAction (basis : LatticeBasis) :
    letI := torusAmbientPolyhedralFlatGroup basis
    range ((AffineTorusAction.trivialAction basis).quotientAmbientBoundary) =
      pathComponentIn {x : TorusAmbientFlatChains basis | torusAmbientEndpoint basis x = 0} 0 := by
  let _ := torusAmbientPolyhedralFlatGroup basis
  let A := AffineTorusAction.trivialAction basis
  let _ := A.torusMulAction
  rw [pathComponentIn_torusAmbientCycles_zero]
  ext x
  constructor
  · rintro ⟨q, rfl⟩
    exact ⟨liftTorusOrbitFillingClass q, rfl⟩
  · rintro ⟨q, rfl⟩
    obtain ⟨f, rfl⟩ := Quotient.mk''_surjective q
    obtain ⟨g, rfl⟩ := AffineTorusAction.surjective_liftTorusOrbitFilling_trivialAction basis f
    refine ⟨IndicatorFilling.project _ g, ?_⟩
    change torusIndicatorBoundaryInAmbientCompletion basis (liftTorusOrbitFillingClass (IndicatorFilling.project _ g)) = _
    rw [liftTorusOrbitFillingClass_project]
    rfl

/-- The cubical widths of the ambient polyhedral torus zero component. -/
noncomputable def torusAmbientWidth (basis : LatticeBasis) : ℕ → ℝ≥0∞
  | 0 => 0
  | n + 1 => (AffineTorusAction.trivialAction basis).quotientAmbientWidth n

theorem torusAmbientWidth_eq_polygonWidth (basis : LatticeBasis) (p : ℕ) :
    torusAmbientWidth basis p = polygonWidth basis p := by
  rw [← torusDensityWidth_eq_polygonWidth]
  cases p with
  | zero => rfl
  | succ n => exact (AffineTorusAction.trivialAction basis).quotientAmbientWidth_eq_quotientDensityWidth n

/-- The positive widths of the completed torus zero component occur in consecutive pairs. -/
theorem torusAmbientWidth_pairs (basis : LatticeBasis) (k : ℕ) :
    torusAmbientWidth basis (2 * k + 1) = torusAmbientWidth basis (2 * k + 2) := by
  simpa only [torusAmbientWidth_eq_polygonWidth] using polygonWidth_pairs basis k

theorem torusAmbientWidth_one_eq_two_mul_latticeSystole (basis : LatticeBasis) :
    torusAmbientWidth basis 1 = 2 * latticeSystole basis := by
  rw [torusAmbientWidth_eq_polygonWidth, polygonWidth_one_eq_two_mul_latticeSystole]

theorem torusAmbientWidth_two_eq_two_mul_latticeSystole (basis : LatticeBasis) :
    torusAmbientWidth basis 2 = 2 * latticeSystole basis := by
  rw [torusAmbientWidth_eq_polygonWidth, polygonWidth_two_eq_two_mul_latticeSystole]

/-- The widths of the completed torus zero component determine the torus up to isometry. -/
theorem nonempty_torusIsometry_of_torusAmbientWidth_eq {basis₁ basis₂ : LatticeBasis}
    (he : ∀ p : ℕ, torusAmbientWidth basis₁ p = torusAmbientWidth basis₂ p) :
    Nonempty (Torus basis₁ ≃ᵢ Torus basis₂) :=
  nonempty_torusIsometry_of_polygonWidth_eq fun p => by simpa only [torusAmbientWidth_eq_polygonWidth] using he p

end MinMax.FlatTorus
