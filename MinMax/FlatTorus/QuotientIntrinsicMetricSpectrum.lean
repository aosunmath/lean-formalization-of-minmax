import MinMax.FlatTorus.QuotientIntrinsicMetricZeroComponent
import MinMax.FlatTorus.QuotientIntrinsicSimplicialSpectrum
import MinMax.VolumeSpectrum.CoverPowerPullbackComposition

/-! # Sweepouts in the intrinsic finite-mass relative cycle space -/

namespace MinMax.FlatTorus.AffineTorusAction

open CubicalSimplex MeasureTheory Metric ProjectiveSignSimplices Set UnitGridFace
open MinMax.MetricCurrent
open scoped ENNReal

variable {G : Type*} [Group G] [Fintype G] {basis : LatticeBasis} (A : AffineTorusAction G basis)
variable (hEffective : ∀ g : G, A.linear g = 1 → A.translation g = 0 → g = 1)

private noncomputable def intrinsicRelativeBoundaryMap :
    letI := A.torusMulAction
    letI := A.intrinsicRelativeCyclePseudoMetric hEffective
    C(A.IntrinsicRelativeZeroComponent hEffective, A.completedRelativePolyhedralBoundaries) := by
  let _ := A.torusMulAction
  let _ := A.intrinsicRelativeCyclePseudoMetric hEffective
  let e := A.quotientIntrinsicRelativeZeroComponentIsometry hEffective
  exact ⟨fun T => (e.symm T).val, continuous_subtype_val.comp e.symm.continuous⟩

/-- The complementary filling cover pulled back to the intrinsic zero component. -/
theorem intrinsicRelativeFillingCover :
    letI := A.torusMulAction
    letI := A.intrinsicRelativeCyclePseudoMetric hEffective
    IsAddQuotientCoveringMap
      (CoverPullback.project (A.intrinsicRelativeBoundaryMap hEffective)
        (A.isAddQuotientCoveringMap_quotientRelativeFillingProjection hEffective)) (ZMod 2) :=
  CoverPullback.isAddQuotientCoveringMap_project (A.intrinsicRelativeBoundaryMap hEffective)
    (A.isAddQuotientCoveringMap_quotientRelativeFillingProjection hEffective)

/-- The canonical mass measure of an intrinsic relative zero-component cycle. -/
noncomputable def intrinsicRelativeCycleMassMeasure :
    letI := A.torusMulAction
    A.IntrinsicRelativeZeroComponent hEffective → Measure (TorusOrbit G basis) := by
  let _ := A.torusMulAction
  let _ := A.intrinsicRelativeCyclePseudoMetric hEffective
  exact fun T => A.quotientRelativeBoundaryMeasure hEffective
    ((A.quotientIntrinsicRelativeZeroComponentIsometry hEffective).symm T)

/-- The canonical cycle mass measure is the entire control of an intrinsic
one-current in the given class. Its regular carrier computes that measure on
all Borel sets. -/
theorem exists_intrinsic_current_with_relative_cycle_mass_measure :
    letI := A.torusMulAction
    letI := A.orbitMetric
    letI := A.intrinsicRelativeCyclePseudoMetric hEffective
    ∀ T : A.IntrinsicRelativeZeroComponent hEffective,
      ∃ (U : A.IntrinsicRectifiableOne) (S : Set (TorusOrbit G basis)),
        A.intrinsicRectifiableRelativeClass hEffective U =
          (A.intrinsicRelativeMetricCycleEquiv hEffective T.val).val ∧
        (U.val.control : Measure (TorusOrbit G basis)) = A.intrinsicRelativeCycleMassMeasure hEffective T ∧
        (U.val.control : Measure (TorusOrbit G basis)) = (μH[1] : Measure (TorusOrbit G basis)).restrict S ∧
        MeasurableSet S := by
  let _ := A.torusMulAction
  let _ := A.orbitMetric
  let _ := A.intrinsicRelativeCyclePseudoMetric hEffective
  intro T
  let e := A.quotientIntrinsicRelativeZeroComponentIsometry hEffective
  let y := e.symm T
  obtain ⟨S, hS, hClass, hMeasure, _⟩ := A.exists_intrinsic_quotientRelativeBoundaryCarrier hEffective y
  obtain ⟨R, hR, hRep, hControl⟩ := hClass.exists_intrinsic_rectifiable_representative A hS
  have hT : (A.intrinsicRelativeMetricCycleEquiv hEffective T.val).val = y.val.val := by
    have h := A.quotientIntrinsicRelativeZeroComponentIsometry_apply_class hEffective y
    change (A.intrinsicRelativeMetricCycleEquiv hEffective (e (e.symm T)).val).val = _ at h
    simpa only [e.apply_symm_apply] using h
  refine ⟨⟨A.quotientRectifiableMetricOneCurrent R, hR⟩, S, ?_, hControl.trans hMeasure.symm, hControl, hS⟩
  exact (A.intrinsicRectifiableRelativeClass_eq_of_lift hEffective _ R (fun _ _ _ => rfl)).trans
    (hRep.trans hT.symm)

/-- A relative intrinsic zero-component sweepout detects the complementary
filling cover and has no concentration of intrinsic mass. -/
structure IntrinsicRelativeMetricSweepout (X : Type) [TopologicalSpace X] (n : ℕ) where
  slice : letI := A.intrinsicRelativeCyclePseudoMetric hEffective
    C(X, A.IntrinsicRelativeZeroComponent hEffective)
  detects : letI := A.torusMulAction
    letI := A.intrinsicRelativeCyclePseudoMetric hEffective
    DetectsCoverPower (A.intrinsicRelativeFillingCover hEffective) n slice
  noConcentration : letI := A.torusMulAction
    letI := A.orbitMetric
    ∀ ε : ℝ, 0 < ε → ∃ r > 0, ∀ x q,
      A.intrinsicRelativeCycleMassMeasure hEffective (slice x) (ball q r) ≤ ENNReal.ofReal ε

variable {X : Type} [TopologicalSpace X] {n : ℕ}

noncomputable def IntrinsicRelativeMetricSweepout.maxMass
    (s : A.IntrinsicRelativeMetricSweepout hEffective X n) : ℝ≥0∞ :=
  let _ := A.torusMulAction
  ⨆ x, A.intrinsicRelativeCycleMassMeasure hEffective (s.slice x) univ

private theorem exists_intrinsicRelativeMetricSweepout_of_boundary_family
    (f : letI := A.torusMulAction; C(X, A.FinitePerimeterQuotientRelativeBoundary hEffective))
    (hDetect : letI := A.torusMulAction
      DetectsCoverPower (A.isAddQuotientCoveringMap_quotientRelativeFillingProjection hEffective) n
        ⟨fun x => (f x).val, continuous_subtype_val.comp f.continuous⟩)
    (hNo : letI := A.torusMulAction
      letI := A.orbitMetric
      ∀ ε : ℝ, 0 < ε → ∃ r > 0, ∀ x q,
        A.quotientRelativeBoundaryMeasure hEffective (f x) (ball q r) ≤ ENNReal.ofReal ε) :
    letI := A.torusMulAction
    ∃ s : A.IntrinsicRelativeMetricSweepout hEffective X n,
      s.maxMass A hEffective = ⨆ x, A.quotientRelativeBoundaryMeasure hEffective (f x) univ := by
  let _ := A.torusMulAction
  let _ := A.orbitMetric
  let _ := A.intrinsicRelativeCyclePseudoMetric hEffective
  let e := A.quotientIntrinsicRelativeZeroComponentIsometry hEffective
  let F : C(X, A.IntrinsicRelativeZeroComponent hEffective) := ⟨e ∘ f, e.continuous.comp f.continuous⟩
  have hBase : (A.intrinsicRelativeBoundaryMap hEffective).comp F =
      ⟨fun x => (f x).val, continuous_subtype_val.comp f.continuous⟩ := by
    apply ContinuousMap.ext
    intro x
    change (e.symm (e (f x))).val = (f x).val
    rw [e.symm_apply_apply]
  have hM (x : X) : A.intrinsicRelativeCycleMassMeasure hEffective (F x) =
      A.quotientRelativeBoundaryMeasure hEffective (f x) := by
    change A.quotientRelativeBoundaryMeasure hEffective (e.symm (e (f x))) = _
    rw [e.symm_apply_apply]
  refine ⟨⟨F, ?_, ?_⟩, iSup_congr fun x => congrArg (fun μ : Measure (TorusOrbit G basis) => μ univ) (hM x)⟩
  · exact (CoverPullback.detectsCoverPower_iff_comp (A.intrinsicRelativeBoundaryMap hEffective)
      (A.isAddQuotientCoveringMap_quotientRelativeFillingProjection hEffective) F n).mpr (hBase.symm ▸ hDetect)
  · intro ε hε
    obtain ⟨r, hr, h⟩ := hNo ε hε
    exact ⟨r, hr, fun x q => (hM x).symm ▸ h x q⟩

private noncomputable def IntrinsicRelativeMetricSweepout.boundaryFamily
    (s : A.IntrinsicRelativeMetricSweepout hEffective X n) :
    letI := A.torusMulAction
    C(X, A.FinitePerimeterQuotientRelativeBoundary hEffective) := by
  let _ := A.torusMulAction
  let _ := A.intrinsicRelativeCyclePseudoMetric hEffective
  let e := A.quotientIntrinsicRelativeZeroComponentIsometry hEffective
  exact ⟨e.symm ∘ s.slice, e.symm.continuous.comp s.slice.continuous⟩

private theorem IntrinsicRelativeMetricSweepout.detects_boundaryFamily
    (s : A.IntrinsicRelativeMetricSweepout hEffective X n) :
    letI := A.torusMulAction
    DetectsCoverPower (A.isAddQuotientCoveringMap_quotientRelativeFillingProjection hEffective) n
      ⟨fun x => (s.boundaryFamily A hEffective x).val,
        continuous_subtype_val.comp (s.boundaryFamily A hEffective).continuous⟩ := by
  let _ := A.torusMulAction
  let _ := A.intrinsicRelativeCyclePseudoMetric hEffective
  exact (CoverPullback.detectsCoverPower_iff_comp (A.intrinsicRelativeBoundaryMap hEffective)
    (A.isAddQuotientCoveringMap_quotientRelativeFillingProjection hEffective) s.slice n).mp s.detects

/-- The intrinsic relative widths for finite cubical parameters. -/
noncomputable def intrinsicMetricRelativeWidth (n : ℕ) : ℝ≥0∞ :=
  sInf {M | ∃ (ι : Type) (f : Fintype ι) (d : DecidableEq ι) (K : @UnitGridComplex ι d)
    (s : A.IntrinsicRelativeMetricSweepout hEffective (@UnitGridComplex.skeleton ι d K (@Fintype.card ι f)) n),
    s.maxMass A hEffective = M}

/-- The intrinsic relative widths for finite simplicial parameters. -/
noncomputable def intrinsicMetricSimplicialRelativeWidth (n : ℕ) : ℝ≥0∞ :=
  sInf {M | ∃ (ι : Type) (f : Fintype ι) (_d : DecidableEq ι) (_ : Nonempty ι)
    (K : Set (Finset ι)) (_ : @IsDownwardClosed ι K)
    (s : A.IntrinsicRelativeMetricSweepout hEffective (@simplexRealization ι f K) n), s.maxMass A hEffective = M}

theorem intrinsicMetricRelativeWidth_eq_quotientRelativeWidth (n : ℕ) :
    A.intrinsicMetricRelativeWidth hEffective n = A.quotientRelativeWidth hEffective n := by
  let _ := A.torusMulAction
  apply congrArg sInf
  ext M
  constructor
  · rintro ⟨ι, f, d, K, s, hMass⟩
    let s' : @QuotientRelativeSweepout _ _ _ _ A hEffective ι f d K n :=
      ⟨s.boundaryFamily A hEffective, continuous_subtype_val.comp (s.boundaryFamily A hEffective).continuous,
        s.detects_boundaryFamily A hEffective, s.noConcentration⟩
    exact ⟨ι, f, d, K, s', hMass⟩
  · rintro ⟨ι, f, d, K, s, hMass⟩
    obtain ⟨s', hs'⟩ := A.exists_intrinsicRelativeMetricSweepout_of_boundary_family hEffective
      ⟨s.slice, s.continuous_slice.subtype_mk _⟩ s.detects s.noConcentration
    exact ⟨ι, f, d, K, s', hs'.trans hMass⟩

theorem intrinsicMetricSimplicialRelativeWidth_eq_quotientSimplicialRelativeWidth (n : ℕ) :
    A.intrinsicMetricSimplicialRelativeWidth hEffective n = A.quotientSimplicialRelativeWidth hEffective n := by
  let _ := A.torusMulAction
  apply congrArg sInf
  ext M
  constructor
  · rintro ⟨ι, f, d, hι, K, hK, s, hMass⟩
    let s' : @QuotientSimplicialRelativeSweepout _ _ _ _ A hEffective ι f d K n :=
      ⟨s.boundaryFamily A hEffective, continuous_subtype_val.comp (s.boundaryFamily A hEffective).continuous,
        s.detects_boundaryFamily A hEffective, s.noConcentration⟩
    exact ⟨ι, f, d, hι, K, hK, s', hMass⟩
  · rintro ⟨ι, f, d, hι, K, hK, s, hMass⟩
    obtain ⟨s', hs'⟩ := A.exists_intrinsicRelativeMetricSweepout_of_boundary_family hEffective
      ⟨s.slice, s.continuous_slice.subtype_mk _⟩ s.detects s.noConcentration
    exact ⟨ι, f, d, hι, K, hK, s', hs'.trans hMass⟩

theorem intrinsicMetricRelativeWidth_eq_quotientPolygonWidth (n : ℕ) :
    letI := A.frequencyMulAction
    A.intrinsicMetricRelativeWidth hEffective n = quotientPolygonWidth A.frequencyPhase (n + 1) := by
  let _ := A.frequencyMulAction
  rw [A.intrinsicMetricRelativeWidth_eq_quotientRelativeWidth hEffective,
    A.quotientRelativeWidth_eq_quotientPolygonWidth hEffective]

theorem intrinsicMetricSimplicialRelativeWidth_eq_quotientPolygonWidth (n : ℕ) :
    letI := A.frequencyMulAction
    A.intrinsicMetricSimplicialRelativeWidth hEffective n = quotientPolygonWidth A.frequencyPhase (n + 1) := by
  let _ := A.frequencyMulAction
  rw [A.intrinsicMetricSimplicialRelativeWidth_eq_quotientSimplicialRelativeWidth hEffective,
    A.quotientSimplicialRelativeWidth_eq_quotientPolygonWidth hEffective]

end MinMax.FlatTorus.AffineTorusAction
