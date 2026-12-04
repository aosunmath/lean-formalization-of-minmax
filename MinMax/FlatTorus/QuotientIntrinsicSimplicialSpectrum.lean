import MinMax.FlatTorus.QuotientIntrinsicBoundarySpectrum
import MinMax.FlatTorus.QuotientSimplicialSpectrum

/-! # Relative quotient widths with simplicial parameters and intrinsic slice lengths -/

namespace MinMax.FlatTorus.AffineTorusAction

open CubicalSimplex MeasureTheory Metric ProjectiveSignSimplices Set
open scoped ENNReal

variable {G : Type*} [Group G] [Fintype G] {basis : LatticeBasis} (A : AffineTorusAction G basis)
variable (hEffective : ∀ g : G, A.linear g = 1 → A.translation g = 0 → g = 1)

/-- A sweepout of the relative flat zero component with finite simplicial parameter. -/
structure QuotientSimplicialRelativeSweepout {ι : Type} [Fintype ι] [DecidableEq ι]
    (K : Set (Finset ι)) (n : ℕ) where
  slice : letI := A.torusMulAction
    simplexRealization K → A.FinitePerimeterQuotientRelativeBoundary hEffective
  continuous_slice : letI := A.torusMulAction
    Continuous fun x => (slice x).val
  detects : letI := A.torusMulAction
    DetectsCoverPower (A.isAddQuotientCoveringMap_quotientRelativeFillingProjection hEffective) n
      ⟨fun x => (slice x).val, continuous_slice⟩
  noConcentration : letI := A.torusMulAction
    letI := A.orbitMetric
    ∀ ε : ℝ, 0 < ε → ∃ r > 0, ∀ x q,
      A.quotientRelativeBoundaryMeasure hEffective (slice x) (ball q r) ≤ ENNReal.ofReal ε

variable {ι : Type} [Fintype ι] [DecidableEq ι] {K : Set (Finset ι)} {n : ℕ}

noncomputable def QuotientSimplicialRelativeSweepout.maxMass
    (s : A.QuotientSimplicialRelativeSweepout hEffective K n) : ℝ≥0∞ :=
  letI := A.torusMulAction
  ⨆ x, A.quotientRelativeBoundaryMeasure hEffective (s.slice x) univ

noncomputable def QuotientSimplicialRelativeSweepout.toCubical [Nonempty ι]
    (s : A.QuotientSimplicialRelativeSweepout hEffective K n) (hK : IsDownwardClosed K) :
    A.QuotientRelativeSweepout hEffective (simplexCubicalComplex K hK) n := by
  let _ := A.torusMulAction
  let _ := A.orbitMetric
  let e := cubicalParameterHomeomorph K hK
  exact ⟨fun x => s.slice (e x), s.continuous_slice.comp e.continuous, s.detects.comp_homeomorph e,
    fun ε hε => by
      obtain ⟨r, hr, hNo⟩ := s.noConcentration ε hε
      exact ⟨r, hr, fun x => hNo (e x)⟩⟩

noncomputable def QuotientRelativeSweepout.toSimplicial [Nonempty ι] {hK : IsDownwardClosed K}
    (s : A.QuotientRelativeSweepout hEffective (simplexCubicalComplex K hK) n) :
    A.QuotientSimplicialRelativeSweepout hEffective K n := by
  let _ := A.torusMulAction
  let _ := A.orbitMetric
  let e := (cubicalParameterHomeomorph K hK).symm
  exact ⟨fun x => s.slice (e x), s.continuous_slice.comp e.continuous, s.detects.comp_homeomorph e,
    fun ε hε => by
      obtain ⟨r, hr, hNo⟩ := s.noConcentration ε hε
      exact ⟨r, hr, fun x => hNo (e x)⟩⟩

theorem QuotientSimplicialRelativeSweepout.maxMass_toCubical [Nonempty ι]
    (s : A.QuotientSimplicialRelativeSweepout hEffective K n) (hK : IsDownwardClosed K) :
    (s.toCubical A hEffective hK).maxMass A hEffective = s.maxMass A hEffective := by
  let _ := A.torusMulAction
  exact (cubicalParameterHomeomorph K hK).toEquiv.iSup_comp
    (g := fun x => A.quotientRelativeBoundaryMeasure hEffective (s.slice x) univ)

theorem QuotientRelativeSweepout.maxMass_toSimplicial [Nonempty ι] {hK : IsDownwardClosed K}
    (s : A.QuotientRelativeSweepout hEffective (simplexCubicalComplex K hK) n) :
    (s.toSimplicial A hEffective).maxMass A hEffective = s.maxMass A hEffective := by
  let _ := A.torusMulAction
  exact (cubicalParameterHomeomorph K hK).symm.toEquiv.iSup_comp
    (g := fun x => A.quotientRelativeBoundaryMeasure hEffective (s.slice x) univ)

/-- Every simplicial relative sweepout has intrinsic slice lengths and preserves
the no-concentration condition with the restricted Hausdorff measures. -/
theorem QuotientSimplicialRelativeSweepout.exists_intrinsicCarriers
    (s : A.QuotientSimplicialRelativeSweepout hEffective K n) :
    letI := A.torusMulAction
    letI := A.orbitMetric
    ∃ T : simplexRealization K → Set (TorusOrbit G basis),
      (∀ x, MeasurableSet (T x) ∧ A.HasQuotientRegularCarrierClass (T x) (s.slice x).val.val ∧
        A.quotientRelativeBoundaryMeasure hEffective (s.slice x) =
          (μH[1] : Measure (TorusOrbit G basis)).restrict (T x)) ∧
      (∀ ε : ℝ, 0 < ε → ∃ r > 0, ∀ x q,
        ((μH[1] : Measure (TorusOrbit G basis)).restrict (T x)) (ball q r) ≤ ENNReal.ofReal ε) ∧
      s.maxMass A hEffective = ⨆ x, (μH[1] : Measure (TorusOrbit G basis)) (T x) := by
  let _ := A.torusMulAction
  let _ := A.orbitMetric
  choose T hT hClass hMeasure _ using fun x =>
    A.exists_intrinsic_quotientRelativeBoundaryCarrier hEffective (s.slice x)
  refine ⟨T, fun x => ⟨hT x, hClass x, hMeasure x⟩, ?_, ?_⟩
  · intro ε hε
    obtain ⟨r, hr, hNo⟩ := s.noConcentration ε hε
    exact ⟨r, hr, fun x q => hMeasure x ▸ hNo x q⟩
  · exact iSup_congr fun x => by rw [hMeasure x, Measure.restrict_apply_univ]

/-- The relative flat width with finite simplicial parameters. -/
noncomputable def quotientSimplicialRelativeWidth (n : ℕ) : ℝ≥0∞ :=
  sInf {M | ∃ (ι : Type) (f : Fintype ι) (d : DecidableEq ι) (_ : Nonempty ι)
    (K : Set (Finset ι)) (_ : @IsDownwardClosed ι K),
      ∃ s : @QuotientSimplicialRelativeSweepout _ _ _ _ A hEffective ι f d K n, s.maxMass A hEffective = M}

/-- A finite simplicial projective sweepout attains the relative polygon value. -/
theorem exists_quotientSimplicialRelativeSweepout_eq_quotientRelativeWidth (n : ℕ) :
    ∃ s : A.QuotientSimplicialRelativeSweepout hEffective
        (ProjectiveSignedSimplex.legalComplex (ι := Fin (n + 2))) n,
      s.maxMass A hEffective = A.quotientRelativeWidth hEffective n := by
  obtain ⟨s, hs⟩ := A.exists_quotientDensitySweepout_eq_quotientDensityWidth hEffective n
  let c := s.toRelative A hEffective
  exact ⟨c.toSimplicial A hEffective, (c.maxMass_toSimplicial A hEffective).trans
    ((s.maxMass_toRelative A hEffective).trans (hs.trans (A.quotientRelativeWidth_eq_quotientDensityWidth hEffective n).symm))⟩

/-- The exact affine polygon width holds with intrinsic lengths in the relative
flat zero component and finite simplicial parameter complexes. -/
theorem quotientSimplicialRelativeWidth_eq_quotientPolygonWidth (n : ℕ) :
    letI := A.frequencyMulAction
    A.quotientSimplicialRelativeWidth hEffective n = quotientPolygonWidth A.frequencyPhase (n + 1) := by
  let _ := A.frequencyMulAction
  rw [← A.quotientRelativeWidth_eq_quotientPolygonWidth hEffective]
  apply le_antisymm
  · obtain ⟨s, hs⟩ := A.exists_quotientSimplicialRelativeSweepout_eq_quotientRelativeWidth hEffective n
    exact sInf_le ⟨_, inferInstance, inferInstance, inferInstance, _,
      ProjectiveSignedSimplex.legalComplex_downward, s, hs⟩
  · apply le_sInf
    rintro M ⟨ι, f, d, hN, K, hK, s, rfl⟩
    let t := s.toCubical A hEffective hK
    have hWidth : A.quotientRelativeWidth hEffective n ≤ t.maxMass A hEffective :=
      sInf_le ⟨ι, f, d, _, t, rfl⟩
    exact hWidth.trans_eq (s.maxMass_toCubical A hEffective hK)

end MinMax.FlatTorus.AffineTorusAction
