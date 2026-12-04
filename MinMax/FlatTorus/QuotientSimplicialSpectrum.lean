import MinMax.FlatTorus.DensitySpectrumFormula

/-! # Exact simplicial widths and attainment in the quotient density model -/

namespace MinMax.FlatTorus.AffineTorusAction

open MeasureTheory Metric ProjectiveSignSimplices Set CubicalSimplex
open scoped ENNReal

variable {G : Type*} [Group G] [Fintype G] {basis : LatticeBasis} (A : AffineTorusAction G basis)

/-- A detecting sweepout with finite simplicial parameter, flat continuity
and no mass concentration. -/
structure QuotientSimplicialDensitySweepout {ι : Type} [Fintype ι] [DecidableEq ι]
    (K : Set (Finset ι)) (n : ℕ) where
  slice : letI := A.torusMulAction
    simplexRealization K → FinitePerimeterQuotientIndicatorClass G basis
  continuous_slice : letI := A.torusMulAction
    Continuous fun x => (slice x).val
  detects : letI := A.torusMulAction
    DetectsCoverPower
      (IndicatorFilling.isAddQuotientCoveringMap_project (torusOrbitArea G basis) A.torusOrbitArea_ne_zero) n
      ⟨fun x => (slice x).val, continuous_slice⟩
  noConcentration : letI := A.torusMulAction
    letI := A.orbitMetric
    ∀ ε : ℝ, 0 < ε → ∃ r > 0, ∀ x q, A.quotientClassBoundaryMeasure (slice x) (ball q r) ≤ ENNReal.ofReal ε

noncomputable def QuotientSimplicialDensitySweepout.maxMass
    {ι : Type} [Fintype ι] [DecidableEq ι] {K : Set (Finset ι)} {n : ℕ}
    (s : A.QuotientSimplicialDensitySweepout K n) : ℝ≥0∞ :=
  letI := A.torusMulAction
  ⨆ x, A.quotientClassBoundaryMeasure (s.slice x) univ

/-- The width with finite simplicial parameter complexes. -/
noncomputable def quotientSimplicialDensityWidth (n : ℕ) : ℝ≥0∞ :=
  sInf {M | ∃ (ι : Type) (f : Fintype ι) (d : DecidableEq ι) (_ : Nonempty ι)
    (K : Set (Finset ι)) (_ : @IsDownwardClosed ι K),
      ∃ s : @QuotientSimplicialDensitySweepout _ _ _ _ A ι f d K n, s.maxMass A = M}

/-- The cubical realization of a finite simplicial complex is homeomorphic
to its simplex realization. -/
noncomputable def cubicalParameterHomeomorph
    {ι : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι] (K : Set (Finset ι)) (hK : IsDownwardClosed K) :
    (simplexCubicalComplex K hK).skeleton (Fintype.card ι) ≃ₜ simplexRealization K :=
  (Homeomorph.setCongr (ProjectiveSignedSimplex.skeleton_card_eq_geometricCarrier _)).trans
    (cubicalSimplexHomeomorph K hK)

noncomputable def QuotientSimplicialDensitySweepout.toCubical
    {ι : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι] {K : Set (Finset ι)} {n : ℕ}
    (s : A.QuotientSimplicialDensitySweepout K n) (hK : IsDownwardClosed K) :
    A.QuotientDensitySweepout (simplexCubicalComplex K hK) n := by
  let _ := A.torusMulAction
  let _ := A.orbitMetric
  let e := cubicalParameterHomeomorph K hK
  exact {
    slice := fun x => s.slice (e x)
    continuous_slice := s.continuous_slice.comp e.continuous
    detects := s.detects.comp_homeomorph e
    noConcentration := fun ε hε => by
      obtain ⟨r, hr, h⟩ := s.noConcentration ε hε
      exact ⟨r, hr, fun x => h (e x)⟩ }

theorem QuotientSimplicialDensitySweepout.maxMass_toCubical
    {ι : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι] {K : Set (Finset ι)} {n : ℕ}
    (s : A.QuotientSimplicialDensitySweepout K n) (hK : IsDownwardClosed K) :
    (s.toCubical A hK).maxMass A = s.maxMass A := by
  let _ := A.torusMulAction
  exact (cubicalParameterHomeomorph K hK).toEquiv.iSup_comp
    (g := fun x => A.quotientClassBoundaryMeasure (s.slice x) univ)

noncomputable def QuotientDensitySweepout.toSimplicial
    {ι : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι] {K : Set (Finset ι)} {n : ℕ}
    {hK : IsDownwardClosed K} (s : A.QuotientDensitySweepout (simplexCubicalComplex K hK) n) :
    A.QuotientSimplicialDensitySweepout K n := by
  let _ := A.torusMulAction
  let _ := A.orbitMetric
  let e := (cubicalParameterHomeomorph K hK).symm
  exact {
    slice := fun x => s.slice (e x)
    continuous_slice := s.continuous_slice.comp e.continuous
    detects := s.detects.comp_homeomorph e
    noConcentration := fun ε hε => by
      obtain ⟨r, hr, h⟩ := s.noConcentration ε hε
      exact ⟨r, hr, fun x => h (e x)⟩ }

theorem QuotientDensitySweepout.maxMass_toSimplicial
    {ι : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι] {K : Set (Finset ι)} {n : ℕ}
    {hK : IsDownwardClosed K} (s : A.QuotientDensitySweepout (simplexCubicalComplex K hK) n) :
    (s.toSimplicial A).maxMass A = s.maxMass A := by
  let _ := A.torusMulAction
  exact (cubicalParameterHomeomorph K hK).symm.toEquiv.iSup_comp
    (g := fun x => A.quotientClassBoundaryMeasure (s.slice x) univ)

/-- A detecting simplicial Fourier sweepout attains the cubical density width. -/
theorem exists_quotientSimplicialDensitySweepout_eq_quotientDensityWidth
    (hEffective : ∀ g : G, A.linear g = 1 → A.translation g = 0 → g = 1) (n : ℕ) :
    ∃ s : A.QuotientSimplicialDensitySweepout (ProjectiveSignedSimplex.legalComplex (ι := Fin (n + 2))) n,
      s.maxMass A = A.quotientDensityWidth n := by
  obtain ⟨s, hs⟩ := A.exists_quotientDensitySweepout_eq_quotientDensityWidth hEffective n
  exact ⟨s.toSimplicial A, (s.maxMass_toSimplicial A).trans hs⟩

theorem quotientSimplicialDensityWidth_eq_quotientDensityWidth
    (hEffective : ∀ g : G, A.linear g = 1 → A.translation g = 0 → g = 1) (n : ℕ) :
    A.quotientSimplicialDensityWidth n = A.quotientDensityWidth n := by
  apply le_antisymm
  · obtain ⟨s, hs⟩ := A.exists_quotientSimplicialDensitySweepout_eq_quotientDensityWidth hEffective n
    exact sInf_le ⟨_, inferInstance, inferInstance, inferInstance, _,
      ProjectiveSignedSimplex.legalComplex_downward, s, hs⟩
  · apply le_sInf
    rintro M ⟨ι, F, d, hN, K, hK, s, rfl⟩
    exact (A.quotientDensityWidth_le (s.toCubical A hK)).trans_eq (s.maxMass_toCubical A hK)

/-- The simplicial width has the same exact polygon formula at every positive index. -/
theorem quotientSimplicialDensityWidth_eq_quotientPolygonWidth
    (hEffective : ∀ g : G, A.linear g = 1 → A.translation g = 0 → g = 1) (n : ℕ) :
    letI := A.frequencyMulAction
    A.quotientSimplicialDensityWidth n = quotientPolygonWidth A.frequencyPhase (n + 1) :=
  (A.quotientSimplicialDensityWidth_eq_quotientDensityWidth hEffective n).trans
    (A.quotientDensityWidth_eq_quotientPolygonWidth hEffective n)

end MinMax.FlatTorus.AffineTorusAction

namespace MinMax.FlatTorus

open scoped ENNReal

/-- Simplicial density widths of the flat torus, including degree zero. -/
noncomputable def torusSimplicialDensityWidth (basis : LatticeBasis) : ℕ → ℝ≥0∞
  | 0 => 0
  | n + 1 => (AffineTorusAction.trivialAction basis).quotientSimplicialDensityWidth n

theorem torusSimplicialDensityWidth_eq_polygonWidth (basis : LatticeBasis) (p : ℕ) :
    torusSimplicialDensityWidth basis p = polygonWidth basis p := by
  rw [← torusDensityWidth_eq_polygonWidth]
  cases p with
  | zero => rfl
  | succ n =>
    exact (AffineTorusAction.trivialAction basis).quotientSimplicialDensityWidth_eq_quotientDensityWidth
      (AffineTorusAction.trivialAction_effective basis) n

end MinMax.FlatTorus
