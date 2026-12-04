import MinMax.FlatTorus.QuotientSimplicialSpectrum
import MinMax.FlatTorus.TorusIntegralFlatSpectrum

/-! # Simplicial sweepouts of the torus integral-flat zero component -/

namespace MinMax.FlatTorus

open AffineTorusAction CubicalSimplex MeasureTheory Metric ProjectiveSignSimplices Set
open scoped ENNReal

attribute [local instance] torusIntegralFlatOneMetric

/-- A sweepout in the integral-flat zero component with finite simplicial parameter. -/
structure TorusIntegralFlatSimplicialSweepout (basis : LatticeBasis) {ι : Type} [Fintype ι] [DecidableEq ι]
    (K : Set (Finset ι)) (n : ℕ) where
  slice : simplexRealization K → TorusIntegralFlatBoundary basis
  continuous_slice : Continuous fun x => (slice x).val
  detects : DetectsCoverPower (isAddQuotientCoveringMap_torusIntegralFlatFillingProjection (basis := basis)) n
    ⟨fun x => (slice x).val, continuous_slice⟩
  noConcentration : ∀ ε : ℝ, 0 < ε → ∃ r > 0, ∀ x p,
    torusIntegralFlatBoundaryMeasure (slice x) (ball p r) ≤ ENNReal.ofReal ε

variable {basis : LatticeBasis} {ι : Type} [Fintype ι] [DecidableEq ι] {K : Set (Finset ι)} {n : ℕ}

noncomputable def TorusIntegralFlatSimplicialSweepout.maxMass
    (s : TorusIntegralFlatSimplicialSweepout basis K n) : ℝ≥0∞ :=
  ⨆ x, torusIntegralFlatBoundaryMeasure (s.slice x) univ

noncomputable def TorusIntegralFlatSimplicialSweepout.toCubical [Nonempty ι]
    (s : TorusIntegralFlatSimplicialSweepout basis K n) (hK : IsDownwardClosed K) :
    TorusIntegralFlatSweepout basis (simplexCubicalComplex K hK) n := by
  let e := cubicalParameterHomeomorph K hK
  exact ⟨fun x => s.slice (e x), s.continuous_slice.comp e.continuous, s.detects.comp_homeomorph e,
    fun ε hε => by
      obtain ⟨r, hr, hNo⟩ := s.noConcentration ε hε
      exact ⟨r, hr, fun x => hNo (e x)⟩⟩

noncomputable def TorusIntegralFlatSweepout.toSimplicial [Nonempty ι] {hK : IsDownwardClosed K}
    (s : TorusIntegralFlatSweepout basis (simplexCubicalComplex K hK) n) :
    TorusIntegralFlatSimplicialSweepout basis K n := by
  let e := (cubicalParameterHomeomorph K hK).symm
  exact ⟨fun x => s.slice (e x), s.continuous_slice.comp e.continuous, s.detects.comp_homeomorph e,
    fun ε hε => by
      obtain ⟨r, hr, hNo⟩ := s.noConcentration ε hε
      exact ⟨r, hr, fun x => hNo (e x)⟩⟩

theorem TorusIntegralFlatSimplicialSweepout.maxMass_toCubical [Nonempty ι]
    (s : TorusIntegralFlatSimplicialSweepout basis K n) (hK : IsDownwardClosed K) :
    (s.toCubical hK).maxMass = s.maxMass :=
  (cubicalParameterHomeomorph K hK).toEquiv.iSup_comp
    (g := fun x => torusIntegralFlatBoundaryMeasure (s.slice x) univ)

theorem TorusIntegralFlatSweepout.maxMass_toSimplicial [Nonempty ι] {hK : IsDownwardClosed K}
    (s : TorusIntegralFlatSweepout basis (simplexCubicalComplex K hK) n) :
    s.toSimplicial.maxMass = s.maxMass :=
  (cubicalParameterHomeomorph K hK).symm.toEquiv.iSup_comp
    (g := fun x => torusIntegralFlatBoundaryMeasure (s.slice x) univ)

/-- The widths of the torus integral-flat zero component with simplicial parameters. -/
noncomputable def torusIntegralFlatSimplicialWidth (basis : LatticeBasis) : ℕ → ℝ≥0∞
  | 0 => 0
  | n + 1 => sInf {M | ∃ (ι : Type) (f : Fintype ι) (d : DecidableEq ι) (_ : Nonempty ι)
      (K : Set (Finset ι)) (_ : @IsDownwardClosed ι K),
        ∃ s : @TorusIntegralFlatSimplicialSweepout basis ι f d K n, s.maxMass = M}

/-- The exact polygon width holds for finite simplicial sweepouts in the
integral-flat torus model. -/
theorem torusIntegralFlatSimplicialWidth_eq_polygonWidth (basis : LatticeBasis) (p : ℕ) :
    torusIntegralFlatSimplicialWidth basis p = polygonWidth basis p := by
  rw [← torusSimplicialDensityWidth_eq_polygonWidth]
  cases p with
  | zero => rfl
  | succ n =>
    let A := trivialAction basis
    let _ := A.torusMulAction
    let _ := A.orbitMetric
    change sInf _ = A.quotientSimplicialDensityWidth n
    apply congrArg sInf
    ext M
    constructor
    · rintro ⟨ι, f, d, hN, K, hK, s, hs⟩
      let c := @TorusIntegralFlatSimplicialSweepout.toCubical basis ι f d K n hN s hK
      let t := @TorusIntegralFlatSweepout.toQuotientDensity basis ι f d (simplexCubicalComplex K hK) n c
      let u := @QuotientDensitySweepout.toSimplicial TrivialGroup _ _ basis A ι f d hN K n hK t
      refine ⟨ι, f, d, hN, K, hK, u, ?_⟩
      calc
        u.maxMass A = t.maxMass A := QuotientDensitySweepout.maxMass_toSimplicial _ _
        _ = c.maxMass := c.maxMass_toQuotientDensity
        _ = s.maxMass := s.maxMass_toCubical hK
        _ = M := hs
    · rintro ⟨ι, f, d, hN, K, hK, s, hs⟩
      let c := @QuotientSimplicialDensitySweepout.toCubical TrivialGroup _ _ basis A ι f d hN K n s hK
      let t := QuotientDensitySweepout.toTorusIntegralFlat c
      let u := @TorusIntegralFlatSweepout.toSimplicial basis ι f d K n hN hK t
      refine ⟨ι, f, d, hN, K, hK, u, ?_⟩
      calc
        u.maxMass = t.maxMass := t.maxMass_toSimplicial
        _ = c.maxMass A := QuotientDensitySweepout.maxMass_toTorusIntegralFlat c
        _ = s.maxMass A := s.maxMass_toCubical A hK
        _ = M := hs

end MinMax.FlatTorus
