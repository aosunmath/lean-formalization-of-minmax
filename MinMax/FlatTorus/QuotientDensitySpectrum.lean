import MinMax.FlatTorus.QuotientClassBoundaryMeasure
import MinMax.FlatTorus.QuotientCubicalSweepouts
import MinMax.FlatTorus.QuotientFourierDensitySweepout
import MinMax.VolumeSpectrum.CoverPowerParameterHomeomorph

/-! # The cubical width of the quotient finite-perimeter model -/

namespace MinMax.FlatTorus.AffineTorusAction

open MeasureTheory Metric ProjectiveSignSimplices Set UnitGridFace
open scoped ENNReal

variable {G : Type*} [Group G] [Finite G] {basis : LatticeBasis} (A : AffineTorusAction G basis)

theorem torusOrbitArea_ne_zero :
    letI := A.torusMulAction
    torusOrbitArea G basis univ ≠ 0 := by
  let _ := A.torusMulAction
  rw [torusOrbitArea_univ, ENNReal.ofReal_ne_zero_iff]
  exact div_pos (abs_pos.mpr (signedLatticeArea_ne_zero basis))
    (Nat.cast_pos.mpr Nat.card_pos)

/-- A flat-continuous cubical sweepout in the quotient finite-perimeter
model, with detection in degree `n + 1` and no concentration of mass. -/
structure QuotientDensitySweepout {ι : Type} [Fintype ι] [DecidableEq ι]
    (K : UnitGridComplex ι) (n : ℕ) : Type where
  slice : letI := A.torusMulAction
    K.skeleton (Fintype.card ι) → FinitePerimeterQuotientIndicatorClass G basis
  continuous_slice : letI := A.torusMulAction
    Continuous fun x => (slice x).val
  detects : letI := A.torusMulAction
    DetectsCoverPower
      (IndicatorFilling.isAddQuotientCoveringMap_project (torusOrbitArea G basis) A.torusOrbitArea_ne_zero) n
      ⟨fun x => (slice x).val, continuous_slice⟩
  noConcentration : letI := A.torusMulAction
    letI := A.orbitMetric
    ∀ ε : ℝ, 0 < ε → ∃ r > 0, ∀ x q, A.quotientClassBoundaryMeasure (slice x) (ball q r) ≤ ENNReal.ofReal ε

/-- The supremum of normalized perimeters of the slices. -/
noncomputable def QuotientDensitySweepout.maxMass {ι : Type} [Fintype ι] [DecidableEq ι]
    {K : UnitGridComplex ι} {n : ℕ} (s : A.QuotientDensitySweepout K n) : ℝ≥0∞ :=
  letI := A.torusMulAction
  ⨆ x, A.quotientClassBoundaryMeasure (s.slice x) univ

/-- The infimum of maximal masses over all detecting finite cubical
parameter complexes in the quotient finite-perimeter model. -/
noncomputable def quotientDensityWidth (n : ℕ) : ℝ≥0∞ :=
  sInf {M | ∃ (ι : Type) (f : Fintype ι) (d : DecidableEq ι) (K : @UnitGridComplex ι d),
    ∃ s : @QuotientDensitySweepout _ _ _ _ A ι f d K n, s.maxMass A = M}

theorem quotientDensityWidth_le {ι : Type} [Fintype ι] [DecidableEq ι]
    {K : UnitGridComplex ι} {n : ℕ} (s : A.QuotientDensitySweepout K n) :
    A.quotientDensityWidth n ≤ s.maxMass A :=
  sInf_le ⟨ι, ‹Fintype ι›, ‹DecidableEq ι›, K, s, rfl⟩

set_option maxHeartbeats 1600000 in
/-- The polygon lower bound applies to the cubical density width. -/
theorem quotientPolygonWidth_le_quotientDensityWidth
    (hEffective : ∀ g : G, A.linear g = 1 → A.translation g = 0 → g = 1) (n : ℕ) :
    letI := A.frequencyMulAction
    quotientPolygonWidth A.frequencyPhase (n + 1) ≤ A.quotientDensityWidth n := by
  classical
  let _ := A.frequencyMulAction
  let _ := A.torusMulAction
  let _ := A.orbitMetric
  apply le_sInf
  rintro M ⟨ι, fι, dι, K, s, rfl⟩
  let X := K.skeleton (Fintype.card ι)
  by_cases hM : s.maxMass A = ∞
  · exact hM ▸ le_top
  have hLift (x : X) : ∃ f : A.QuotientFinitePerimeterFilling, A.quotientMassClass f = s.slice x :=
    A.quotientMassClass_surjective (s.slice x)
  choose f hf using hLift
  have hRepresent (x : X) :=
    (torusAreaDensityPerimeter_ne_top_iff (liftTorusOrbitFilling (f x).val).val).mp (f x).property
  choose U hFinite hU using hRepresent
  let _ : ∀ x, IsFiniteMeasure (U x).variation := hFinite
  have hb (x : X) : A.quotientClassBoundaryMeasure (s.slice x) = A.quotientBoundaryMeasure (U x) := by
    rw [← hf x, A.quotientClassBoundaryMeasure_quotientMassClass _ _ (hU x)]
  have hCont : Continuous fun x => (A.quotientMassClass (f x)).val := by
    simpa only [hf] using s.continuous_slice
  have hConc (ε : ℝ) (hε : 0 < ε) :
      ∃ r > 0, ∀ x q, A.quotientBoundaryMeasure (U x) (ball q r) ≤ ENNReal.ofReal ε := by
    obtain ⟨r, hr, h⟩ := s.noConcentration ε hε
    exact ⟨r, hr, fun x q => hb x ▸ h x q⟩
  have hMass (x : X) : (U x).variation.real univ / (Nat.card G : ℝ) ≤ (s.maxMass A).toReal := by
    have h : A.quotientClassBoundaryMeasure (s.slice x) univ ≤ s.maxMass A :=
      le_iSup (fun y => A.quotientClassBoundaryMeasure (s.slice y) univ) x
    rw [hb x, A.quotientBoundaryMeasure_apply _ _ MeasurableSet.univ, preimage_univ] at h
    have h' := ENNReal.toReal_mono hM h
    simpa only [ENNReal.toReal_div, ENNReal.toReal_natCast, measureReal_def] using h'
  have hDetect : DetectsCoverPower
      (IndicatorFilling.isAddQuotientCoveringMap_project _ A.torusOrbitArea_ne_zero) n
        ⟨fun x => (A.quotientMassClass (f x)).val, hCont⟩ := by
    convert s.detects using 2
    ext x
    exact congrArg FinitePerimeterQuotientIndicatorClass.val (hf x)
  have h := A.quotientPolygonWidth_le_of_flatContinuous_cubical_detection K hEffective f hCont U hU hConc
      (s.maxMass A).toReal hMass A.torusOrbitArea_ne_zero n hDetect
  rwa [ENNReal.ofReal_toReal hM] at h

section Fourier

variable [Fintype G]

set_option maxHeartbeats 1500000 in
/-- On a finite cubical realization of projective space, invariant Fourier
functions give a detecting sweepout with the normalized polygon cost. -/
theorem exists_quotientDensitySweepout_fourier
    {ι : Type} [Fintype ι] [DecidableEq ι] (K : UnitGridComplex ι) (n : ℕ)
    (e : K.skeleton (Fintype.card ι) ≃ₜ EquivariantSphere.AntipodalQuotient (ParameterSpace (n + 1)))
    (P : @InvariantPolygon G basis _ A.frequencyMulAction)
    (hP : letI := A.frequencyMulAction; n + 2 ≤ P.orbitCount A.frequencyPhase) :
    letI := A.frequencyMulAction
    ∃ s : A.QuotientDensitySweepout K n, s.maxMass A ≤ P.quotientCost := by
  classical
  let _ := A.torusMulAction
  let _ := A.orbitMetric
  let _ := A.frequencyMulAction
  obtain ⟨hμ, b, F, U, hDetect, hProj, hFinite, hU, hMass, hConc⟩ :=
    A.exists_affineQuotientFourierDensitySweepout P hP
  let X := K.skeleton (Fintype.card ι)
  have hLift (x : X) : ∃ v, EquivariantSphere.projectivize v = e x :=
    Quotient.mk''_surjective (e x)
  choose v hv using hLift
  let _ : ∀ x, IsFiniteMeasure (U x).variation := hFinite
  let F' (x : X) := A.quotientMassClass (F (v x))
  have hEq (x : X) : (F' x).val = b (e x) := by
    rw [← hv x, hProj]
  have hCont : Continuous fun x => (F' x).val := by
    have hc : Continuous fun x : X => b (e x) := b.continuous.comp e.continuous
    convert hc using 1
    exact funext hEq
  have hb (x : X) : A.quotientClassBoundaryMeasure (F' x) = A.quotientBoundaryMeasure (U (v x)) :=
    A.quotientClassBoundaryMeasure_quotientMassClass _ _ (hU (v x))
  let s : A.QuotientDensitySweepout K n := {
    slice := F'
    continuous_slice := hCont
    detects := by
      convert hDetect.comp_homeomorph e using 2
      ext x
      exact hEq x
    noConcentration := by
      intro ε hε
      obtain ⟨r, hr, h⟩ := hConc ε hε
      exact ⟨r, hr, fun x q => (hb x).symm ▸ h (v x) q⟩ }
  refine ⟨s, iSup_le fun x => ?_⟩
  change A.quotientClassBoundaryMeasure (F' x) univ ≤ P.quotientCost
  rw [hb x]
  exact hMass (v x)

/-- The quotient cubical density width equals the polygon value when the
Fourier parameter has a finite cubical realization. -/
theorem quotientDensityWidth_eq_quotientPolygonWidth_of_projective
    {ι : Type} [Fintype ι] [DecidableEq ι] (K : UnitGridComplex ι) (n : ℕ)
    (e : K.skeleton (Fintype.card ι) ≃ₜ EquivariantSphere.AntipodalQuotient (ParameterSpace (n + 1)))
    (hEffective : ∀ g : G, A.linear g = 1 → A.translation g = 0 → g = 1) :
    letI := A.frequencyMulAction
    A.quotientDensityWidth n = quotientPolygonWidth A.frequencyPhase (n + 1) := by
  let _ := A.frequencyMulAction
  refine le_antisymm (le_iInf fun P => ?_) (A.quotientPolygonWidth_le_quotientDensityWidth hEffective n)
  obtain ⟨s, hs⟩ := A.exists_quotientDensitySweepout_fourier K n e P.val P.property
  exact (A.quotientDensityWidth_le s).trans hs

end Fourier

end MinMax.FlatTorus.AffineTorusAction
