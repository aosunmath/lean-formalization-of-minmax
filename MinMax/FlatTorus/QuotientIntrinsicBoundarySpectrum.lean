import MinMax.FlatTorus.QuotientIntrinsicFlatAttainment

/-! # The affine polygon formula with intrinsic carrier lengths -/

namespace MinMax.FlatTorus.AffineTorusAction

open MeasureTheory Metric Set
open scoped ENNReal

variable {G : Type*} [Group G] [Fintype G] {basis : LatticeBasis} (A : AffineTorusAction G basis)
variable (hEffective : ∀ g : G, A.linear g = 1 → A.translation g = 0 → g = 1)

/-- The relative flat norm of a finite-perimeter boundary is the minimum
of its intrinsic quotient decomposition costs. -/
theorem sInf_quotientIntrinsicRelativeFlatCosts_eq_norm : letI := A.torusMulAction
    ∀ x : A.FinitePerimeterQuotientRelativeBoundary hEffective,
      sInf (A.quotientIntrinsicRelativeFlatCosts hEffective x.val) = ‖x.val.val‖ := by
  let _ := A.torusMulAction
  intro x
  have hMem := A.norm_mem_quotientIntrinsicRelativeFlatCosts hEffective x
  have hLower : ∀ r ∈ A.quotientIntrinsicRelativeFlatCosts hEffective x.val, ‖x.val.val‖ ≤ r :=
    fun _ hr => A.norm_le_of_mem_quotientIntrinsicRelativeFlatCosts hEffective hr
  exact le_antisymm (csInf_le ⟨‖x.val.val‖, hLower⟩ hMem) (le_csInf ⟨‖x.val.val‖, hMem⟩ hLower)

/-- Every slice of a relative sweepout has an intrinsic carrier. The same
family of carriers satisfies no concentration with its Hausdorff measures. -/
theorem QuotientRelativeSweepout.exists_intrinsicCarriers {ι : Type} [Fintype ι] [DecidableEq ι]
    {K : UnitGridComplex ι} {n : ℕ} (s : A.QuotientRelativeSweepout hEffective K n) :
    letI := A.torusMulAction
    letI := A.orbitMetric
    ∃ T : K.skeleton (Fintype.card ι) → Set (TorusOrbit G basis),
      (∀ x, MeasurableSet (T x) ∧ A.HasQuotientRegularCarrierClass (T x) (s.slice x).val.val ∧
        A.quotientRelativeBoundaryMeasure hEffective (s.slice x) = (μH[1] : Measure (TorusOrbit G basis)).restrict (T x)) ∧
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
  · unfold QuotientRelativeSweepout.maxMass
    exact iSup_congr fun x => by rw [hMeasure x, Measure.restrict_apply_univ]

/-- The affine polygon width is the infimum of the maximum intrinsic carrier
lengths of detecting relative sweepouts. -/
theorem quotientPolygonWidth_eq_sInf_intrinsicCarrierLengths (n : ℕ) :
    letI := A.torusMulAction
    letI := A.orbitMetric
    letI := A.frequencyMulAction
    quotientPolygonWidth A.frequencyPhase (n + 1) =
      sInf {M | ∃ (ι : Type) (f : Fintype ι) (d : DecidableEq ι) (K : @UnitGridComplex ι d)
        (s : @QuotientRelativeSweepout _ _ _ _ A hEffective ι f d K n)
        (T : @UnitGridComplex.skeleton ι d K (@Fintype.card ι f) → Set (TorusOrbit G basis)),
        (∀ x, MeasurableSet (T x) ∧ A.HasQuotientRegularCarrierClass (T x) (s.slice x).val.val ∧
          A.quotientRelativeBoundaryMeasure hEffective (s.slice x) = (μH[1] : Measure (TorusOrbit G basis)).restrict (T x)) ∧
        (⨆ x, (μH[1] : Measure (TorusOrbit G basis)) (T x)) = M} := by
  let _ := A.torusMulAction
  let _ := A.orbitMetric
  let _ := A.frequencyMulAction
  rw [← A.quotientRelativeWidth_eq_quotientPolygonWidth hEffective]
  apply congrArg sInf
  ext M
  constructor
  · rintro ⟨ι, f, d, K, s, hM⟩
    obtain ⟨T, hT, _, hMax⟩ := @QuotientRelativeSweepout.exists_intrinsicCarriers _ _ _ _ A hEffective ι f d K n s
    exact ⟨ι, f, d, K, s, T, hT, hMax.symm.trans hM⟩
  · rintro ⟨ι, f, d, K, s, T, hT, hM⟩
    refine ⟨ι, f, d, K, s, ?_⟩
    refine (iSup_congr fun x => ?_).trans hM
    rw [(hT x).2.2, Measure.restrict_apply_univ]

end MinMax.FlatTorus.AffineTorusAction
