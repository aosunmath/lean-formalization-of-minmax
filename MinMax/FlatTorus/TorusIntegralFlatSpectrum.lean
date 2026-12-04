import MinMax.FlatTorus.DensitySpectrumFormula
import MinMax.FlatTorus.TorusIntegralFlatFillingCover
import MinMax.VolumeSpectrum.CoverPowerCoveringHomeomorph

/-! # Widths in the torus integral-flat zero component -/

namespace MinMax.FlatTorus

open AffineTorusAction MeasureTheory Metric ProjectiveSignSimplices Set Topology
open scoped ENNReal

attribute [local instance] torusAmbientPolyhedralFlatGroup torusIntegralFlatOneMetric torusIndicatorFlatMetric

abbrev TorusIntegralFlatZeroComponent (basis : LatticeBasis) :=
  connectedComponentIn {x : TorusIntegralFlatOneCompletion basis | torusIntegralFlatOneEndpoint basis x = 0} 0

private noncomputable def torusIntegralFlatQuotientHomeomorph (basis : LatticeBasis) :
    letI := (trivialAction basis).torusMulAction
    IndicatorFilling.ComplementQuotient (torusOrbitArea TrivialGroup basis) ≃ₜ TorusIntegralFlatZeroComponent basis := by
  let _ := (trivialAction basis).torusMulAction
  let _ := quotientLiftedIndicatorFlatMetric (G := TrivialGroup) (basis := basis)
  exact (trivialQuotientFlatFillingEquiv basis).toHomeomorph.trans (torusIntegralFlatZeroComponentHomeomorph basis)

private noncomputable def torusTrivialQuotientFillingHomeomorph (basis : LatticeBasis) :
    letI := (trivialAction basis).torusMulAction
    IndicatorFilling (torusOrbitArea TrivialGroup basis) ≃ₜ IndicatorFilling (latticeArea basis) := by
  let _ := (trivialAction basis).torusMulAction
  let L := liftTorusOrbitFilling (G := TrivialGroup) (basis := basis)
  have h : Isometry L := by
    apply Isometry.of_dist_eq
    intro f g
    rw [dist_liftTorusOrbitFilling, Nat.card_eq_fintype_card, Fintype.card_unique, Nat.cast_one, one_mul]
  exact (show IndicatorFilling (torusOrbitArea TrivialGroup basis) ≃ᵢ IndicatorFilling (latticeArea basis) from
    { toEquiv := Equiv.ofBijective L ⟨h.injective, surjective_liftTorusOrbitFilling_trivialAction basis⟩
      isometry_toFun := h }).toHomeomorph

private theorem torusIntegralFlatFillingProjection_lift (basis : LatticeBasis) :
    letI := (trivialAction basis).torusMulAction
    ∀ f : IndicatorFilling (torusOrbitArea TrivialGroup basis),
      torusIntegralFlatFillingProjection basis (torusTrivialQuotientFillingHomeomorph basis f) =
        torusIntegralFlatQuotientHomeomorph basis (IndicatorFilling.project (torusOrbitArea TrivialGroup basis) f) := by
  let _ := (trivialAction basis).torusMulAction
  intro f
  change torusIntegralFlatZeroComponentHomeomorph basis (IndicatorFilling.project _ (liftTorusOrbitFilling f)) =
    torusIntegralFlatZeroComponentHomeomorph basis (liftTorusOrbitFillingClass (IndicatorFilling.project _ f))
  rw [liftTorusOrbitFillingClass_project]

private theorem torusTrivialQuotientFillingHomeomorph_vadd (basis : LatticeBasis) :
    letI := (trivialAction basis).torusMulAction
    ∀ (a : ZMod 2) (f : IndicatorFilling (torusOrbitArea TrivialGroup basis)),
      torusTrivialQuotientFillingHomeomorph basis (a +ᵥ f) = a +ᵥ torusTrivialQuotientFillingHomeomorph basis f := by
  let _ := (trivialAction basis).torusMulAction
  intro a f
  change liftTorusOrbitFilling (a +ᵥ f) = a +ᵥ liftTorusOrbitFilling f
  by_cases ha : a = 0
  · rw [ha, zero_vadd, zero_vadd]
  · rw [IndicatorFilling.vadd_eq_complement_of_ne_zero _ ha,
      IndicatorFilling.vadd_eq_complement_of_ne_zero _ ha, liftTorusOrbitFilling_complement]

/-- Finite-perimeter slices in the integral-flat zero component. -/
abbrev TorusIntegralFlatBoundary (basis : LatticeBasis) :=
  let _ := (trivialAction basis).torusMulAction
  {x : TorusIntegralFlatZeroComponent basis // torusIndicatorClassPerimeter
    (liftTorusOrbitFillingClass ((torusIntegralFlatQuotientHomeomorph basis).symm x)) ≠ ∞}

private noncomputable def trivialTorusOrbitIsometry (basis : LatticeBasis) :
    letI := (trivialAction basis).torusMulAction
    letI := (trivialAction basis).orbitMetric
    Torus basis ≃ᵢ TorusOrbit TrivialGroup basis := by
  let _ := (trivialAction basis).torusMulAction
  let _ := (trivialAction basis).orbitMetric
  have h := isometry_torusOrbitProjection_trivialAction basis
  exact { toEquiv := Equiv.ofBijective (torusOrbitProjection TrivialGroup basis)
            ⟨h.injective, Quotient.mk''_surjective⟩
          isometry_toFun := h }

/-- The slice measure on the torus is the perimeter measure in the
isometrically identified quotient by the one-element group. -/
noncomputable def torusIntegralFlatBoundaryMeasure (x : TorusIntegralFlatBoundary basis) : Measure (Torus basis) := by
  let A := trivialAction basis
  let _ := A.torusMulAction
  let _ := A.orbitMetric
  exact (A.quotientClassBoundaryMeasure ⟨(torusIntegralFlatQuotientHomeomorph basis).symm x.val, x.property⟩).map
    (trivialTorusOrbitIsometry basis).symm

/-- The slice measure in the integral-flat model is the variation of the
oriented boundary of either complementary torus filling. -/
theorem torusIntegralFlatBoundaryMeasure_eq_variation
    (x : TorusIntegralFlatBoundary basis) (f : IndicatorFilling (latticeArea basis))
    (hf : torusIntegralFlatFillingProjection basis f = x.val)
    (W : VectorMeasure (Torus basis) Plane) [IsFiniteMeasure W.variation]
    (hW : ∀ ω : SmoothTorusOneForm basis,
      areaDensityBoundary ω.val ω.property f.val = vectorMeasureOneFormEval W ω.val) :
    torusIntegralFlatBoundaryMeasure x = W.variation := by
  let A := trivialAction basis
  let _ := A.torusMulAction
  let _ := A.orbitMetric
  let e := torusIntegralFlatQuotientHomeomorph basis
  let Q := trivialTorusOrbitIsometry basis
  obtain ⟨u, hu⟩ := surjective_liftTorusOrbitFilling_trivialAction basis f
  let v : A.QuotientFinitePerimeterFilling := ⟨u, by
    rw [hu]
    exact (torusAreaDensityPerimeter_ne_top_iff f.val).mpr ⟨W, inferInstance, hW⟩⟩
  have he : e (IndicatorFilling.project (torusOrbitArea TrivialGroup basis) u) = x.val := by
    rw [← torusIntegralFlatFillingProjection_lift]
    change torusIntegralFlatFillingProjection basis (liftTorusOrbitFilling u) = x.val
    rw [hu, hf]
  have hClass : (⟨e.symm x.val, x.property⟩ : FinitePerimeterQuotientIndicatorClass TrivialGroup basis) = A.quotientMassClass v :=
    FinitePerimeterQuotientIndicatorClass.ext (e.symm_apply_eq.mpr he.symm)
  have hV (ω : SmoothTorusOneForm basis) :
      areaDensityBoundary ω.val ω.property (liftTorusOrbitFilling v.val).val = vectorMeasureOneFormEval W ω.val := by
    change areaDensityBoundary ω.val ω.property (liftTorusOrbitFilling u).val = _
    rw [hu]
    exact hW ω
  apply Measure.ext
  intro s hs
  change ((A.quotientClassBoundaryMeasure ⟨e.symm x.val, x.property⟩).map Q.symm) s = W.variation s
  rw [hClass, A.quotientClassBoundaryMeasure_quotientMassClass v W hV,
    Measure.map_apply Q.symm.continuous.measurable hs, A.quotientBoundaryMeasure_apply _ _
      (hs.preimage Q.symm.continuous.measurable), Nat.card_eq_fintype_card, Fintype.card_unique, Nat.cast_one, div_one]
  congr 1
  ext p
  change Q.symm (Q p) ∈ s ↔ p ∈ s
  rw [Q.symm_apply_apply]

/-- A detecting cubical sweepout in the torus integral-flat zero component. -/
structure TorusIntegralFlatSweepout (basis : LatticeBasis) {ι : Type} [Fintype ι] [DecidableEq ι]
    (K : UnitGridComplex ι) (n : ℕ) where
  slice : K.skeleton (Fintype.card ι) → TorusIntegralFlatBoundary basis
  continuous_slice : Continuous fun x => (slice x).val
  detects : DetectsCoverPower (isAddQuotientCoveringMap_torusIntegralFlatFillingProjection (basis := basis)) n
    ⟨fun x => (slice x).val, continuous_slice⟩
  noConcentration : ∀ ε : ℝ, 0 < ε → ∃ r > 0, ∀ x p,
    torusIntegralFlatBoundaryMeasure (slice x) (ball p r) ≤ ENNReal.ofReal ε

noncomputable def TorusIntegralFlatSweepout.maxMass {ι : Type} [Fintype ι] [DecidableEq ι]
    {K : UnitGridComplex ι} {n : ℕ} (s : TorusIntegralFlatSweepout basis K n) : ℝ≥0∞ :=
  ⨆ x, torusIntegralFlatBoundaryMeasure (s.slice x) univ

private theorem torusIntegralFlatBoundaryMeasure_ball (x : TorusIntegralFlatBoundary basis) (p : Torus basis) (r : ℝ) :
    letI := (trivialAction basis).torusMulAction
    letI := (trivialAction basis).orbitMetric
    torusIntegralFlatBoundaryMeasure x (ball p r) =
      (trivialAction basis).quotientClassBoundaryMeasure
        ⟨(torusIntegralFlatQuotientHomeomorph basis).symm x.val, x.property⟩
        (ball (trivialTorusOrbitIsometry basis p) r) := by
  let _ := (trivialAction basis).torusMulAction
  let _ := (trivialAction basis).orbitMetric
  let e := trivialTorusOrbitIsometry basis
  have h : e.symm ⁻¹' ball p r = ball (e p) r := by
    ext q
    change dist (e.symm q) p < r ↔ dist q (e p) < r
    rw [← e.dist_eq, e.apply_symm_apply]
  rw [torusIntegralFlatBoundaryMeasure, Measure.map_apply e.symm.continuous.measurable isOpen_ball.measurableSet, h]

private theorem torusIntegralFlatBoundaryMeasure_univ (x : TorusIntegralFlatBoundary basis) :
    letI := (trivialAction basis).torusMulAction
    torusIntegralFlatBoundaryMeasure x univ = (trivialAction basis).quotientClassBoundaryMeasure
      ⟨(torusIntegralFlatQuotientHomeomorph basis).symm x.val, x.property⟩ univ := by
  let _ := (trivialAction basis).torusMulAction
  let _ := (trivialAction basis).orbitMetric
  rw [torusIntegralFlatBoundaryMeasure,
    Measure.map_apply (trivialTorusOrbitIsometry basis).symm.continuous.measurable MeasurableSet.univ, preimage_univ]

noncomputable def QuotientDensitySweepout.toTorusIntegralFlat {ι : Type} [Fintype ι] [DecidableEq ι]
    {K : UnitGridComplex ι} {n : ℕ} (s : (trivialAction basis).QuotientDensitySweepout K n) :
    TorusIntegralFlatSweepout basis K n := by
  let A := trivialAction basis
  let _ := A.torusMulAction
  let _ := A.orbitMetric
  let e := torusIntegralFlatQuotientHomeomorph basis
  let F := torusTrivialQuotientFillingHomeomorph basis
  let c (x : K.skeleton (Fintype.card ι)) : TorusIntegralFlatBoundary basis :=
    ⟨e (s.slice x).val, by
      change torusIndicatorClassPerimeter (liftTorusOrbitFillingClass (e.symm (e (s.slice x).val))) ≠ ∞
      rw [e.symm_apply_apply]
      exact (s.slice x).property⟩
  refine ⟨c, e.continuous.comp s.continuous_slice, ?_, ?_⟩
  · exact s.detects.map_coveringHomeomorph _ _ e F
      (torusIntegralFlatFillingProjection_lift basis) (torusTrivialQuotientFillingHomeomorph_vadd basis)
  · intro ε hε
    obtain ⟨r, hr, hNo⟩ := s.noConcentration ε hε
    refine ⟨r, hr, fun x p => ?_⟩
    rw [torusIntegralFlatBoundaryMeasure_ball]
    have hClass : (⟨e.symm (c x).val, (c x).property⟩ : FinitePerimeterQuotientIndicatorClass TrivialGroup basis) = s.slice x :=
      FinitePerimeterQuotientIndicatorClass.ext (e.symm_apply_apply _)
    rw [hClass]
    exact hNo x _

noncomputable def TorusIntegralFlatSweepout.toQuotientDensity {ι : Type} [Fintype ι] [DecidableEq ι]
    {K : UnitGridComplex ι} {n : ℕ} (s : TorusIntegralFlatSweepout basis K n) :
    (trivialAction basis).QuotientDensitySweepout K n := by
  let A := trivialAction basis
  let _ := A.torusMulAction
  let _ := A.orbitMetric
  let e := torusIntegralFlatQuotientHomeomorph basis
  let F := torusTrivialQuotientFillingHomeomorph basis
  refine ⟨fun x => ⟨e.symm (s.slice x).val, (s.slice x).property⟩,
    e.symm.continuous.comp s.continuous_slice, ?_, ?_⟩
  · apply s.detects.map_coveringHomeomorph _ _ e.symm F.symm
    · intro f
      apply e.injective
      rw [e.apply_symm_apply, ← torusIntegralFlatFillingProjection_lift, F.apply_symm_apply]
    · intro a f
      apply F.injective
      rw [F.apply_symm_apply, torusTrivialQuotientFillingHomeomorph_vadd, F.apply_symm_apply]
  · intro ε hε
    obtain ⟨r, hr, hNo⟩ := s.noConcentration ε hε
    refine ⟨r, hr, fun x p => ?_⟩
    obtain ⟨q, rfl⟩ := (trivialTorusOrbitIsometry basis).surjective p
    rw [← torusIntegralFlatBoundaryMeasure_ball (s.slice x) q r]
    exact hNo x q

theorem TorusIntegralFlatSweepout.maxMass_toQuotientDensity {ι : Type} [Fintype ι] [DecidableEq ι]
    {K : UnitGridComplex ι} {n : ℕ} (s : TorusIntegralFlatSweepout basis K n) :
    s.toQuotientDensity.maxMass (trivialAction basis) = s.maxMass := by
  let _ := (trivialAction basis).torusMulAction
  exact iSup_congr fun x => (torusIntegralFlatBoundaryMeasure_univ (s.slice x)).symm

theorem QuotientDensitySweepout.maxMass_toTorusIntegralFlat {ι : Type} [Fintype ι] [DecidableEq ι]
    {K : UnitGridComplex ι} {n : ℕ} (s : (trivialAction basis).QuotientDensitySweepout K n) :
    (QuotientDensitySweepout.toTorusIntegralFlat s).maxMass = s.maxMass (trivialAction basis) := by
  let _ := (trivialAction basis).torusMulAction
  apply iSup_congr
  intro x
  let e := torusIntegralFlatQuotientHomeomorph basis
  let t := QuotientDensitySweepout.toTorusIntegralFlat s
  rw [torusIntegralFlatBoundaryMeasure_univ]
  have hClass : (⟨e.symm (t.slice x).val,
      (t.slice x).property⟩ : FinitePerimeterQuotientIndicatorClass TrivialGroup basis) = s.slice x := by
    apply FinitePerimeterQuotientIndicatorClass.ext
    change e.symm (e (s.slice x).val) = (s.slice x).val
    exact e.symm_apply_apply _
  rw [hClass]

/-- The torus width defined using the integral-flat endpoint, its zero
component, and the double cover of complementary torus fillings. -/
noncomputable def torusIntegralFlatWidth (basis : LatticeBasis) : ℕ → ℝ≥0∞
  | 0 => 0
  | n + 1 => sInf {M | ∃ (ι : Type) (f : Fintype ι) (d : DecidableEq ι) (K : @UnitGridComplex ι d),
      ∃ s : @TorusIntegralFlatSweepout basis ι f d K n, s.maxMass = M}

private theorem torusIntegralFlatWidth_succ_eq_polygonWidth (basis : LatticeBasis) (n : ℕ) :
    torusIntegralFlatWidth basis (n + 1) = polygonWidth basis (n + 1) := by
  let A := trivialAction basis
  let _ := A.torusMulAction
  let _ := A.orbitMetric
  let _ := A.frequencyMulAction
  have hWidth : torusIntegralFlatWidth basis (n + 1) = A.quotientDensityWidth n := by
    apply congrArg sInf
    ext M
    constructor
    · rintro ⟨ι, f, d, K, s, hs⟩
      exact ⟨ι, f, d, K, @TorusIntegralFlatSweepout.toQuotientDensity basis ι f d K n s,
        (@TorusIntegralFlatSweepout.maxMass_toQuotientDensity basis ι f d K n s).trans hs⟩
    · rintro ⟨ι, f, d, K, s, hs⟩
      exact ⟨ι, f, d, K, @QuotientDensitySweepout.toTorusIntegralFlat basis ι f d K n s,
        (@QuotientDensitySweepout.maxMass_toTorusIntegralFlat basis ι f d K n s).trans hs⟩
  rw [hWidth, A.quotientDensityWidth_eq_quotientPolygonWidth (trivialAction_effective basis),
    quotientPolygonWidth_trivialAction]

/-- The exact polygon formula for widths of the torus integral-flat zero component. -/
theorem torusIntegralFlatWidth_eq_polygonWidth (basis : LatticeBasis) (p : ℕ) :
    torusIntegralFlatWidth basis p = polygonWidth basis p := by
  cases p with
  | zero => exact torusDensityWidth_eq_polygonWidth basis 0
  | succ n => exact torusIntegralFlatWidth_succ_eq_polygonWidth basis n

/-- The manuscript's Fourier family gives a detecting integral-flat
sweepout with maximal mass at most the chosen polygon's half-perimeter. -/
theorem exists_torusIntegralFlatSweepout_fourier (P : LatticePolygon basis) (n : ℕ)
    (hP : n + 2 ≤ P.latticePointCount) :
    ∃ s : TorusIntegralFlatSweepout basis (ProjectiveSignedSimplex.parameterComplex (n + 1)) n,
      s.maxMass ≤ P.halfPerimeter := by
  let A := trivialAction basis
  let _ := A.frequencyMulAction
  let Q := trivialInvariantPolygon P
  have hQ : n + 2 ≤ Q.orbitCount A.frequencyPhase := by
    rw [orbitCount_trivialAction]
    exact hP
  obtain ⟨s, hs⟩ := A.exists_quotientDensitySweepout_fourier
    (ProjectiveSignedSimplex.parameterComplex (n + 1)) n
    (ProjectiveSignedSimplex.parameterComplexHomeomorph (n + 1)) Q hQ
  refine ⟨QuotientDensitySweepout.toTorusIntegralFlat s, ?_⟩
  rw [QuotientDensitySweepout.maxMass_toTorusIntegralFlat]
  exact hs.trans_eq (quotientCost_trivialAction Q)

theorem torusIntegralFlatWidth_pairs (basis : LatticeBasis) (k : ℕ) :
    torusIntegralFlatWidth basis (2 * k + 1) = torusIntegralFlatWidth basis (2 * k + 2) := by
  simpa only [torusIntegralFlatWidth_eq_polygonWidth] using polygonWidth_pairs basis k

theorem torusIntegralFlatWidth_one_eq_two_mul_latticeSystole (basis : LatticeBasis) :
    torusIntegralFlatWidth basis 1 = 2 * latticeSystole basis := by
  rw [torusIntegralFlatWidth_eq_polygonWidth, polygonWidth_one_eq_two_mul_latticeSystole]

theorem torusIntegralFlatWidth_two_eq_two_mul_latticeSystole (basis : LatticeBasis) :
    torusIntegralFlatWidth basis 2 = 2 * latticeSystole basis := by
  rw [torusIntegralFlatWidth_eq_polygonWidth, polygonWidth_two_eq_two_mul_latticeSystole]

theorem nonempty_torusIsometry_of_torusIntegralFlatWidth_eq {basis₁ basis₂ : LatticeBasis}
    (he : ∀ p : ℕ, torusIntegralFlatWidth basis₁ p = torusIntegralFlatWidth basis₂ p) :
    Nonempty (Torus basis₁ ≃ᵢ Torus basis₂) :=
  nonempty_torusIsometry_of_polygonWidth_eq fun p => by simpa only [torusIntegralFlatWidth_eq_polygonWidth] using he p

end MinMax.FlatTorus
