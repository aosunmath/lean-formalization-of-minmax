import MinMax.FlatTorus.TorusAmbientCyclesRectifiable
import MinMax.FlatTorus.TorusHalfDifferenceContinuity
import MinMax.FlatTorus.TorusRectifiableCycleParityRigidity

/-! # Unoriented tangent tests for mod-two torus cycles -/

namespace MinMax.FlatTorus

open Filter MeasureTheory Set Topology
open scoped BoundedContinuousFunction ENNReal NNReal

variable {basis : LatticeBasis}

attribute [local instance] torusAmbientPolyhedralFlatGroup

/-- Integration of a test of position and tangent against the variation
of a rectifiable torus cycle. Even tests depend only on the tangent line. -/
noncomputable def TorusIntegerRectifiableOne.tangentTestIntegral
    (R : TorusIntegerRectifiableOne basis) (φ : Torus basis × Plane → ℝ) : ℝ :=
  ∫ q, φ (q, R.tangent q) ∂R.toVectorMeasure.variation

/-- A test even in the tangent variable has the same integral for any two
mass-attaining closed representatives of one ambient mod-two class. -/
theorem TorusIntegerRectifiableOne.tangentTestIntegral_eq_of_modTwoClass_eq
    (R S : TorusIntegerRectifiableOne basis) (hR : HasTorusFiniteOrientedBoundary R.toVectorMeasure 0)
    (hS : HasTorusFiniteOrientedBoundary S.toVectorMeasure 0) (hClass : R.modTwoClass = S.modTwoClass)
    (hRM : R.toVectorMeasure.variation.real univ ≤ sInf {b | HasTorusAmbientMassBound R.modTwoClass b})
    (hSM : S.toVectorMeasure.variation.real univ ≤ sInf {b | HasTorusAmbientMassBound S.modTwoClass b})
    (φ : Torus basis × Plane → ℝ) (hEven : ∀ q v, φ (q, -v) = φ (q, v)) :
    R.tangentTestIntegral φ = S.tangentTestIntegral φ := by
  let μ := (μH[1] : Measure (Torus basis))
  have hOdd : R.oddCarrier =ᵐ[μ] S.oddCarrier :=
    oddCarrier_ae_eq_of_modTwoClass_eq_of_same_endpoints R S 0 hR hS hClass
  have hAligned : ∀ᵐ q ∂μ.restrict (R.carrier ∩ S.carrier),
      S.tangent q = R.tangent q ∨ S.tangent q = -R.tangent q :=
    R.orientation.ae_eq_or_eq_neg R.measurableSet_carrier S.measurableSet_carrier R.rectifiable S.orientation
  have hAE : ∀ᵐ q ∂μ.restrict R.oddCarrier, q ∈ S.oddCarrier := by
    apply (ae_restrict_iff' R.measurableSet_oddCarrier).mpr
    filter_upwards [hOdd] with q hq
    exact hq.mp
  have hDir : ∀ᵐ q ∂μ.restrict R.oddCarrier, S.tangent q = R.tangent q ∨ S.tangent q = -R.tangent q := by
    apply (ae_restrict_iff' R.measurableSet_oddCarrier).mpr
    filter_upwards [(ae_restrict_iff' (R.measurableSet_carrier.inter S.measurableSet_carrier)).mp hAligned,
      (ae_restrict_iff' R.measurableSet_oddCarrier).mp hAE] with q hDir hMem hq
    exact hDir ⟨hq.1, (hMem hq).1⟩
  rw [tangentTestIntegral, tangentTestIntegral,
    R.variation_eq_restrict_oddCarrier_of_ambientMass_minimal hRM,
    S.variation_eq_restrict_oddCarrier_of_ambientMass_minimal hSM,
    ← Measure.restrict_congr_set hOdd]
  apply integral_congr_ae
  filter_upwards [hDir] with q hq
  rcases hq with h | h <;> rw [h]
  exact (hEven q (R.tangent q)).symm

/-- The polar vector of an integer rectifiable measure is a choice of unit
orientation on its tangent line almost everywhere for variation. -/
theorem TorusIntegerRectifiableOne.exists_polar_tangent
    (R : TorusIntegerRectifiableOne basis) :
    ∃ g : Torus basis → Plane, Measurable g ∧ Integrable g R.toVectorMeasure.variation ∧
      R.toVectorMeasure.variation.withDensityᵥ g = R.toVectorMeasure ∧
      ∀ᵐ q ∂R.toVectorMeasure.variation, g q = R.tangent q ∨ g q = -R.tangent q := by
  let μ := (μH[1] : Measure (Torus basis)).restrict R.carrier
  let w (q : Torus basis) : ℝ≥0∞ := (R.multiplicity q).natAbs
  let g (q : Torus basis) : Plane := ((R.multiplicity q).sign : ℝ) • R.tangent q
  have hw : Measurable w := by
    exact (measurable_of_countable (fun n : ℤ => (n.natAbs : ℝ≥0∞))).comp R.measurable_multiplicity
  have hg : Measurable g :=
    ((measurable_of_countable (fun n : ℤ => (n.sign : ℝ))).comp R.measurable_multiplicity).smul R.orientation.measurable
  have hScalar (m : ℤ) : (m.natAbs : ℝ) * (m.sign : ℝ) = (m : ℝ) := by
    rcases lt_trichotomy m 0 with hm | rfl | hm
    · rw [Nat.cast_natAbs, Int.cast_abs, abs_of_neg (by exact_mod_cast hm), Int.sign_eq_neg_one_of_neg hm]
      simp
    · simp
    · rw [Nat.cast_natAbs, Int.cast_abs, abs_of_pos (by exact_mod_cast hm), Int.sign_eq_one_of_pos hm]
      simp
  have hPoint (q : Torus basis) : (w q).toReal • g q = (R.multiplicity q : ℝ) • R.tangent q := by
    change ((R.multiplicity q).natAbs : ℝ) • (((R.multiplicity q).sign : ℝ) • R.tangent q) = _
    rw [smul_smul, hScalar]
  have hI : Integrable (fun q => (w q).toReal • g q) μ := by simpa only [hPoint] using R.integrable
  have hFin : ∀ᵐ q ∂μ, w q < ∞ := Eventually.of_forall fun _ => ENNReal.natCast_lt_top _
  have hG : Integrable g R.toVectorMeasure.variation := by
    rw [R.variation_toVectorMeasure]
    exact (integrable_withDensity_iff_integrable_smul₀' hw.aemeasurable hFin).mpr hI
  refine ⟨g, hg, hG, ?_, ?_⟩
  · rw [R.variation_toVectorMeasure, ← withDensityᵥ_smul_eq_withDensityᵥ_withDensity' hw.aemeasurable hFin hI]
    simpa only [hPoint] using (show μ.withDensityᵥ (fun q => (R.multiplicity q : ℝ) • R.tangent q) =
      R.toVectorMeasure from rfl)
  · have hZero : R.toVectorMeasure.variation {q | R.multiplicity q = 0} = 0 := by
      rw [R.variation_toVectorMeasure, withDensity_apply _ (measurableSet_eq_fun R.measurable_multiplicity measurable_const)]
      exact lintegral_eq_zero_of_ae_eq_zero (by
        filter_upwards [ae_restrict_mem (measurableSet_eq_fun R.measurable_multiplicity (measurable_const (a := 0)))] with q hq
        change R.multiplicity q = 0 at hq
        simp [hq])
    have hNZ : ∀ᵐ q ∂R.toVectorMeasure.variation, R.multiplicity q ≠ 0 := by
      rw [ae_iff]
      simpa only [not_not] using hZero
    filter_upwards [hNZ] with q hq
    rcases lt_or_gt_of_ne hq with hNeg | hPos
    · exact Or.inr (by simp [g, Int.sign_eq_neg_one_of_neg hNeg])
    · exact Or.inl (by simp [g, Int.sign_eq_one_of_pos hPos])

/-- Strict convergence of oriented rectifiable torus measures gives
convergence against every bounded continuous even tangent test. -/
theorem tendsto_tangentTestIntegral_of_strict_convergence
    (R : ℕ → TorusIntegerRectifiableOne basis) (S : TorusIntegerRectifiableOne basis)
    {C : ℝ≥0} (hBound : ∀ n, (R n).toVectorMeasure.variation univ ≤ (C : ℝ≥0∞))
    (hMass : Tendsto (fun n => (R n).toVectorMeasure.variation.real univ) atTop
      (𝓝 (S.toVectorMeasure.variation.real univ)))
    (hWeak : ∀ ω : ContinuousOneForm basis, ContDiff ℝ 1 (fun p : Plane => ω (p : Torus basis)) →
      Tendsto (fun n => vectorMeasureOneFormEval (R n).toVectorMeasure ω) atTop
        (𝓝 (vectorMeasureOneFormEval S.toVectorMeasure ω)))
    (φ : Torus basis × Plane →ᵇ ℝ) (hEven : ∀ q v, φ (q, -v) = φ (q, v)) :
    Tendsto (fun n => (R n).tangentTestIntegral φ) atTop (𝓝 (S.tangentTestIntegral φ)) := by
  choose g hg hgi hD hSign using fun n => (R n).exists_polar_tangent
  obtain ⟨v, hv, hvi, hvD, hvSign⟩ := S.exists_polar_tangent
  have hUnit {T : TorusIntegerRectifiableOne basis} {w : Torus basis → Plane}
      (hw : ∀ᵐ q ∂T.toVectorMeasure.variation, w q = T.tangent q ∨ w q = -T.tangent q) :
      ∀ᵐ q ∂T.toVectorMeasure.variation, ‖w q‖ = 1 := by
    filter_upwards [hw] with q hq
    rcases hq with h | h <;> simp [h, T.orientation.unit]
  have hEval {T : TorusIntegerRectifiableOne basis} {w : Torus basis → Plane}
      (hw : ∀ᵐ q ∂T.toVectorMeasure.variation, w q = T.tangent q ∨ w q = -T.tangent q) :
      (∫ q, φ (q, w q) ∂T.toVectorMeasure.variation) = T.tangentTestIntegral φ := by
    apply integral_congr_ae
    filter_upwards [hw] with q hq
    rcases hq with h | h <;> simp [h, hEven]
  have h := tendsto_torusPolar_test_of_strict_convergence (fun n => (R n).toVectorMeasure) S.toVectorMeasure
    hBound hMass hWeak g v hg hgi hD (fun n => hUnit (hSign n)) hv hvi hvD (hUnit hvSign) φ
  simp_rw [hEval (hSign _), hEval hvSign] at h
  exact h

end MinMax.FlatTorus
