import MinMax.FlatTorus.QuotientBorelSubarcMass
import MinMax.FlatTorus.QuotientIntrinsicChartCurrentAssembly

/-! # Lifting independently specified quotient arc currents -/

namespace MinMax.FlatTorus

open Function MeasureTheory Set unitInterval
open MinMax.MetricCurrent
open scoped ENNReal NNReal

variable {basis : LatticeBasis}

/-- Multiplying a signed integer-rectifiable presentation by an integer
preserves the specified carrier and scales its action and variation. -/
theorem TorusIntegerRectifiableOne.exists_integerMultiple
    (R : TorusIntegerRectifiableOne basis) (k : ℤ) :
    ∃ S : TorusIntegerRectifiableOne basis, S.carrier = R.carrier ∧
      (∀ q, S.multiplicity q = k * R.multiplicity q) ∧
      S.toVectorMeasure.variation univ = ‖(k : ℝ)‖ₑ * R.toVectorMeasure.variation univ ∧
      S.metricOneCurrent.action = k • R.metricOneCurrent.action := by
  let S : TorusIntegerRectifiableOne basis :=
    { R with
      multiplicity := fun q => k * R.multiplicity q
      measurable_multiplicity := measurable_const.mul R.measurable_multiplicity
      integrable := by
        apply (R.integrable.smul (k : ℝ)).congr
        exact Filter.Eventually.of_forall (fun q => by
          change (k : ℝ) • ((R.multiplicity q : ℝ) • R.tangent q) =
            ((k * R.multiplicity q : ℤ) : ℝ) • R.tangent q
          rw [Int.cast_mul, mul_smul]) }
  have hVector : S.toVectorMeasure = (k : ℝ) • R.toVectorMeasure := by
    simp only [S, TorusIntegerRectifiableOne.toVectorMeasure, Int.cast_mul, mul_smul]
    exact withDensityᵥ_smul' _ _
  refine ⟨S, rfl, fun _ => rfl, ?_, ?_⟩
  · rw [hVector, VectorMeasure.variation_smul]
    simp only [Measure.smul_apply, Measure.nnreal_smul_coe_apply, enorm_eq_nnnorm]
  · have hModule : S.toRectifiableMeasure = k • R.toRectifiableMeasure := by
      apply Subtype.ext
      change S.toVectorMeasure = k • R.toVectorMeasure
      rw [hVector]
      apply VectorMeasure.ext
      intro B _
      change (k : ℝ) • R.toVectorMeasure B = k • R.toVectorMeasure B
      exact Int.cast_smul_eq_zsmul ℝ k _
    rw [← torusRectifiableToMetricAction_of_presentation S, hModule, map_zsmul,
      torusRectifiableToMetricAction_of_presentation]

namespace AffineTorusAction

variable {G : Type*} [Group G] [Fintype G] (A : AffineTorusAction G basis)

/-- An intrinsic current represented on disjoint Borel pieces of embedded
regular quotient arcs, with summable integer weights, has a rectifiable
torus lift. The summed intrinsic Hausdorff masses give its exact variation
and every mirror-relative test has the same action. -/
theorem exists_projectedCurrent_of_intrinsic_borel_subarcs
    (hEffective : ∀ g : G, A.linear g = 1 → A.translation g = 0 → g = 1) :
    letI := A.torusMulAction
    letI := A.orbitMetric
    ∀ (T : MetricOneCurrent (TorusOrbit G basis)),
    NullSingletonClass (T.control : Measure (TorusOrbit G basis)) →
    ∀ (γ : ℕ → C(I, TorusOrbit G basis)) (K : ℕ → ℝ≥0)
      (hLip : ∀ n, LipschitzWith (K n) (γ n)),
    (∀ n, Injective (γ n)) →
    (∀ n t, t ∈ Ioo (0 : I) 1 → γ n t ∈ A.regularOrbitLocus) →
    ∀ (S : ℕ → Set I) (hS : ∀ n, MeasurableSet (S n)) (k : ℕ → ℤ),
    (∀ n, k n ≠ 0) →
    ∀ (D : ℕ → Set (TorusOrbit G basis)) (hD : ∀ n, MeasurableSet (D n)),
    (∀ n, D n = γ n '' S n) → Pairwise (Disjoint on D) →
    (∀ᵐ y ∂(T.control : Measure (TorusOrbit G basis)), y ∈ A.regularOrbitLocus → y ∈ ⋃ n, D n) →
    (∑' n, ‖(k n : ℝ)‖ₑ * (μH[1] : Measure (TorusOrbit G basis)) (D n)) < ∞ →
    (∀ n (f π : LipschitzTest (TorusOrbit G basis)),
      T.restrictedCoefficientAction π (MetricOneCurrent.lipschitzToL1 T.control f) (D n) (hD n) =
        (k n : ℝ) * (restrictedArcMetricOneCurrent (γ n) (hLip n) (Subtype.val '' S n)
          (unitInterval.measurableEmbedding_coe.measurableSet_image' (hS n))).action f π) →
    ∃ R : TorusIntegerRectifiableOne basis,
      R.toVectorMeasure.variation univ =
        ∑' n, ‖(k n : ℝ)‖ₑ * (μH[1] : Measure (TorusOrbit G basis)) (D n) ∧
      (∀ (f π : LipschitzTest (TorusOrbit G basis)), (∀ y ∈ A.quotientMirrorLocus, f y = 0) →
        T.action f π = (A.quotientRectifiableMetricOneCurrent R).action f π) ∧
      ∀ (π : LipschitzTest (TorusOrbit G basis)), (∀ y ∈ A.quotientMirrorLocus, π y = 0) →
        T.action (LipschitzTest.const 1) π =
          (A.quotientRectifiableMetricOneCurrent R).action (LipschitzTest.const 1) π := by
  classical
  let _ := A.torusMulAction
  let _ := A.orbitMetric
  intro T hAtom γ K hLip hInj hRegular S hS k hk D hD hImage hDis hCover hMass hLocal
  choose U hCarrier hNonzero hLength hAction using fun n =>
    A.exists_rectifiable_lift_borel_subarc (γ n) (K n) (hLip n) (hInj n) (hRegular n) (S n) (hS n)
  choose V hVCarrier hVMult hVMass hVAction using fun n => (U n).exists_integerMultiple (k n)
  have hCombinedMass (n : ℕ) : (V n).toVectorMeasure.variation univ =
      ‖(k n : ℝ)‖ₑ * (μH[1] : Measure (TorusOrbit G basis)) (D n) := by
    rw [hVMass n, hLength n, hImage n]
  have hVOver (n : ℕ) : (V n).carrier ⊆ (torusOrbitProjection G basis) ⁻¹' D n :=
    fun q hq => hImage n ▸ hCarrier n (hVCarrier n ▸ hq)
  have hVDis : Pairwise (Disjoint on fun n => (V n).carrier) := by
    intro m n hmn
    exact ((hDis hmn).preimage (torusOrbitProjection G basis)).mono (hVOver m) (hVOver n)
  have hVNonzero (n : ℕ) (q : Torus basis) (hq : q ∈ (V n).carrier) :
      (V n).multiplicity q ≠ 0 := by
    rw [hVMult n]
    exact mul_ne_zero (hk n) (hNonzero n q (hVCarrier n ▸ hq))
  have hVLocal (n : ℕ) (f π : LipschitzTest (TorusOrbit G basis)) :
      T.restrictedCoefficientAction π (MetricOneCurrent.lipschitzToL1 T.control f) (D n) (hD n) =
        (A.quotientRectifiableMetricOneCurrent (V n)).action f π := by
    have hProjected :
        (A.quotientRectifiableMetricOneCurrent (V n)).action f π =
          (k n : ℝ) * (A.quotientRectifiableMetricOneCurrent (U n)).action f π := by
      let q := torusOrbitProjection G basis
      let hq := A.lipschitzWith_orbitProjection
      change (V n).metricOneCurrent.action (f.comp q hq) (π.comp q hq) =
        (k n : ℝ) * (U n).metricOneCurrent.action (f.comp q hq) (π.comp q hq)
      rw [hVAction n]
      simp only [Pi.smul_apply, zsmul_eq_mul]
    rw [hProjected, hAction n, hLocal n]
  let _ := hAtom
  have hEnds : ∀ᵐ y ∂(T.control : Measure (TorusOrbit G basis)),
      y ∉ range (fun n => γ n 0) ∪ range (fun n => γ n 1) :=
    ae_iff.mpr (by
      have hNull := ((countable_range (fun n => γ n 0)).union
        (countable_range (fun n => γ n 1))).measure_zero (T.control : Measure (TorusOrbit G basis))
      rwa [show {y | ¬ y ∉ range (fun n => γ n 0) ∪ range (fun n => γ n 1)} =
        range (fun n => γ n 0) ∪ range (fun n => γ n 1) by
          exact Set.ext (fun _ => not_not)])
  have hRegularCover : ∀ᵐ y ∂(T.control : Measure (TorusOrbit G basis)),
      y ∈ A.regularOrbitLocus ↔ y ∈ ⋃ n, D n := by
    filter_upwards [hCover, hEnds] with y hCov hNoEnd
    refine ⟨hCov, fun hy => ?_⟩
    obtain ⟨n, hn⟩ := mem_iUnion.mp hy
    rw [hImage n] at hn
    obtain ⟨t, _, rfl⟩ := hn
    have hZero : t ≠ 0 := fun h => hNoEnd (Or.inl ⟨n, by rw [h]⟩)
    have hOne : t ≠ 1 := fun h => hNoEnd (Or.inr ⟨n, by rw [h]⟩)
    exact hRegular n t ⟨lt_of_le_of_ne t.property.1 hZero.symm, lt_of_le_of_ne t.property.2 hOne⟩
  obtain ⟨R, hR, hExact, hBoundary⟩ := A.exists_projectedCurrent_of_rectifiable_Borel_chart_lifts
    hEffective T hAtom D hD hDis hRegularCover V hVDis hVNonzero
    (by simpa only [hCombinedMass] using hMass) hVLocal
  exact ⟨R, by simpa only [hCombinedMass] using hR, hExact, hBoundary⟩

end AffineTorusAction

end MinMax.FlatTorus
