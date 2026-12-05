import MinMax.FlatTorus.MetricCurrentRelativeBoundary
import MinMax.FlatTorus.MetricOneCurrentBorelRestriction
import MinMax.FlatTorus.QuotientConePoints
import MinMax.FlatTorus.QuotientRectifiableCountableAssembly
import MinMax.FlatTorus.QuotientRectifiableMetricCurrent

/-! # Assembling an intrinsic quotient current from its Borel chart lifts -/

namespace MinMax.FlatTorus.AffineTorusAction

open Filter Function MeasureTheory Set
open MinMax.MetricCurrent
open scoped ENNReal

variable {G : Type*} [Group G] [Fintype G] {basis : LatticeBasis} (A : AffineTorusAction G basis)

/-- An independently given atomless metric one-current whose Borel chart
pieces have disjoint rectifiable torus lifts is represented on every
relative test by their rectifiable assembly. -/
theorem exists_projectedCurrent_of_rectifiable_Borel_chart_lifts
    (hEffective : ∀ g : G, A.linear g = 1 → A.translation g = 0 → g = 1) :
    letI := A.torusMulAction
    letI := A.orbitMetric
    ∀ (T : MetricOneCurrent (TorusOrbit G basis)), NullSingletonClass (T.control : Measure (TorusOrbit G basis)) →
    ∀ (D : ℕ → Set (TorusOrbit G basis)) (hD : ∀ n, MeasurableSet (D n)),
    Pairwise (Disjoint on D) →
    (∀ᵐ y ∂(T.control : Measure (TorusOrbit G basis)), y ∈ A.regularOrbitLocus ↔ y ∈ ⋃ n, D n) →
    ∀ (R : ℕ → TorusIntegerRectifiableOne basis),
    Pairwise (Disjoint on fun n => (R n).carrier) →
    (∀ n q, q ∈ (R n).carrier → (R n).multiplicity q ≠ 0) →
    (∑' n, (R n).toVectorMeasure.variation univ) < ∞ →
    (∀ n (f π : LipschitzTest (TorusOrbit G basis)),
      T.restrictedCoefficientAction π (MetricOneCurrent.lipschitzToL1 T.control f) (D n) (hD n) =
        (A.quotientRectifiableMetricOneCurrent (R n)).action f π) →
    ∃ S : TorusIntegerRectifiableOne basis,
      S.toVectorMeasure.variation univ = ∑' n, (R n).toVectorMeasure.variation univ ∧
      (∀ (f π : LipschitzTest (TorusOrbit G basis)), (∀ y ∈ A.quotientMirrorLocus, f y = 0) →
        T.action f π = (A.quotientRectifiableMetricOneCurrent S).action f π) ∧
      ∀ (π : LipschitzTest (TorusOrbit G basis)), (∀ y ∈ A.quotientMirrorLocus, π y = 0) →
        T.action (LipschitzTest.const 1) π =
          (A.quotientRectifiableMetricOneCurrent S).action (LipschitzTest.const 1) π := by
  let _ := A.torusMulAction
  let _ := A.orbitMetric
  intro T hAtoms D hD hDDis hCover R hDis hNonzero hSum hAction
  let _ := hAtoms
  let μ := (T.control : Measure (TorusOrbit G basis))
  obtain ⟨S, _, hMass, hSumS⟩ := A.exists_quotient_rectifiable_disjoint_assembly R hDis hNonzero hSum
  have hCone : ∀ᵐ y ∂μ, y ∉ A.quotientConeLocus :=
    ae_iff.mpr (by simpa using (A.finite_quotientConeLocus hEffective).countable.measure_zero μ)
  let B := ⋃ n, D n
  have hB : MeasurableSet B := MeasurableSet.iUnion hD
  have hBAction (f π : LipschitzTest (TorusOrbit G basis)) :
      T.restrictedCoefficientAction π (MetricOneCurrent.lipschitzToL1 T.control f) B hB =
        (A.quotientRectifiableMetricOneCurrent S).action f π := by
    have hIntrinsic := T.hasSum_restrictedCoefficientAction_iUnion π
      (MetricOneCurrent.lipschitzToL1 T.control f) D hD hDDis
    have hSumT : HasSum (fun n => (A.quotientRectifiableMetricOneCurrent (R n)).action f π)
        (T.restrictedCoefficientAction π (MetricOneCurrent.lipschitzToL1 T.control f) B hB) := by
      simpa only [B, hAction] using hIntrinsic
    exact (hSumT.unique (hSumS f π))
  have hCoverOff : ∀ᵐ y ∂μ, y ∉ B ↔ y ∈ A.quotientMirrorLocus := by
    filter_upwards [hCone, hCover] with y hNotCone hReg
    constructor
    · intro hyD
      by_contra hOff
      exact hNotCone ⟨fun h => hyD (hReg.mp h), hOff⟩
    · intro hyM hyB
      obtain ⟨x, ⟨g, hDet, hFix⟩, rfl⟩ := hyM
      have hg : g ∈ MulAction.stabilizer G x := hFix
      rw [A.stabilizer_eq_bot_of_projection_mem_regularOrbitLocus x (hReg.mpr hyB),
        Subgroup.mem_bot] at hg
      subst g
      rw [map_one] at hDet
      change LinearMap.det (1 : Plane →ₗ[ℝ] Plane) < 0 at hDet
      norm_num at hDet
  have hCompl (f : LipschitzTest (TorusOrbit G basis)) :
      MetricOneCurrent.l1Restriction μ Bᶜ hB.compl (MetricOneCurrent.lipschitzToL1 T.control f) =
        MetricOneCurrent.l1Restriction μ A.quotientMirrorLocus A.isClosed_quotientMirrorLocus.measurableSet
          (MetricOneCurrent.lipschitzToL1 T.control f) := by
    apply Lp.ext
    filter_upwards [MetricOneCurrent.l1Restriction_coeFn μ Bᶜ hB.compl
      (MetricOneCurrent.lipschitzToL1 T.control f),
      MetricOneCurrent.l1Restriction_coeFn μ A.quotientMirrorLocus
        A.isClosed_quotientMirrorLocus.measurableSet (MetricOneCurrent.lipschitzToL1 T.control f),
      hCoverOff] with y hLeft hRight hSame
    rw [hLeft, hRight]
    by_cases hy : y ∈ A.quotientMirrorLocus
    · rw [indicator_of_mem (hSame.mpr hy), indicator_of_mem hy]
    · rw [indicator_of_notMem (fun h => hy (hSame.mp h)), indicator_of_notMem hy]
  have hSplit (f π : LipschitzTest (TorusOrbit G basis)) :
      T.action f π = (A.quotientRectifiableMetricOneCurrent S).action f π +
        (T.restrictBorel A.quotientMirrorLocus A.isClosed_quotientMirrorLocus.measurableSet).action f π := by
    let v := MetricOneCurrent.lipschitzToL1 T.control f
    have hSum := T.restrictedCoefficientAction_disjoint_union π v B Bᶜ hB hB.compl disjoint_compl_right
    have hAll : MetricOneCurrent.l1Restriction μ (B ∪ Bᶜ) (hB.union hB.compl) v = v := by
      apply Lp.ext
      filter_upwards [MetricOneCurrent.l1Restriction_coeFn μ _ (hB.union hB.compl) v] with y hy
      rw [hy, union_compl_self, indicator_of_mem (mem_univ y)]
    unfold MetricOneCurrent.restrictedCoefficientAction at hSum
    rw [hAll, hCompl f, T.l1CoefficientAction_lipschitz] at hSum
    exact hSum.trans (congrArg (· + _) (hBAction f π))
  have hMirrorZero (f : LipschitzTest (TorusOrbit G basis))
      (hf : ∀ y ∈ A.quotientMirrorLocus, f y = 0) (π : LipschitzTest (TorusOrbit G basis)) :
      (T.restrictBorel A.quotientMirrorLocus A.isClosed_quotientMirrorLocus.measurableSet).action f π = 0 := by
    have hBound := (T.restrictBorel A.quotientMirrorLocus
      A.isClosed_quotientMirrorLocus.measurableSet).mass_le f π
    rw [T.restrictBorel_control, FiniteMeasure.restrict_measure_eq] at hBound
    have hZero : (∫ y in A.quotientMirrorLocus, |f y| ∂μ) = 0 := by
      rw [← integral_zero (TorusOrbit G basis) ℝ (μ := μ.restrict A.quotientMirrorLocus)]
      apply integral_congr_ae
      filter_upwards [ae_restrict_mem (μ := μ) A.isClosed_quotientMirrorLocus.measurableSet]
        with y hy using (by simp [hf y hy])
    rw [hZero, mul_zero, abs_nonpos_iff] at hBound
    exact hBound
  refine ⟨S, hMass, fun f π hf => ?_, fun π hπ => ?_⟩
  · rw [hSplit, hMirrorZero f hf, add_zero]
  · rw [hSplit]
    have hZero := (T.restrictBorel A.quotientMirrorLocus
      A.isClosed_quotientMirrorLocus.measurableSet).boundary_eq_zero_on_relative_test
      A.quotientMirrorLocus hMirrorZero π hπ
    rw [hZero, add_zero]

end MinMax.FlatTorus.AffineTorusAction
