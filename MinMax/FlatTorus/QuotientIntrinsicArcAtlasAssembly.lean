import MinMax.FlatTorus.MetricCurrentIntegerCoordinateBorel
import MinMax.FlatTorus.QuotientIntrinsicArcBorelCoordinate
import MinMax.FlatTorus.QuotientIntrinsicChartCurrentAssembly
import MinMax.FlatTorus.QuotientRectifiableMetricClasses

/-! # Assembling intrinsic arc lifts with a local sharp mass estimate -/

namespace MinMax.FlatTorus.AffineTorusAction

open Filter Function MeasureTheory Set unitInterval
open MinMax.MetricCurrent
open scoped ENNReal NNReal

variable {G : Type*} [Group G] [Fintype G] {basis : LatticeBasis} (A : AffineTorusAction G basis)

/-- A small-mass local representative on each atlas piece produces a global
relative lift with total variation bounded by the control of the regular locus.
The interval coordinate weights are extracted from open-set integrality. -/
theorem exists_rectifiable_lift_of_integer_atlas_of_local_mass
    (hEffective : ∀ g : G, A.linear g = 1 → A.translation g = 0 → g = 1) :
    letI := A.torusMulAction
    letI := A.orbitMetric
    ∀ (T : MetricOneCurrent (TorusOrbit G basis)), T.HasIntegerIntervalCoordinates →
    NullSingletonClass (T.control : Measure (TorusOrbit G basis)) →
    ∀ (D : ℕ → Set (TorusOrbit G basis)) (hD : ∀ n, MeasurableSet (D n)),
    Pairwise (Disjoint on D) →
    (∀ᵐ y ∂(T.control : Measure (TorusOrbit G basis)), y ∈ A.regularOrbitLocus ↔ y ∈ ⋃ n, D n) →
    ∀ (γ : ℕ → C(I, TorusOrbit G basis)) (K : ℕ → ℝ≥0) (_hγ : ∀ n, LipschitzWith (K n) (γ n)),
    (∀ n, Injective (γ n)) → (∀ n t, t ∈ Ioo (0 : I) 1 → γ n t ∈ A.regularOrbitLocus) →
    ∀ (S : ℕ → Set I) (m : ℕ → ℝ), (∀ n, MeasurableSet (S n)) → (∀ n, 0 < m n) →
    (∀ n s, s ∈ S n → ∀ t ∈ S n, m n * dist s t ≤ dist (γ n s) (γ n t)) →
    (∀ n, D n = γ n '' S n) →
    (∀ n (R : TorusIntegerRectifiableOne basis), R.carrier ⊆ (torusOrbitProjection G basis) ⁻¹' D n →
      (T.restrictBorel (D n) (hD n)).action = (A.quotientRectifiableMetricOneCurrent R).action →
      ∃ Q : TorusIntegerRectifiableOne basis,
        Q.carrier ⊆ (torusOrbitProjection G basis) ⁻¹' D n ∧
        Q.toVectorMeasure.variation univ ≤ (T.control : Measure (TorusOrbit G basis)) (D n) ∧
        (A.quotientRectifiableMetricOneCurrent Q).action = (A.quotientRectifiableMetricOneCurrent R).action) →
    ∃ R : TorusIntegerRectifiableOne basis,
      R.toVectorMeasure.variation univ ≤ (T.control : Measure (TorusOrbit G basis)) A.regularOrbitLocus ∧
      (∀ f π : LipschitzTest (TorusOrbit G basis), A.IsRelativeCoefficientTest f →
        T.action f π = (A.quotientRectifiableMetricOneCurrent R).action f π) ∧
      ∀ π : LipschitzTest (TorusOrbit G basis), A.IsRelativeCoefficientTest π →
        T.action (LipschitzTest.const 1) π =
          (A.quotientRectifiableMetricOneCurrent R).action (LipschitzTest.const 1) π := by
  classical
  let _ := A.torusMulAction
  let _ := A.orbitMetric
  intro T hT hAtoms D hD hDis hCover γ K hγ hInj hReg S m hS hm hBi hImage hImprove
  let μ := (T.control : Measure (TorusOrbit G basis))
  let q := torusOrbitProjection G basis
  have hSupport (n : ℕ) :
      ∀ᵐ y ∂((T.restrictBorel (D n) (hD n)).control : Measure (TorusOrbit G basis)), y ∈ γ n '' S n := by
    rw [MetricOneCurrent.restrictBorel_control, FiniteMeasure.restrict_measure_eq, ← hImage n]
    exact ae_restrict_mem (hD n)
  have hLocal (n : ℕ) : ∃ R : TorusIntegerRectifiableOne basis,
      R.carrier ⊆ q ⁻¹' D n ∧
      (∀ x ∈ R.carrier, R.multiplicity x ≠ 0) ∧
      R.toVectorMeasure.variation univ ≤ μ (D n) ∧
      (T.restrictBorel (D n) (hD n)).action = (A.quotientRectifiableMetricOneCurrent R).action := by
    obtain ⟨_, R, hR, _, _, hAction⟩ := A.exists_rectifiable_lift_of_integer_Borel_arc_coordinate
      (T.restrictBorel (D n) (hD n)) (γ n) (K n) (hγ n) (hInj n) (hReg n) (S n) (hS n)
      (m n) (hm n) (hBi n) (hSupport n) (fun β hβ _ => hT.exists_borel_weight β hβ (D n) (hD n))
    rw [← hImage n] at hR
    obtain ⟨Q, hQ, hMass, hSame⟩ := hImprove n R hR hAction
    obtain ⟨W, hW, hNZ, hVec⟩ := Q.exists_with_nonzero_multiplicity_on Q.carrier
      Q.measurableSet_carrier Q.toVectorMeasure_restrict_carrier
    have hWQ : W.toRectifiableMeasure = Q.toRectifiableMeasure := Subtype.ext hVec
    have hWA := congrArg A.quotientRectifiableToMetricAction hWQ
    simp only [A.quotientRectifiableToMetricAction_of_presentation] at hWA
    exact ⟨W, hW.trans hQ, hNZ, by rw [hVec]; exact hMass, hAction.trans (hSame.symm.trans hWA.symm)⟩
  choose R hR hNZ hMass hAction using hLocal
  have hRDis : Pairwise (Disjoint on fun n => (R n).carrier) := by
    intro n m hnm
    exact ((hDis hnm).preimage q).mono (hR n) (hR m)
  have hTotal : (∑' n, (R n).toVectorMeasure.variation univ) ≤ μ A.regularOrbitLocus := by
    calc
      _ ≤ ∑' n, μ (D n) := ENNReal.tsum_le_tsum hMass
      _ = μ (⋃ n, D n) := (measure_iUnion hDis hD).symm
      _ = _ := measure_congr (hCover.mono fun _ h => propext h.symm)
  obtain ⟨W, hW, hRelative, hBoundary⟩ := A.exists_projectedCurrent_of_rectifiable_Borel_chart_lifts
    hEffective T hAtoms D hD hDis hCover R hRDis hNZ
    (hTotal.trans_lt (measure_lt_top μ _)) (fun n f π => congrFun (congrFun (hAction n) f) π)
  exact ⟨W, hW.trans_le hTotal, hRelative, hBoundary⟩

end MinMax.FlatTorus.AffineTorusAction
