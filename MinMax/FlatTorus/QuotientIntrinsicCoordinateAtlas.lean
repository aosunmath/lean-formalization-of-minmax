import MinMax.FlatTorus.QuotientIntrinsicArcCoordinateLift

/-! # Relative lifts from a countable integer-coordinate atlas -/

namespace MinMax.FlatTorus.AffineTorusAction

open Filter Function MeasureTheory Set unitInterval
open MinMax.MetricCurrent
open scoped ENNReal NNReal

variable {G : Type*} [Group G] [Fintype G] {basis : LatticeBasis} (A : AffineTorusAction G basis)

/-- A metric one-current whose disjoint regular chart pieces have integer
interval pushforwards and summable intrinsic lengths lifts to one rectifiable
torus current. Its lifted variation is the sum of their weighted lengths.
Its relative action and scalar relative boundary agree with the intrinsic
current. -/
theorem exists_rectifiable_lift_of_integer_coordinate_atlas
    (hEffective : ∀ g : G, A.linear g = 1 → A.translation g = 0 → g = 1) :
    letI := A.torusMulAction
    letI := A.orbitMetric
    ∀ (T : MetricOneCurrent (TorusOrbit G basis)),
    NullSingletonClass (T.control : Measure (TorusOrbit G basis)) →
    ∀ (γ : ℕ → C(I, TorusOrbit G basis)) (K : ℕ → ℝ≥0) (_hγ : ∀ n, LipschitzWith (K n) (γ n)),
    (∀ n, Injective (γ n)) →
    (∀ n t, t ∈ Ioo (0 : I) 1 → γ n t ∈ A.regularOrbitLocus) →
    ∀ (S : ℕ → Set I) (m : ℕ → ℝ), (∀ n, 0 < m n) →
    (∀ n s, s ∈ S n → ∀ t ∈ S n, m n * dist s t ≤ dist (γ n s) (γ n t)) →
    ∀ (D : ℕ → Set (TorusOrbit G basis)) (hD : ∀ n, MeasurableSet (D n)),
    (∀ n, D n = γ n '' S n) → Pairwise (Disjoint on D) →
    (∀ᵐ y ∂(T.control : Measure (TorusOrbit G basis)), y ∈ A.regularOrbitLocus ↔ y ∈ ⋃ n, D n) →
    ∀ (B : ℕ → ℝ≥0∞), (∑' n, B n) < ∞ →
    (∀ n (β : LipschitzTest (TorusOrbit G basis)),
      (∀ y, β y ∈ Icc (0 : ℝ) 1) → (∀ t ∈ S n, β (γ n t) = (t : ℝ)) →
      ∃ (w : ℝ → ℝ) (hw : Integrable w (volume.restrict (Ioc (0 : ℝ) 1))),
        Measurable w ∧ (∀ t : I, t ∉ S n → w t = 0) ∧
        (∀ᵐ t ∂volume.restrict (Ioc (0 : ℝ) 1), ∃ k : ℤ, w t = k) ∧
        ((T.restrictBorel (D n) (hD n)).pushforward β β.lipschitzWith).action =
          (weightedIntervalMetricOneCurrent zero_le_one w hw).action ∧
        (∑' k : ℤ, ‖(k : ℝ)‖ₑ * (μH[1] : Measure (TorusOrbit G basis))
          (γ n '' {t : I | w t = k ∧ (t : ℝ) ∈ Ioc 0 1})) ≤ B n) →
    ∃ (w : ℕ → ℝ → ℝ) (R : TorusIntegerRectifiableOne basis),
      R.toVectorMeasure.variation univ = ∑' n, ∑' k : ℤ,
        ‖(k : ℝ)‖ₑ * (μH[1] : Measure (TorusOrbit G basis))
          (γ n '' {t : I | w n t = k ∧ (t : ℝ) ∈ Ioc 0 1}) ∧
      R.toVectorMeasure.variation univ ≤ ∑' n, B n ∧
      (∀ (f π : LipschitzTest (TorusOrbit G basis)),
        (∀ y ∈ A.quotientMirrorLocus, f y = 0) → T.action f π =
          (A.quotientRectifiableMetricOneCurrent R).action f π) ∧
      ∀ (π : LipschitzTest (TorusOrbit G basis)), (∀ y ∈ A.quotientMirrorLocus, π y = 0) →
        T.action (LipschitzTest.const 1) π =
          (A.quotientRectifiableMetricOneCurrent R).action (LipschitzTest.const 1) π := by
  classical
  let _ := A.torusMulAction
  let _ := A.orbitMetric
  intro T hAtom γ K hγ hInj hRegular S m hm hBi D hD hImage hDDis hCover B hB hCoord
  have hSupport (n : ℕ) :
      ∀ᵐ y ∂((T.restrictBorel (D n) (hD n)).control : Measure (TorusOrbit G basis)),
        y ∈ γ n '' S n := by
    rw [T.restrictBorel_control, FiniteMeasure.restrict_measure_eq, ← hImage n]
    exact ae_restrict_mem (hD n)
  choose w R hCar hNZ hMass hBound hAction using fun n =>
    A.exists_rectifiable_lift_of_integer_arc_coordinate (T.restrictBorel (D n) (hD n))
      (γ n) (K n) (hγ n) (hInj n) (hRegular n) (S n) (m n) (B n) (hm n) (hBi n)
      (hSupport n) (hCoord n)
  have hOver (n : ℕ) : (R n).carrier ⊆ (torusOrbitProjection G basis) ⁻¹' D n := by
    rw [hImage n]
    exact hCar n
  have hDis : Pairwise (Disjoint on fun n => (R n).carrier) := by
    intro m n hmn
    exact ((hDDis hmn).preimage (torusOrbitProjection G basis)).mono (hOver m) (hOver n)
  have hCost := ENNReal.tsum_le_tsum hBound
  obtain ⟨U, hU, hPairs, hBoundary⟩ := A.exists_projectedCurrent_of_rectifiable_Borel_chart_lifts
    hEffective T hAtom D hD hDDis hCover R hDis hNZ (hCost.trans_lt hB)
    (fun n f π => congrFun (congrFun (hAction n) f) π)
  refine ⟨w, U, ?_, hU.trans_le hCost, hPairs, hBoundary⟩
  rw [hU, tsum_congr hMass]

end MinMax.FlatTorus.AffineTorusAction
