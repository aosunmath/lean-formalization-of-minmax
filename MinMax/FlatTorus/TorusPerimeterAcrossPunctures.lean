import MinMax.FlatTorus.PlanarPuncturePerimeter
import MinMax.FlatTorus.TorusPerimeterFromCover

/-!
# Local torus perimeter bounds across finitely many punctures

A bounded periodic density with local unit-test bounds off finitely many
chart points has a global finite distributional boundary on the torus.
-/

namespace MinMax.FlatTorus

open Filter MeasureTheory Metric Set Topology

variable {basis : LatticeBasis}

/-- Finite punctures in planar covering charts do not obstruct the global
finite-perimeter conclusion for a bounded torus density. -/
theorem exists_torusAreaDensityBoundary_of_local_cover_punctured_test_bounds
    (u : Lp ℝ 1 (latticeArea basis)) (f : Torus basis → ℝ)
    (hf : Measurable f) (hBound : ∀ q, ‖f q‖ ≤ 1) (hu : u =ᵐ[latticeArea basis] f)
    (hLocal : ∀ q : Torus basis, ∃ (x : Plane) (R B : ℝ) (T : Finset Plane),
      (x : Torus basis) = q ∧ 0 < R ∧
      ∀ ω : Plane → Plane →L[ℝ] ℝ, ContDiff ℝ 1 ω → HasCompactSupport ω →
        tsupport ω ⊆ ball x R \ (↑T : Set Plane) → (∀ y, ‖ω y‖ ≤ 1) →
          |∫ y : Plane, f (y : Torus basis) * planarExteriorDerivativeCoefficient ω y| ≤ B) :
    ∃ U : VectorMeasure (Torus basis) Plane, IsFiniteMeasure U.variation ∧
      ∀ ω : SmoothTorusOneForm basis, areaDensityBoundary ω.val ω.property u =
        vectorMeasureOneFormEval U ω.val := by
  apply exists_torusAreaDensityBoundary_of_local_cover_test_bounds u f hf hBound hu
  intro q
  obtain ⟨x, R, B, T, hx, hR, hTests⟩ := hLocal q
  let F (y : Plane) := f (y : Torus basis)
  let K := closedBall x R
  let g := K.indicator F
  have hInt : Integrable g volume := by
    apply (integrable_indicator_iff measurableSet_closedBall).mpr
    exact Measure.integrableOn_of_bounded measure_closedBall_lt_top.ne
      ((hf.comp QuotientAddGroup.continuous_mk.measurable).aestronglyMeasurable)
      (Eventually.of_forall fun y => hBound (y : Torus basis))
  have hBoundG : ∀ᵐ y ∂(volume : Measure Plane), |g y| ≤ 1 := by
    filter_upwards with y
    by_cases hy : y ∈ K
    · rw [show g y = F y from indicator_of_mem hy _, ← Real.norm_eq_abs]
      exact hBound _
    · simp [show g y = 0 from indicator_of_notMem hy _]
  have hCompare (ω : Plane → Plane →L[ℝ] ℝ) (hSupp : tsupport ω ⊆ ball x R) :
      (∫ y, g y * planarExteriorDerivativeCoefficient ω y) =
        ∫ y, F y * planarExteriorDerivativeCoefficient ω y := by
    apply integral_congr_ae
    filter_upwards with y
    by_cases hy : y ∈ K
    · rw [show g y = F y from indicator_of_mem hy _]
    · have hyOff : y ∉ tsupport ω := fun h => hy (ball_subset_closedBall (hSupp h))
      have hZero := notMem_tsupport_iff_eventuallyEq.mp hyOff
      have hD : planarExteriorDerivativeCoefficient ω y = 0 := by
        rw [planarExteriorDerivativeCoefficient, hZero.fderiv_eq]
        simp
      rw [hD, mul_zero, mul_zero]
  refine ⟨x, R, B, hx, hR, fun ω hω hωC hωS hωNorm => ?_⟩
  rw [← hCompare ω hωS]
  apply planarBoundary_test_bound_on_of_finset_punctured_test_bound (ball x R) T g hInt hBoundG B
    (fun η hη hηC hηSupp hηNorm => ?_) ω hω hωC hωS hωNorm
  rw [hCompare η (hηSupp.trans sdiff_subset)]
  exact hTests η hη hηC hηSupp hηNorm

end MinMax.FlatTorus
