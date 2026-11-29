import MinMax.FlatTorus.PlanarBoundaryLocalization
import MinMax.FlatTorus.TorusLocalBoundaryFromPlanar
import MinMax.FlatTorus.TorusPlanarDensityCharts

/-!
# Perimeter bounds on the covering plane

A finite local perimeter bound near one lift of every torus point
suffices for the bounded density on the torus to have a finite boundary.
-/

namespace MinMax.FlatTorus

open Filter Function MeasureTheory Metric Set Topology

variable {basis : LatticeBasis}

/-- Finite local unit-test bounds on the periodic lift of a bounded torus
density imply a global finite boundary on the torus. -/
theorem exists_torusAreaDensityBoundary_of_local_cover_test_bounds
    (u : Lp ℝ 1 (latticeArea basis)) (f : Torus basis → ℝ)
    (hf : Measurable f) (hBound : ∀ q, ‖f q‖ ≤ 1) (hu : u =ᵐ[latticeArea basis] f)
    (hLocal : ∀ q : Torus basis, ∃ (x : Plane) (R B : ℝ), (x : Torus basis) = q ∧ 0 < R ∧
      ∀ ω : Plane → Plane →L[ℝ] ℝ, ContDiff ℝ 1 ω → HasCompactSupport ω →
        tsupport ω ⊆ ball x R → (∀ y, ‖ω y‖ ≤ 1) →
          |∫ y : Plane, f (y : Torus basis) * planarExteriorDerivativeCoefficient ω y| ≤ B) :
    ∃ U : VectorMeasure (Torus basis) Plane, IsFiniteMeasure U.variation ∧
      ∀ ω : SmoothTorusOneForm basis, areaDensityBoundary ω.val ω.property u =
        vectorMeasureOneFormEval U ω.val := by
  apply exists_torusAreaDensityBoundary_of_local_planar_boundaries u
  intro q
  obtain ⟨x, R, B, hx, hR, hTests⟩ := hLocal q
  obtain ⟨r, χ, v, hr, _, hOut, hv, hCompact, _, hAgree⟩ :=
    exists_planar_density_cutoff_chart f hf hBound x R hR
  let F (y : Plane) := f (y : Torus basis)
  let K := closedBall x R
  let g := K.indicator F
  have hInt : Integrable g volume := by
    apply (integrable_indicator_iff measurableSet_closedBall).mpr
    exact Measure.integrableOn_of_bounded measure_closedBall_lt_top.ne
      ((hf.comp QuotientAddGroup.continuous_mk.measurable).aestronglyMeasurable)
      (Eventually.of_forall fun y => hBound (y : Torus basis))
  have hgTests (ω : Plane → Plane →L[ℝ] ℝ) (hω : ContDiff ℝ 1 ω) (hωC : HasCompactSupport ω)
      (hωSupport : tsupport ω ⊆ ball x R) (hωNorm : ∀ y, ‖ω y‖ ≤ 1) :
      |∫ y, g y * planarExteriorDerivativeCoefficient ω y| ≤ B := by
    have hEval : (∫ y, g y * planarExteriorDerivativeCoefficient ω y) =
        ∫ y, F y * planarExteriorDerivativeCoefficient ω y := by
      apply integral_congr_ae
      filter_upwards with y
      by_cases hy : y ∈ K
      · rw [show g y = F y from indicator_of_mem hy _]
      · have hyOff : y ∉ tsupport ω := fun h => hy (ball_subset_closedBall (hωSupport h))
        have hZero := notMem_tsupport_iff_eventuallyEq.mp hyOff
        have hD : planarExteriorDerivativeCoefficient ω y = 0 := by
          rw [planarExteriorDerivativeCoefficient, hZero.fderiv_eq]
          simp
        rw [hD, mul_zero, mul_zero]
    rw [hEval]
    exact hTests ω hω hωC hωSupport hωNorm
  have hχSupport : tsupport (χ : Plane → ℝ) ⊆ ball x R := by
    rw [χ.tsupport_eq]
    exact closedBall_subset_ball hOut
  obtain ⟨v', W, hv', hFinite, hBoundary⟩ :=
    exists_planarDensityBoundary_of_local_test_bound_mul_cutoff g hInt (ball x R) B hgTests
      χ (χ.contDiff (n := 1)) χ.hasCompactSupport hχSupport
      (fun y => by rw [abs_of_nonneg χ.nonneg]; exact χ.le_one)
  have hSame : v' = v := Lp.ext (by
    filter_upwards [hv, hv'] with y h₁ h₂
    rw [h₁, h₂]
    by_cases hy : y ∈ K
    · rw [show g y = F y from indicator_of_mem hy _]
      exact mul_comm _ _
    · have hOff : y ∉ support (χ : Plane → ℝ) := fun h =>
        hy (ball_subset_closedBall (hχSupport (subset_tsupport _ h)))
      have hz : χ y = 0 := not_not.mp hOff
      simp only [hz, mul_zero, zero_mul])
  subst v'
  let π (y : Plane) := (y : Torus basis)
  refine ⟨π '' ball x r, QuotientAddGroup.isOpenMap_coe _ isOpen_ball, ?_,
    v, W, ‖x‖ + χ.rOut, hFinite, hBoundary, hCompact, ?_⟩
  · exact ⟨x, mem_ball_self hr, hx⟩
  · filter_upwards [hu, hAgree] with y h₁ h₂ hy
    exact h₁.trans (h₂ hy).symm

end MinMax.FlatTorus
