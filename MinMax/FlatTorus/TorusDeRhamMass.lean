import MinMax.FlatTorus.TorusDeRhamSmoothTests

/-! # Classical test-form mass of torus currents -/

namespace MinMax.FlatTorus

open Filter MeasureTheory Set Topology
open scoped ContDiff

variable {basis : LatticeBasis}

/-- The mass bound on smooth one-forms in comass is exactly the total
variation bound for the representing vector measure. -/
theorem torusDeRhamOneMass_le_iff (U : VectorMeasure (Torus basis) Plane)
    [IsFiniteMeasure U.variation] (B : ℝ) (hB : 0 ≤ B) :
    U.variation.real univ ≤ B ↔
      ∀ η : TorusCInfOneForm basis, |vectorMeasureOneFormEval U η.val| ≤ B * ‖η.val‖ := by
  constructor
  · intro h η
    refine (abs_vectorMeasureOneFormEval_le U η.val.continuous.measurable η.val.norm_coe_le_norm).trans ?_
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_right h (norm_nonneg _)
  · intro h
    apply torusVectorMeasure_variation_le_of_smooth_tests U
    intro η hη hη₁
    obtain ⟨g, hg, _⟩ := exists_torusCInfOneForm_approximation ⟨η, hη⟩
    have hEval : Tendsto (fun n => vectorMeasureOneFormEval U (g n).val) atTop
        (𝓝 (vectorMeasureOneFormEval U η)) :=
      (vectorMeasureOneFormFunctional U).continuous.continuousAt.tendsto.comp hg
    have hNorm : Tendsto (fun n => B * ‖(g n).val‖) atTop (𝓝 (B * ‖η‖)) :=
      (continuous_const.mul (@continuous_norm (ContinuousOneForm basis) _)).continuousAt.tendsto.comp hg
    have hLim : |vectorMeasureOneFormEval U η| ≤ B * ‖η‖ := by
      apply le_of_tendsto_of_tendsto' hEval.abs hNorm
      intro n
      exact h (g n)
    exact hLim.trans (mul_le_of_le_one_right hB ((ContinuousMap.norm_le _ zero_le_one).mpr hη₁))

/-- Smooth periodic scalar coefficients are uniformly dense among the
continuous coefficients of top-degree forms. -/
theorem dense_torusDeRhamTopTests (basis : LatticeBasis) :
    Dense {f : C(Torus basis, ℝ) | ContDiff ℝ ∞ (fun x : Plane => f (x : Torus basis))} := by
  apply Metric.dense_iff.mpr
  intro f ε hε
  obtain ⟨g, hNear, hg⟩ := Metric.dense_iff.mp (dense_differentiableTestAlgebra basis)
    f (ε / 2) (half_pos hε)
  obtain ⟨h, hSmooth, hApprox, _⟩ :=
    exists_smoothTorusTest_approximation_with_derivative g hg (half_pos (half_pos hε))
  refine ⟨h, ?_, hSmooth⟩
  have hh : dist h g ≤ ε / 2 / 2 := by
    rw [dist_eq_norm]
    refine (ContinuousMap.norm_le _ (half_pos (half_pos hε)).le).mpr fun q => ?_
    simpa only [ContinuousMap.sub_apply, ← dist_eq_norm] using (hApprox q).le
  have hTotal := dist_triangle h g f
  rw [Metric.mem_ball] at hNear ⊢
  linarith

/-- The top-degree current defined by an integrable density has mass bound
B on smooth two-forms exactly when its L¹ norm is at most B. -/
theorem torusDeRhamTwoMass_le_iff (u : Lp ℝ 1 (latticeArea basis)) (B : ℝ) (hB : 0 ≤ B) :
    ‖u‖ ≤ B ↔
      ∀ f : C(Torus basis, ℝ), ContDiff ℝ ∞ (fun x : Plane => f (x : Torus basis)) →
        ‖∫ q, u q * f q ∂latticeArea basis‖ ≤ B * ‖f‖ := by
  rw [L1.norm_eq_integral_norm]
  have hu := L1.integrable_coeFn u
  constructor
  · intro h f _
    exact (norm_integral_mul_continuousMap_le hu f).trans (mul_le_mul_of_nonneg_right h (norm_nonneg _))
  · intro h
    apply integral_norm_le_of_continuous_tests hu hB
    have hClosed : IsClosed {f : C(Torus basis, ℝ) |
        ‖integralMulContinuousMap hu f‖ ≤ B * ‖f‖} :=
      isClosed_le (integralMulContinuousMap hu).continuous.norm (continuous_const.mul continuous_norm)
    have hSubset : {f : C(Torus basis, ℝ) | ContDiff ℝ ∞ (fun x : Plane => f (x : Torus basis))} ⊆
        {f : C(Torus basis, ℝ) | ‖integralMulContinuousMap hu f‖ ≤ B * ‖f‖} :=
      fun f hf => h f hf
    intro f
    exact closure_minimal hSubset hClosed (dense_torusDeRhamTopTests basis f)

end MinMax.FlatTorus
