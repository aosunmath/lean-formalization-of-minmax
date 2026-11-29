import MinMax.FlatTorus.TorusBVCompactness
import MinMax.FlatTorus.TorusDensityBoundary
import MinMax.FlatTorus.TorusVectorMeasureMass

/-!
# Averaging contracts the boundary mass of a torus density

Pairing an averaged density with a one-form is the average of the
original boundary pairings on translated one-forms. Positive normalized
kernels therefore preserve the sharp mass bound.
-/

namespace MinMax.FlatTorus

open Filter MeasureTheory Set
open scoped ENNReal

variable {basis : LatticeBasis}

set_option maxHeartbeats 1200000 in
theorem densityBoundaryTrace_torusAverage (κ : C(Torus basis, ℝ))
    (u : Lp ℝ 1 (latticeProbability basis)) (ω : SmoothTorusOneForm basis) :
    let μ := latticeProbability basis
    densityBoundaryTrace basis (ContinuousMap.toLp 1 μ ℝ (torusAverage κ u)) ω =
      ∫ y, κ y * (∫ x, u x * exteriorDerivativeCoefficient ω.val (x + y) ∂μ) ∂μ := by
  intro μ
  let d : C(Torus basis, ℝ) := ⟨exteriorDerivativeCoefficient ω.val,
    LatticePolygon.continuous_exteriorDerivativeCoefficient ω.val ω.property⟩
  let v := ContinuousMap.toLp 1 μ ℝ (torusAverage κ u)
  let F (p : Torus basis × Torus basis) := u (p.1 - p.2) * (κ p.2 * d p.1)
  have hu := L1.integrable_coeFn u
  have hF : Integrable F (μ.prod μ) := by
    have h := (measurePreserving_sub_prod μ μ).integrable_comp_of_integrable (hu.comp_fst μ)
    have hK : Continuous (fun p : Torus basis × Torus basis => κ p.2 * d p.1) :=
      (κ.continuous.comp continuous_snd).mul (d.continuous.comp continuous_fst)
    exact h.mul_bdd hK.aestronglyMeasurable (Eventually.of_forall fun p => by
      rw [norm_mul]
      exact mul_le_mul (κ.norm_coe_le_norm p.2) (d.norm_coe_le_norm p.1) (norm_nonneg _) (norm_nonneg _))
  change (∫ x, v x * d x ∂μ) = ∫ y, κ y * (∫ x, u x * d (x + y) ∂μ) ∂μ
  calc
    _ = ∫ x, torusAverage κ u x * d x ∂μ :=
      integral_congr_ae ((ContinuousMap.coeFn_toLp (p := 1) (𝕜 := ℝ) μ (torusAverage κ u)).mono
        fun x hx => congrArg (· * d x) hx)
    _ = ∫ x, (∫ y, F (x, y) ∂μ) ∂μ := by
      apply integral_congr_ae
      refine Eventually.of_forall fun x => ?_
      change torusAverage κ u x * d x = ∫ y, F (x, y) ∂μ
      rw [torusAverage_apply_swap, ← integral_mul_const]
      exact integral_congr_ae (Eventually.of_forall fun y => mul_assoc _ _ _)
    _ = ∫ y, (∫ x, F (x, y) ∂μ) ∂μ :=
      (integral_prod _ hF).symm.trans (integral_prod_symm _ hF)
    _ = _ := by
      apply integral_congr_ae
      refine Eventually.of_forall fun y => ?_
      change (∫ x, F (x, y) ∂μ) = κ y * ∫ x, u x * d (x + y) ∂μ
      rw [← integral_add_right_eq_self (fun x => F (x, y)) y, ← integral_const_mul]
      apply integral_congr_ae
      exact Eventually.of_forall fun x => by
        simp only [F, add_sub_cancel_right]
        ring

set_option maxHeartbeats 1100000 in
/-- Averaging with a nonnegative normalized kernel gives a boundary
with mass at most that of the original density. -/
theorem exists_torusAverage_boundary_mass_le (κ : C(Torus basis, ℝ))
    (hκ : ∀ y, 0 ≤ κ y) (hκ₁ : (∫ y, κ y ∂latticeProbability basis) = 1)
    (u : Lp ℝ 1 (latticeProbability basis)) (U : VectorMeasure (Torus basis) Plane)
    [IsFiniteMeasure U.variation]
    (hU : ∀ ω : SmoothTorusOneForm basis, densityBoundaryTrace basis u ω =
      vectorMeasureOneFormEval U ω.val) :
    let μ := latticeProbability basis
    let v := ContinuousMap.toLp 1 μ ℝ (torusAverage κ u)
    ∃ V : VectorMeasure (Torus basis) Plane, IsFiniteMeasure V.variation ∧
      (∀ ω : SmoothTorusOneForm basis, densityBoundaryTrace basis v ω =
        vectorMeasureOneFormEval V ω.val) ∧ V.variation.real univ ≤ U.variation.real univ := by
  intro μ v
  let B := U.variation.real univ
  have hB : 0 ≤ B := measureReal_nonneg
  have hTrace (ω : SmoothTorusOneForm basis) : ‖densityBoundaryTrace basis v ω‖ ≤ B * ‖ω.val‖ := by
    change ‖densityBoundaryTrace basis (ContinuousMap.toLp 1 μ ℝ (torusAverage κ u)) ω‖ ≤ _
    rw [densityBoundaryTrace_torusAverage]
    have hBound (y : Torus basis) : ‖∫ x, u x * exteriorDerivativeCoefficient ω.val (x + y) ∂μ‖ ≤ B * ‖ω.val‖ := by
      obtain ⟨p, rfl⟩ := QuotientAddGroup.mk_surjective y
      let o : SmoothTorusOneForm basis := ⟨translateTest ω.val p, contDiff_translateTest ω.property p⟩
      have hEq (x : Torus basis) : exteriorDerivativeCoefficient o.val x =
          exteriorDerivativeCoefficient ω.val (x + (p : Torus basis)) := by
        simp only [o, exteriorDerivativeCoefficient, testDerivative_translateTest]
      simp_rw [← hEq]
      change ‖densityBoundaryTrace basis u o‖ ≤ B * ‖ω.val‖
      rw [hU, Real.norm_eq_abs]
      have h := abs_vectorMeasureOneFormEval_le U o.val.continuous.measurable o.val.norm_coe_le_norm
      exact h.trans (by rw [mul_comm]; exact mul_le_mul_of_nonneg_left (norm_translateTest_le ω.val p) hB)
    have hκI := κ.continuous.integrable_of_hasCompactSupport (μ := μ) (HasCompactSupport.of_compactSpace _)
    calc
      _ ≤ ∫ y, κ y * (B * ‖ω.val‖) ∂μ := by
        apply norm_integral_le_of_norm_le (hκI.mul_const _)
        exact Eventually.of_forall fun y => by
          rw [norm_mul, Real.norm_of_nonneg (hκ y)]
          exact mul_le_mul_of_nonneg_left (hBound y) (hκ y)
      _ = B * ‖ω.val‖ := by rw [integral_mul_const, hκ₁, one_mul]
  have hV := torusVariationBound_of_densityBoundaryTrace hB hTrace
  let d : Fin 2 → Plane := ![-coordinateVector 1, coordinateVector 0]
  obtain ⟨V, hFin, hBd⟩ := exists_torusDensityBoundary_of_directionalVariation v (fun i => B * ‖d i‖)
    (fun i ψ hψ => hV ψ hψ (d i))
  let := hFin
  refine ⟨V, hFin, hBd, ?_⟩
  apply torusVectorMeasure_variation_le_of_smooth_tests V
  intro ω hω hnorm
  rw [← hBd ⟨ω, hω⟩, ← Real.norm_eq_abs]
  exact (hTrace ⟨ω, hω⟩).trans
    ((mul_le_mul_of_nonneg_left ((ContinuousMap.norm_le _ zero_le_one).mpr hnorm) hB).trans_eq (mul_one B))

end MinMax.FlatTorus
