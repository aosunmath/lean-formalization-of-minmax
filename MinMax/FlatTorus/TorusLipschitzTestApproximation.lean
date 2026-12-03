import MinMax.FlatTorus.ArcInessentialProjection
import MinMax.FlatTorus.DifferentiableTests
import Mathlib.Analysis.Calculus.BumpFunction.SmoothApprox

/-! # Smooth approximation of unit Lipschitz torus tests -/

namespace MinMax.FlatTorus

open Filter Function MeasureTheory Metric Set
open scoped Convolution ContDiff

variable {basis : LatticeBasis}

/-- A one-Lipschitz function on the flat torus admits uniform approximation
by smooth periodic tests with derivative norm at most one. -/
theorem exists_smoothTorusTest_approximation_of_lipschitzWith_one
    (f : Torus basis → ℝ) (hf : LipschitzWith 1 f) {ε : ℝ} (hε : 0 < ε) :
    ∃ ψ : C(Torus basis, ℝ), ContDiff ℝ ∞ (fun p : Plane => ψ (p : Torus basis)) ∧
      (∀ q, ‖testDerivative ψ q‖ ≤ 1) ∧ ∀ q, dist (ψ q) (f q) < ε := by
  let π := QuotientAddGroup.mk' (lattice basis).toAddSubgroup
  let F := f ∘ π
  have hF : LipschitzWith 1 F := by
    change LipschitzWith 1 (f ∘ fun p : Plane => (p : Torus basis))
    simpa only [one_mul] using hf.comp (lipschitzWith_torusProjection basis)
  let fC : C(Torus basis, ℝ) := ⟨f, hf.continuous⟩
  let φ : ContDiffBump (0 : Plane) := ⟨ε / 4, ε / 2, by positivity, by linarith⟩
  let μ : Measure Plane := volume
  let κ := φ.normed μ
  let g := κ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, μ] F
  have hG : ContDiff ℝ ∞ g :=
    φ.hasCompactSupport_normed.contDiff_convolution_left _ φ.contDiff_normed hF.continuous.locallyIntegrable
  have hInt (p : Plane) : Integrable (fun t => κ t * F (p - t)) μ := by
    apply φ.integrable_normed.mul_bdd
    · exact (hF.continuous.comp (continuous_const.sub continuous_id)).aestronglyMeasurable
    · exact Eventually.of_forall fun t => fC.norm_coe_le_norm (π (p - t))
  have hEval (p : Plane) : g p = ∫ t, κ t * F (p - t) ∂μ := rfl
  have hGLip : LipschitzWith 1 g := by
    apply LipschitzWith.of_dist_le_mul
    intro p q
    rw [NNReal.coe_one, one_mul, dist_eq_norm, hEval, hEval, ← integral_sub (hInt p) (hInt q)]
    calc
      ‖∫ t, κ t * F (p - t) - κ t * F (q - t) ∂μ‖ ≤
          ∫ t, ‖κ t * F (p - t) - κ t * F (q - t)‖ ∂μ := norm_integral_le_integral_norm _
      _ ≤ ∫ t, κ t * dist p q ∂μ := by
        apply integral_mono ((hInt p).sub (hInt q)).norm (φ.integrable_normed.mul_const _)
        intro t
        change ‖κ t * F (p - t) - κ t * F (q - t)‖ ≤ κ t * dist p q
        rw [← mul_sub, norm_mul, Real.norm_of_nonneg (φ.nonneg_normed t), ← dist_eq_norm]
        apply mul_le_mul_of_nonneg_left _ (φ.nonneg_normed t)
        have h := hF.dist_le_mul (p - t) (q - t)
        simpa only [NNReal.coe_one, one_mul, dist_sub_right] using h
      _ = _ := by rw [integral_mul_const, φ.integral_normed, one_mul]
  have hCompat (p q : Plane) (h : π p = π q) : g p = g q := by
    rw [hEval, hEval]
    apply integral_congr_ae
    filter_upwards [] with t
    change κ t * f (π (p - t)) = κ t * f (π (q - t))
    rw [map_sub, map_sub, h]
  let ψ : Torus basis → ℝ := Quotient.lift g (fun p q h => hCompat p q (Quotient.sound h))
  have hψLift : (fun p : Plane => ψ (p : Torus basis)) = g := rfl
  have hψC : Continuous ψ := by
    apply (QuotientAddGroup.isQuotientMap_mk (lattice basis).toAddSubgroup).continuous_iff.mpr
    exact hG.continuous
  let ψC : C(Torus basis, ℝ) := ⟨ψ, hψC⟩
  refine ⟨ψC, hG, ?_, ?_⟩
  · intro x
    obtain ⟨p, rfl⟩ := QuotientAddGroup.mk_surjective x
    rw [testDerivative_coe]
    change ‖fderiv ℝ (fun p : Plane => ψ (p : Torus basis)) p‖ ≤ _
    rw [hψLift]
    exact norm_fderiv_le_of_lipschitz ℝ hGLip
  · intro x
    obtain ⟨p, rfl⟩ := QuotientAddGroup.mk_surjective x
    change dist (g p) (F p) < ε
    refine (φ.dist_normed_convolution_le hF.continuous.aestronglyMeasurable (ε := ε / 2) ?_).trans_lt (half_lt_self hε)
    intro y hy
    exact (hF.dist_le_mul y p).trans (by simpa only [NNReal.coe_one, one_mul] using (mem_ball.mp hy).le)

end MinMax.FlatTorus
