import MinMax.FlatTorus.DifferentiableTests
import MinMax.FlatTorus.ArcInessentialProjection
import Mathlib.Analysis.Calculus.BumpFunction.SmoothApprox

/-! # Classical smooth periodic tests are dense with their first derivatives -/

namespace MinMax.FlatTorus

open Filter Function MeasureTheory Metric Set
open scoped Convolution ContDiff

variable {basis : LatticeBasis}
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

/-- Periodic convolution approximates a continuously differentiable torus
test uniformly, including its first derivative. -/
theorem exists_smoothTorusTest_approximation_with_derivative
    (f : C(Torus basis, E)) (hf : ContDiff ℝ 1 (fun p : Plane => f (p : Torus basis)))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ g : C(Torus basis, E), ContDiff ℝ ∞ (fun p : Plane => g (p : Torus basis)) ∧
      (∀ q, dist (g q) (f q) < ε) ∧
      ∀ q, dist (testDerivative g q) (testDerivative f q) < ε := by
  let π := QuotientAddGroup.mk' (lattice basis).toAddSubgroup
  let F := f ∘ π
  let D : C(Torus basis, Plane →L[ℝ] E) := ⟨testDerivative f, continuous_testDerivative hf⟩
  have hπ : LipschitzWith 1 π := lipschitzWith_torusProjection basis
  have hDco (x : Plane) : D (π x) = fderiv ℝ F x := testDerivative_coe f x
  have hfUC := CompactSpace.uniformContinuous_of_continuous f.continuous
  have hDUC := CompactSpace.uniformContinuous_of_continuous D.continuous
  obtain ⟨r₁, hr₁, h₁⟩ := Metric.uniformContinuous_iff.mp hfUC (ε / 2) (half_pos hε)
  obtain ⟨r₂, hr₂, h₂⟩ := Metric.uniformContinuous_iff.mp hDUC (ε / 2) (half_pos hε)
  let r := min r₁ r₂
  have hr : 0 < r := lt_min hr₁ hr₂
  let φ : ContDiffBump (0 : Plane) := ⟨r / 2, r, half_pos hr, half_lt_self hr⟩
  let μ : Measure Plane := volume
  let κ := φ.normed μ
  let G := κ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, μ] F
  have hF : Continuous F := f.continuous.comp hπ.continuous
  have hG : ContDiff ℝ ∞ G :=
    φ.hasCompactSupport_normed.contDiff_convolution_left _ φ.contDiff_normed hF.locallyIntegrable
  have hG_eval (x : Plane) : G x = ∫ t, κ t • F (x - t) ∂μ := rfl
  have hκ : Continuous κ := φ.continuous_normed
  have hC (x : Plane) : Continuous fun t => F (x - t) :=
    hF.comp (continuous_const.sub continuous_id)
  have hCD (x : Plane) : Continuous fun t => D (π (x - t)) :=
    D.continuous.comp (hπ.continuous.comp (continuous_const.sub continuous_id))
  have hGDer (x : Plane) :
      fderiv ℝ G x = (κ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, μ] (D ∘ π)) x := by
    change fderiv ℝ G x = ∫ t, κ t • D (π (x - t)) ∂μ
    apply HasFDerivAt.fderiv
    apply hasFDerivAt_integral_of_dominated_of_fderiv_le (s := univ) (μ := μ)
      (F := fun y t => κ t • F (y - t)) (F' := fun y t => κ t • D (π (y - t)))
      (bound := fun t => ‖κ t‖ * ‖D‖) univ_mem
    · exact Eventually.of_forall fun y => (hκ.smul (hC y)).aestronglyMeasurable
    · exact φ.integrable_normed.smul_bdd ‖f‖ (hC x).aestronglyMeasurable
        (Eventually.of_forall fun t => f.norm_coe_le_norm (π (x - t)))
    · exact (hκ.smul (hCD x)).aestronglyMeasurable
    · exact Eventually.of_forall fun t y _ =>
        (norm_smul_le _ _).trans (mul_le_mul_of_nonneg_left (D.norm_coe_le_norm _) (norm_nonneg _))
    · exact φ.integrable_normed.norm.mul_const _
    · filter_upwards with t y _
      rw [hDco]
      have hFdiff : Differentiable ℝ F := hf.differentiable one_ne_zero
      have hd := (hFdiff (y - t)).hasFDerivAt.comp y
        ((hasFDerivAt_id y).sub_const t)
      have hEq : (κ t • (F ∘ fun z : Plane => z - t)) =
          (fun z => κ t • F (z - t)) := rfl
      rw [← hEq]
      simpa only [id_eq, ContinuousLinearMap.comp_id] using hd.const_smul (κ t)
  have hCompat (x y : Plane) (he : π x = π y) : G x = G y := by
    rw [hG_eval, hG_eval]
    apply integral_congr_ae
    filter_upwards [] with t
    change κ t • f (π (x - t)) = κ t • f (π (y - t))
    rw [π.map_sub, π.map_sub, he]
  let g : Torus basis → E := Quotient.lift G (fun x y h => hCompat x y (Quotient.sound h))
  have hg : Continuous g :=
    (QuotientAddGroup.isQuotientMap_mk (lattice basis).toAddSubgroup).continuous_iff.mpr hG.continuous
  refine ⟨⟨g, hg⟩, hG, ?_, ?_⟩
  · intro q
    obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective q
    change dist (G x) (F x) < ε
    refine (φ.dist_normed_convolution_le hF.aestronglyMeasurable (ε := ε / 2) ?_).trans_lt (half_lt_self hε)
    intro y hy
    have hπy := hπ.dist_le_mul y x
    rw [NNReal.coe_one, one_mul] at hπy
    exact (h₁ (hπy.trans_lt (hy.trans_le (min_le_left _ _)))).le
  · intro q
    obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective q
    rw [testDerivative_coe]
    change dist (fderiv ℝ G x) (D (π x)) < ε
    rw [hGDer]
    refine (φ.dist_normed_convolution_le (D.continuous.comp hπ.continuous).aestronglyMeasurable
      (ε := ε / 2) ?_).trans_lt (half_lt_self hε)
    intro y hy
    have hπy := hπ.dist_le_mul y x
    rw [NNReal.coe_one, one_mul] at hπy
    exact (h₂ (hπy.trans_lt (hy.trans_le (min_le_right _ _)))).le

end MinMax.FlatTorus
