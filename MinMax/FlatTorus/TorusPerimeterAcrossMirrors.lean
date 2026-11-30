import MinMax.FlatTorus.PlanarLinearMirrorPerimeter
import MinMax.FlatTorus.TorusLocalBoundaryFromPlanar
import MinMax.FlatTorus.TorusPlanarDensityCharts

/-!
# Torus perimeter from local bounds away from mirrors

Localize the periodic density by a compactly supported bump. Leibniz's
rule converts the local off-mirror bounds into global off-mirror bounds
for the localized density, whose finite planar boundary then descends.
-/

namespace MinMax.FlatTorus

open Filter Function MeasureTheory Metric Set Topology

variable {basis : LatticeBasis}

set_option maxHeartbeats 1100000 in
/-- Local test bounds away from finitely many affine lines in each covering
chart imply a global finite boundary for a bounded periodic torus density. -/
theorem exists_torusAreaDensityBoundary_of_local_cover_mirror_test_bounds
    (u : Lp ℝ 1 (latticeArea basis)) (f : Torus basis → ℝ)
    (hf : Measurable f) (hBound : ∀ q, ‖f q‖ ≤ 1) (hu : u =ᵐ[latticeArea basis] f)
    (hLocal : ∀ q : Torus basis, ∃ (x : Plane) (R B : ℝ) (n : ℕ)
      (ξ : Fin n → Plane →L[ℝ] ℝ) (a : Fin n → ℝ),
      (x : Torus basis) = q ∧ 0 < R ∧ (∀ i, ξ i ≠ 0) ∧
      ∀ ψ : Plane → ℝ, ContDiff ℝ 1 ψ → HasCompactSupport ψ →
        tsupport ψ ⊆ ball x R → (∀ y, |ψ y| ≤ 1) →
        VanishesNearSet ψ (⋃ i, {y | ξ i y = a i}) → ∀ v : Plane,
          |∫ y : Plane, f (y : Torus basis) * fderiv ℝ ψ y v| ≤ B * ‖v‖) :
    ∃ U : VectorMeasure (Torus basis) Plane, IsFiniteMeasure U.variation ∧
      ∀ ω : SmoothTorusOneForm basis, areaDensityBoundary ω.val ω.property u =
        vectorMeasureOneFormEval U ω.val := by
  apply exists_torusAreaDensityBoundary_of_local_planar_boundaries u
  intro q
  obtain ⟨x, R, B, n, ξ, a, hx, hR, hξ, hTests⟩ := hLocal q
  obtain ⟨r, χ, v, hr, _, hOut, hv, hCompact, hNorm, hAgree⟩ :=
    exists_planar_density_cutoff_chart f hf hBound x R hR
  let μ : Measure Plane := volume
  let F (y : Plane) := f (y : Torus basis)
  let χ₀ : Plane → ℝ := χ
  have hχ : ContDiff ℝ 1 χ₀ := χ.contDiff
  have hχC : HasCompactSupport χ₀ := χ.hasCompactSupport
  have hχSupport : tsupport χ₀ ⊆ ball x R := by
    rw [show tsupport χ₀ = closedBall x χ.rOut from χ.tsupport_eq]
    exact closedBall_subset_ball hOut
  have hF : Measurable F := hf.comp QuotientAddGroup.continuous_mk.measurable
  have hDχ : Integrable (fun y => ‖fderiv ℝ χ₀ y‖) μ :=
    (hχ.continuous_fderiv one_ne_zero).norm.integrable_of_hasCompactSupport (hχC.fderiv ℝ).norm
  let E := ∫ y, ‖fderiv ℝ χ₀ y‖ ∂μ
  have hAway : PlanarVariationBoundAway v (⋃ i, {y | ξ i y = a i}) (B + E) := by
    intro ψ hψ hψC hψNorm hψZero w
    let ζ := χ₀ * ψ
    have hζ : ContDiff ℝ 1 ζ := hχ.mul hψ
    have hζC : HasCompactSupport ζ := hχC.mul_right
    have hζSupport : tsupport ζ ⊆ ball x R :=
      (tsupport_mul_subset_left (f := χ₀) (g := ψ)).trans hχSupport
    have hζNorm (y : Plane) : |ζ y| ≤ 1 := by
      change |χ₀ y * ψ y| ≤ 1
      rw [abs_mul, abs_of_nonneg χ.nonneg]
      exact (mul_le_mul χ.le_one (hψNorm y) (abs_nonneg _) zero_le_one).trans_eq (mul_one 1)
    have hζZero : VanishesNearSet ζ (⋃ i, {y | ξ i y = a i}) := by
      intro y hy
      filter_upwards [hψZero y hy] with z hz
      change χ₀ z * ψ z = 0
      rw [hz, mul_zero]
    have hLeibniz (y : Plane) : fderiv ℝ ζ y w =
        χ₀ y * fderiv ℝ ψ y w + ψ y * fderiv ℝ χ₀ y w := by
      rw [show ζ = χ₀ * ψ from rfl,
        fderiv_mul (hχ.differentiable one_ne_zero y) (hψ.differentiable one_ne_zero y)]
      simp only [add_apply, smul_apply, smul_eq_mul]
    let d (y : Plane) := F y * ψ y * fderiv ℝ χ₀ y w
    have hdMeas : AEStronglyMeasurable d μ := (hF.aestronglyMeasurable.mul hψ.continuous.aestronglyMeasurable).mul
      (((hχ.continuous_fderiv one_ne_zero).clm_apply continuous_const).aestronglyMeasurable)
    have hdDom (y : Plane) : ‖d y‖ ≤ ‖fderiv ℝ χ₀ y‖ * ‖w‖ := by
      have hf₁ : ‖F y‖ ≤ 1 := hBound _
      have hp₁ : ‖ψ y‖ ≤ 1 := by simpa only [Real.norm_eq_abs] using hψNorm y
      simp only [d, norm_mul]
      calc
        _ ≤ 1 * 1 * (‖fderiv ℝ χ₀ y‖ * ‖w‖) := by
          gcongr
          exact (fderiv ℝ χ₀ y).le_opNorm w
        _ = _ := by ring
    have hdI : Integrable d μ := (hDχ.mul_const ‖w‖).mono' hdMeas (Eventually.of_forall hdDom)
    have hIntD : |∫ y, d y ∂μ| ≤ E * ‖w‖ := by
      rw [← Real.norm_eq_abs, ← integral_mul_const]
      exact (norm_integral_le_integral_norm d).trans (integral_mono_ae hdI.norm (hDχ.mul_const ‖w‖)
        (Eventually.of_forall hdDom))
    have hDV : Integrable (fun y => v y * fderiv ℝ ψ y w) μ := by
      have hCont : Continuous (fun y => fderiv ℝ ψ y w) :=
        (hψ.continuous_fderiv one_ne_zero).clm_apply continuous_const
      obtain ⟨C, hC⟩ := (hψC.fderiv_apply (𝕜 := ℝ) w).exists_bound_of_continuous hCont
      exact (L1.integrable_coeFn v).mul_bdd hCont.aestronglyMeasurable (Eventually.of_forall hC)
    have hSum : (∫ y, F y * fderiv ℝ ζ y w ∂μ) =
        (∫ y, v y * fderiv ℝ ψ y w ∂μ) + ∫ y, d y ∂μ := by
      rw [← integral_add hDV hdI]
      apply integral_congr_ae
      filter_upwards [hv] with y hy
      rw [hLeibniz, hy]
      change F y * (χ₀ y * fderiv ℝ ψ y w + ψ y * fderiv ℝ χ₀ y w) =
        χ₀ y * F y * fderiv ℝ ψ y w + F y * ψ y * fderiv ℝ χ₀ y w
      ring
    have hB := hTests ζ hζ hζC hζSupport hζNorm hζZero w
    change |∫ y, F y * fderiv ℝ ζ y w ∂μ| ≤ B * ‖w‖ at hB
    calc
      |∫ y, v y * fderiv ℝ ψ y w ∂μ| = |(∫ y, F y * fderiv ℝ ζ y w ∂μ) - ∫ y, d y ∂μ| := by
        rw [hSum, add_sub_cancel_right]
      _ ≤ B * ‖w‖ + E * ‖w‖ := (abs_sub _ _).trans (add_le_add hB hIntD)
      _ = (B + E) * ‖w‖ := (add_mul _ _ _).symm
  obtain ⟨W, hW, hBoundary⟩ := exists_planarDensityBoundary_of_finite_linearMirrors v ξ hξ a
    (add_nonneg (norm_nonneg _) χ.rOut_pos.le)
    (hNorm.mono fun y hy => by rwa [← Real.norm_eq_abs]) hCompact hAway
  let π (y : Plane) := (y : Torus basis)
  refine ⟨π '' ball x r, QuotientAddGroup.isOpenMap_coe _ isOpen_ball,
    ⟨x, mem_ball_self hr, hx⟩, v, W, ‖x‖ + χ.rOut, hW, hBoundary, hCompact, ?_⟩
  filter_upwards [hu, hAgree] with y h₁ h₂ hy
  exact h₁.trans (h₂ hy).symm

end MinMax.FlatTorus
