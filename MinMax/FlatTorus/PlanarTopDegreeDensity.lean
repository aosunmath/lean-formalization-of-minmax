import MinMax.FlatTorus.PlanarTopDegreeMass
import Mathlib.Analysis.Calculus.Rademacher
import Mathlib.Analysis.Normed.Lp.SmoothApprox
import Mathlib.Topology.MetricSpace.UniformConvergence
import Mathlib.Topology.UniformSpace.Ascoli

/-!
# Metric two-currents from boundedly supported planar densities

This module realizes the determinant integral of an integrable planar density
supported in a bounded measurable set as an independent `MetricTwoCurrent`.
The chosen control is the measure with density `|u|`, so its total mass is
exactly the `L¹` norm of `u`.
-/

namespace MinMax.MetricCurrent

open Filter FlatTorus Function MeasureTheory Metric Set Topology
open scoped ENNReal NNReal

/-- Multiplication by a Lipschitz coefficient preserves integrability when the
integrable factor is supported in a bounded measurable set. -/
theorem integrable_mul_lipschitzTest_of_support_subset_isBounded
    (u : Plane → ℝ) (hu : Integrable u) (V : Set Plane)
    (hVmeas : MeasurableSet V) (hV : Bornology.IsBounded V)
    (huV : support u ⊆ V) (f : LipschitzTest Plane) :
    Integrable (fun x => u x * f x) := by
  obtain ⟨C, hC⟩ := (f.lipschitzWith.isBounded_image hV).exists_norm_le
  let g : Plane → ℝ := V.indicator fun x => f x
  have hgMeas : AEStronglyMeasurable g :=
    f.lipschitzWith.continuous.aestronglyMeasurable.indicator hVmeas
  have hgBound : ∀ x, ‖g x‖ ≤ max C 0 := by
    intro x
    by_cases hx : x ∈ V
    · simp only [g, indicator_of_mem hx]
      exact (hC (f x) ⟨x, hx, rfl⟩).trans (le_max_left C 0)
    · rw [show g x = 0 by simp [g, hx], norm_zero]
      exact le_max_right C 0
  have hInt : Integrable (fun x => u x * g x) :=
    hu.mul_bdd hgMeas (Eventually.of_forall hgBound)
  refine hInt.congr (Eventually.of_forall fun x => ?_)
  by_cases hx : x ∈ V
  · simp [g, hx]
  · have hux : u x = 0 := by
      by_contra hne
      exact hx (huV hne)
    simp [g, hx, hux]

/-- The determinant of the two almost-everywhere derivatives of Lipschitz
planar tests is measurable. -/
theorem measurable_planeWedge_fderiv_lipschitzTest
    (π₁ π₂ : LipschitzTest Plane) :
    Measurable (fun x => planeWedge (fderiv ℝ π₁ x) (fderiv ℝ π₂ x)) := by
  rw [show (fun x => planeWedge (fderiv ℝ π₁ x) (fderiv ℝ π₂ x)) =
      fun x => fderiv ℝ π₁ x (coordinateVector 0) *
          fderiv ℝ π₂ x (coordinateVector 1) -
        fderiv ℝ π₁ x (coordinateVector 1) *
          fderiv ℝ π₂ x (coordinateVector 0) by
    funext x
    rfl]
  fun_prop

/-- The integrand defining the planar determinant action is integrable as
soon as the coefficient times the density is integrable. -/
theorem integrable_planeDensityCurrentAction_integrand
    (u : Plane → ℝ) (f π₁ π₂ : LipschitzTest Plane)
    (huf : Integrable (fun x => u x * f x)) :
    Integrable (fun x => u x * f x *
      planeWedge (fderiv ℝ π₁ x) (fderiv ℝ π₂ x)) := by
  apply huf.mul_bdd
  · exact (measurable_planeWedge_fderiv_lipschitzTest π₁ π₂).aestronglyMeasurable
  · exact Eventually.of_forall fun x =>
      (abs_planeWedge_le _ _).trans (mul_le_mul
        (norm_fderiv_le_of_lipschitz ℝ π₁.lipschitzWith)
        (norm_fderiv_le_of_lipschitz ℝ π₂.lipschitzWith)
        (norm_nonneg _) (by positivity))

/-- The planar determinant action is additive in its coefficient for a
boundedly supported integrable density. -/
theorem planeDensityCurrentAction_add_coefficient
    (u : Plane → ℝ) (hu : Integrable u) (V : Set Plane)
    (hVmeas : MeasurableSet V) (hV : Bornology.IsBounded V)
    (huV : support u ⊆ V) (f g π₁ π₂ : LipschitzTest Plane) :
    planeDensityCurrentAction u (f.add g) π₁ π₂ =
      planeDensityCurrentAction u f π₁ π₂ +
        planeDensityCurrentAction u g π₁ π₂ := by
  have hfInt := integrable_planeDensityCurrentAction_integrand u f π₁ π₂
    (integrable_mul_lipschitzTest_of_support_subset_isBounded u hu V hVmeas hV huV f)
  have hgInt := integrable_planeDensityCurrentAction_integrand u g π₁ π₂
    (integrable_mul_lipschitzTest_of_support_subset_isBounded u hu V hVmeas hV huV g)
  simp only [planeDensityCurrentAction]
  rw [← integral_add hfInt hgInt]
  apply integral_congr_ae
  filter_upwards [] with x
  simp only [LipschitzTest.coe_add]
  ring

/-- The planar determinant action is homogeneous in its coefficient for a
boundedly supported integrable density. -/
theorem planeDensityCurrentAction_smul_coefficient
    (u : Plane → ℝ) (f π₁ π₂ : LipschitzTest Plane) (c : ℝ) :
    planeDensityCurrentAction u (f.smul c) π₁ π₂ =
      c * planeDensityCurrentAction u f π₁ π₂ := by
  simp only [planeDensityCurrentAction]
  rw [← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [] with x
  simp only [LipschitzTest.coe_smul]
  ring

/-- The planar top-degree action also vanishes if its second coordinate is
constant near the nonzero coefficient set. -/
theorem planeDensityCurrentAction_eq_zero_of_locally_constant_second
    (u : Plane → ℝ) (f π₁ π₂ : LipschitzTest Plane) {U : Set Plane}
    (hU : IsOpen U) (c : ℝ) (hπ : ∀ x ∈ U, π₂ x = c)
    (hf : ∀ x, f x ≠ 0 → x ∈ U) :
    planeDensityCurrentAction u f π₁ π₂ = 0 := by
  apply integral_eq_zero_of_ae
  filter_upwards [] with x
  by_cases hfx : f x = 0
  · simp [hfx]
  · have hConst : π₂ =ᶠ[𝓝 x] fun _ => c :=
      (hU.eventually_mem (hf x hfx)).mono fun y hy => hπ y hy
    have hD : fderiv ℝ π₂ x = 0 := hConst.fderiv_eq.trans (fderiv_const_apply c)
    simp [hD, planeWedge]

/-- The planar determinant action is additive in its first coordinate. -/
theorem planeDensityCurrentAction_add_first
    (u : Plane → ℝ) (hu : Integrable u) (V : Set Plane)
    (hVmeas : MeasurableSet V) (hV : Bornology.IsBounded V)
    (huV : support u ⊆ V) (f π₁ ρ₁ π₂ : LipschitzTest Plane) :
    planeDensityCurrentAction u f (π₁.add ρ₁) π₂ =
      planeDensityCurrentAction u f π₁ π₂ +
        planeDensityCurrentAction u f ρ₁ π₂ := by
  have huf := integrable_mul_lipschitzTest_of_support_subset_isBounded
    u hu V hVmeas hV huV f
  have hπInt := integrable_planeDensityCurrentAction_integrand u f π₁ π₂ huf
  have hρInt := integrable_planeDensityCurrentAction_integrand u f ρ₁ π₂ huf
  have hDeriv : ∀ᵐ x ∂(volume : Measure Plane),
      fderiv ℝ (π₁.add ρ₁) x = fderiv ℝ π₁ x + fderiv ℝ ρ₁ x := by
    filter_upwards [π₁.lipschitzWith.ae_differentiableAt,
      ρ₁.lipschitzWith.ae_differentiableAt] with x hπ hρ
    exact fderiv_fun_add hπ hρ
  simp only [planeDensityCurrentAction]
  rw [← integral_add hπInt hρInt]
  apply integral_congr_ae
  filter_upwards [hDeriv] with x hx
  rw [hx]
  simp only [planeWedge, add_apply]
  ring

/-- The planar determinant action is additive in its second coordinate. -/
theorem planeDensityCurrentAction_add_second
    (u : Plane → ℝ) (hu : Integrable u) (V : Set Plane)
    (hVmeas : MeasurableSet V) (hV : Bornology.IsBounded V)
    (huV : support u ⊆ V) (f π₁ π₂ ρ₂ : LipschitzTest Plane) :
    planeDensityCurrentAction u f π₁ (π₂.add ρ₂) =
      planeDensityCurrentAction u f π₁ π₂ +
        planeDensityCurrentAction u f π₁ ρ₂ := by
  have huf := integrable_mul_lipschitzTest_of_support_subset_isBounded
    u hu V hVmeas hV huV f
  have hπInt := integrable_planeDensityCurrentAction_integrand u f π₁ π₂ huf
  have hρInt := integrable_planeDensityCurrentAction_integrand u f π₁ ρ₂ huf
  have hDeriv : ∀ᵐ x ∂(volume : Measure Plane),
      fderiv ℝ (π₂.add ρ₂) x = fderiv ℝ π₂ x + fderiv ℝ ρ₂ x := by
    filter_upwards [π₂.lipschitzWith.ae_differentiableAt,
      ρ₂.lipschitzWith.ae_differentiableAt] with x hπ hρ
    exact fderiv_fun_add hπ hρ
  simp only [planeDensityCurrentAction]
  rw [← integral_add hπInt hρInt]
  apply integral_congr_ae
  filter_upwards [hDeriv] with x hx
  rw [hx]
  simp only [planeWedge, add_apply]
  ring

/-- The planar determinant action is homogeneous in its first coordinate. -/
theorem planeDensityCurrentAction_smul_first
    (u : Plane → ℝ) (f π₁ π₂ : LipschitzTest Plane) (c : ℝ) :
    planeDensityCurrentAction u f (π₁.smul c) π₂ =
      c * planeDensityCurrentAction u f π₁ π₂ := by
  have hDeriv (x : Plane) :
      fderiv ℝ (π₁.smul c) x = c • fderiv ℝ π₁ x := by
    change fderiv ℝ (c • (π₁ : Plane → ℝ)) x = c • fderiv ℝ π₁ x
    exact congr_fun (fderiv_const_smul_field c) x
  simp only [planeDensityCurrentAction, ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [] with x
  rw [hDeriv]
  simp only [planeWedge, smul_apply, smul_eq_mul]
  ring

/-- The planar determinant action is homogeneous in its second coordinate. -/
theorem planeDensityCurrentAction_smul_second
    (u : Plane → ℝ) (f π₁ π₂ : LipschitzTest Plane) (c : ℝ) :
    planeDensityCurrentAction u f π₁ (π₂.smul c) =
      c * planeDensityCurrentAction u f π₁ π₂ := by
  have hDeriv (x : Plane) :
      fderiv ℝ (π₂.smul c) x = c • fderiv ℝ π₂ x := by
    change fderiv ℝ (c • (π₂ : Plane → ℝ)) x = c • fderiv ℝ π₂ x
    exact congr_fun (fderiv_const_smul_field c) x
  simp only [planeDensityCurrentAction, ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [] with x
  rw [hDeriv]
  simp only [planeWedge, smul_apply, smul_eq_mul]
  ring

/-- Pointwise convergence of a uniformly Lipschitz family is uniform on each
compact set.  This is the compact equicontinuity input in the continuity
axiom for the density current. -/
theorem tendstoUniformlyOn_of_lipschitzTest
    (K : Set Plane) (hK : IsCompact K)
    (π : ℕ → LipschitzTest Plane) (πlim : LipschitzTest Plane) (L : ℝ≥0)
    (hL : ∀ n, (π n).lipschitzConstant ≤ L)
    (hπ : ∀ x, Tendsto (fun n => π n x) atTop (𝓝 (πlim x))) :
    TendstoUniformlyOn (fun n x => π n x) πlim atTop K := by
  let F : ℕ → K → ℝ := fun n x => π n x
  let flim : K → ℝ := fun x => πlim x
  let : CompactSpace K := isCompact_iff_compactSpace.mp hK
  have hFLip : ∀ n, LipschitzWith L (F n) := by
    intro n
    have hn : LipschitzWith L (π n) := by
      intro x y
      exact ((π n).lipschitzWith x y).trans (by
        gcongr
        exact hL n)
    change LipschitzWith L ((π n : Plane → ℝ) ∘ ((↑) : K → Plane))
    simpa only [mul_one] using hn.comp (LipschitzWith.subtype_val K)
  have hEq : Equicontinuous F :=
    (LipschitzWith.uniformEquicontinuous F L hFLip).equicontinuous
  have hPoint : Tendsto F atTop (𝓝 flim) := by
    rw [tendsto_pi_nhds]
    intro x
    exact hπ x
  have hUniform : TendstoUniformly F flim atTop := by
    have hUF : Tendsto (fun n => UniformFun.ofFun (F n)) atTop
        (𝓝 (UniformFun.ofFun flim)) :=
      (hEq.tendsto_uniformFun_iff_pi atTop flim).2 hPoint
    simpa [Function.comp_def] using
      (UniformFun.tendsto_iff_tendstoUniformly.mp hUF)
  rw [tendstoUniformlyOn_iff_tendstoUniformly_comp_coe]
  exact hUniform

/-- A smooth compactly supported coefficient gives simultaneous coordinate
continuity.  Integration by parts turns the moving first derivative into a
pointwise coordinate difference, while the moving second derivative remains
uniformly bounded by its Lipschitz constant. -/
theorem tendsto_integral_mul_planeWedge_fderiv_simultaneous_of_pointwise
    (ρ : Plane → ℝ) (π₁ π₂ : ℕ → LipschitzTest Plane)
    (π₁lim π₂lim : LipschitzTest Plane) (K₁ K₂ : ℝ≥0)
    (hρ : ContDiff ℝ 1 ρ) (hρSupp : HasCompactSupport ρ)
    (hK₁ : ∀ n, (π₁ n).lipschitzConstant ≤ K₁)
    (hK₂ : ∀ n, (π₂ n).lipschitzConstant ≤ K₂)
    (hπ₁ : ∀ x, Tendsto (fun n => π₁ n x) atTop (𝓝 (π₁lim x)))
    (hπ₂ : ∀ x, Tendsto (fun n => π₂ n x) atTop (𝓝 (π₂lim x))) :
    Tendsto
      (fun n => ∫ x, ρ x *
        planeWedge (fderiv ℝ (π₁ n) x) (fderiv ℝ (π₂ n) x)) atTop
      (𝓝 (∫ x, ρ x *
        planeWedge (fderiv ℝ π₁lim x) (fderiv ℝ π₂lim x))) := by
  let B : Plane → ℝ := fun x =>
    (|π₁lim x| + (|π₁lim 0| + 1 + (K₁ : ℝ) * dist x 0)) *
      ‖fderiv ℝ ρ x‖ * K₂
  have hNearZero : ∀ᶠ n in atTop, π₁ n 0 ∈ ball (π₁lim 0) 1 :=
    (hπ₁ 0).eventually (ball_mem_nhds _ zero_lt_one)
  have hMeasWedge (n : ℕ) : AEStronglyMeasurable
      (fun x => planeWedge (fderiv ℝ ρ x) (fderiv ℝ (π₂ n) x)) := by
    rw [show (fun x => planeWedge (fderiv ℝ ρ x) (fderiv ℝ (π₂ n) x)) =
        fun x => fderiv ℝ ρ x (coordinateVector 0) *
            fderiv ℝ (π₂ n) x (coordinateVector 1) -
          fderiv ℝ ρ x (coordinateVector 1) *
            fderiv ℝ (π₂ n) x (coordinateVector 0) by
      funext x
      rfl]
    fun_prop
  have hBInt : Integrable B := by
    exact (((((π₁lim.lipschitzWith.continuous.abs.add
      (((continuous_const.abs.add continuous_const).add
        (continuous_const.mul (continuous_id.dist continuous_const))))).mul
          (hρ.continuous_fderiv one_ne_zero).norm).mul
            continuous_const))).integrable_of_hasCompactSupport
              ((((hρSupp.fderiv ℝ).norm.mul_left).mul_right))
  have hRemainder : Tendsto
      (fun n => ∫ x, (π₁ n x - π₁lim x) *
        planeWedge (fderiv ℝ ρ x) (fderiv ℝ (π₂ n) x)) atTop (𝓝 0) := by
    rw [show (0 : ℝ) = ∫ _ : Plane, (0 : ℝ) by simp]
    apply tendsto_integral_filter_of_dominated_convergence B
    · exact Eventually.of_forall fun n =>
        ((π₁ n).lipschitzWith.continuous.sub
          π₁lim.lipschitzWith.continuous).aestronglyMeasurable.mul (hMeasWedge n)
    · filter_upwards [hNearZero] with n hn
      filter_upwards [] with x
      have hAtZero : |π₁ n 0| ≤ |π₁lim 0| + 1 := by
        have hTri : |π₁ n 0| ≤ |π₁lim 0| + |π₁ n 0 - π₁lim 0| := by
          exact (congrArg abs (show π₁ n 0 = π₁lim 0 +
            (π₁ n 0 - π₁lim 0) by ring)).trans_le
              (abs_add_le (π₁lim 0) (π₁ n 0 - π₁lim 0))
        have hDist : |π₁ n 0 - π₁lim 0| < 1 := by
          simpa only [mem_ball, Real.dist_eq] using hn
        linarith
      have hLip : dist (π₁ n x) (π₁ n 0) ≤ (K₁ : ℝ) * dist x 0 :=
        ((π₁ n).lipschitzWith.dist_le_mul x 0).trans
          (mul_le_mul_of_nonneg_right (by exact_mod_cast hK₁ n) (dist_nonneg))
      have hVal : |π₁ n x| ≤ |π₁lim 0| + 1 + (K₁ : ℝ) * dist x 0 := by
        have hTri : |π₁ n x| ≤ |π₁ n 0| + dist (π₁ n x) (π₁ n 0) := by
          rw [Real.dist_eq]
          exact (congrArg abs (show π₁ n x = π₁ n 0 +
            (π₁ n x - π₁ n 0) by ring)).trans_le
              (abs_add_le (π₁ n 0) (π₁ n x - π₁ n 0))
        linarith
      rw [Real.norm_eq_abs, abs_mul]
      calc
        _ ≤ (|π₁lim x| + |π₁ n x|) *
            (‖fderiv ℝ ρ x‖ * K₂) := by
          apply mul_le_mul
          · simpa only [abs_sub_comm] using abs_sub (π₁lim x) (π₁ n x)
          · exact (abs_planeWedge_le _ _).trans
              (mul_le_mul_of_nonneg_left
                ((norm_fderiv_le_of_lipschitz ℝ (π₂ n).lipschitzWith).trans
                  (by exact_mod_cast hK₂ n)) (norm_nonneg _))
          · exact abs_nonneg _
          · positivity
        _ ≤ (|π₁lim x| + (|π₁lim 0| + 1 + (K₁ : ℝ) * dist x 0)) *
            (‖fderiv ℝ ρ x‖ * K₂) :=
          mul_le_mul_of_nonneg_right (by
            have hx := add_le_add_left hVal |π₁lim x|
            linarith)
            (mul_nonneg (norm_nonneg _) (by positivity))
        _ = B x := by simp only [B]; ring
    · exact hBInt
    · filter_upwards [] with x
      have hZero : Tendsto (fun n => π₁ n x - π₁lim x) atTop (𝓝 0) := by
        simpa using (hπ₁ x).sub_const (π₁lim x)
      apply hZero.zero_mul_isBoundedUnder_le
      apply isBoundedUnder_of_eventually_le
      exact Eventually.of_forall fun n =>
        (abs_planeWedge_le _ _).trans
          (mul_le_mul_of_nonneg_left
            ((norm_fderiv_le_of_lipschitz ℝ (π₂ n).lipschitzWith).trans
              (by exact_mod_cast hK₂ n)) (norm_nonneg _))
  have hFixedFirst : Tendsto
      (fun n => ∫ x, ρ x *
        planeWedge (fderiv ℝ π₁lim x) (fderiv ℝ (π₂ n) x)) atTop
      (𝓝 (∫ x, ρ x *
        planeWedge (fderiv ℝ π₁lim x) (fderiv ℝ π₂lim x))) := by
    have hAnti (a b : LipschitzTest Plane) :
        (∫ x, ρ x * planeWedge (fderiv ℝ a x) (fderiv ℝ b x)) =
          -∫ x, ρ x * planeWedge (fderiv ℝ b x) (fderiv ℝ a x) := by
      rw [← integral_neg]
      apply integral_congr_ae
      filter_upwards [] with x
      simp only [planeWedge]
      ring
    have hSwap := tendsto_integral_mul_planeWedge_fderiv_first_of_pointwise
      ρ π₂ π₂lim π₁lim K₂ hρ hρSupp hK₂ hπ₂
    rw [hAnti π₁lim π₂lim]
    exact hSwap.neg.congr' (Eventually.of_forall fun n => (hAnti π₁lim (π₂ n)).symm)
  have hEq (n : ℕ) :
      (∫ x, ρ x * planeWedge (fderiv ℝ (π₁ n) x) (fderiv ℝ (π₂ n) x)) =
        (∫ x, ρ x * planeWedge (fderiv ℝ π₁lim x) (fderiv ℝ (π₂ n) x)) -
          ∫ x, (π₁ n x - π₁lim x) *
            planeWedge (fderiv ℝ ρ x) (fderiv ℝ (π₂ n) x) := by
    rw [integral_mul_planeWedge_fderiv_eq_neg_of_lipschitz
        ρ (π₁ n) (π₂ n) hρ hρSupp,
      integral_mul_planeWedge_fderiv_eq_neg_of_lipschitz
        ρ π₁lim (π₂ n) hρ hρSupp]
    have hIntegrable (a b : LipschitzTest Plane) : Integrable (fun x => a x *
        planeWedge (fderiv ℝ ρ x) (fderiv ℝ b x)) := by
      have hDom : Integrable (fun x => |a x| * ‖fderiv ℝ ρ x‖ *
          b.lipschitzConstant) :=
        ((a.lipschitzWith.continuous.abs.mul
          (hρ.continuous_fderiv one_ne_zero).norm).mul
            continuous_const).integrable_of_hasCompactSupport
              (((hρSupp.fderiv ℝ).norm.mul_left).mul_right)
      apply hDom.mono'
      · apply a.lipschitzWith.continuous.aestronglyMeasurable.mul
        rw [show (fun x => planeWedge (fderiv ℝ ρ x) (fderiv ℝ b x)) =
            fun x => fderiv ℝ ρ x (coordinateVector 0) *
                fderiv ℝ b x (coordinateVector 1) -
              fderiv ℝ ρ x (coordinateVector 1) *
                fderiv ℝ b x (coordinateVector 0) by
          funext x
          rfl]
        fun_prop
      · filter_upwards [] with x
        rw [Real.norm_eq_abs, abs_mul]
        calc
          _ ≤ |a x| * (‖fderiv ℝ ρ x‖ * b.lipschitzConstant) :=
            mul_le_mul_of_nonneg_left
              ((abs_planeWedge_le _ _).trans
                (mul_le_mul_of_nonneg_left
                  (norm_fderiv_le_of_lipschitz ℝ b.lipschitzWith) (norm_nonneg _)))
              (abs_nonneg _)
          _ = _ := by ring
    have hIntN : Integrable (fun x => π₁ n x *
        planeWedge (fderiv ℝ ρ x) (fderiv ℝ (π₂ n) x)) :=
      hIntegrable (π₁ n) (π₂ n)
    have hIntLim : Integrable (fun x => π₁lim x *
        planeWedge (fderiv ℝ ρ x) (fderiv ℝ (π₂ n) x)) :=
      hIntegrable π₁lim (π₂ n)
    have hRemEq :
        (∫ x, (π₁ n x - π₁lim x) *
          planeWedge (fderiv ℝ ρ x) (fderiv ℝ (π₂ n) x)) =
          (∫ x, π₁ n x * planeWedge (fderiv ℝ ρ x) (fderiv ℝ (π₂ n) x)) -
            ∫ x, π₁lim x * planeWedge (fderiv ℝ ρ x) (fderiv ℝ (π₂ n) x) := by
      rw [← integral_sub hIntN hIntLim]
      apply integral_congr_ae
      filter_upwards [] with x
      ring
    rw [hRemEq]
    ring
  simpa using (hFixedFirst.sub hRemainder).congr'
    (Eventually.of_forall fun n => (hEq n).symm)

private theorem exists_smooth_hasCompactSupport_integral_norm_sub_le
    (ρ : Plane → ℝ) (hρ : Integrable ρ) {ε : ℝ} (hε : 0 < ε) :
    ∃ g : Plane → ℝ, HasCompactSupport g ∧
      ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) g ∧
      (∫ x, ‖ρ x - g x‖) ≤ ε := by
  obtain ⟨g, hgSupp, hgSmooth, hgNear⟩ :=
    (memLp_one_iff_integrable.mpr hρ).exist_eLpNorm_sub_le
      ENNReal.one_ne_top le_rfl hε
  have hgInt : Integrable g :=
    hgSmooth.continuous.integrable_of_hasCompactSupport hgSupp
  have hDiff : Integrable (ρ - g) := hρ.sub hgInt
  refine ⟨g, hgSupp, hgSmooth, ?_⟩
  change (∫ x, ‖(ρ - g) x‖) ≤ ε
  rw [← ENNReal.ofReal_le_ofReal_iff hε.le,
    ofReal_integral_norm_eq_lintegral_enorm hDiff,
    ← eLpNorm_one_eq_lintegral_enorm hDiff.aestronglyMeasurable]
  exact hgNear

private theorem abs_integral_mul_planeWedge_fderiv_sub_le
    (ρ σ : Plane → ℝ) (hρ : Integrable ρ) (hσ : Integrable σ)
    (π₁ π₂ : LipschitzTest Plane) :
    |(∫ x, ρ x * planeWedge (fderiv ℝ π₁ x) (fderiv ℝ π₂ x)) -
        ∫ x, σ x * planeWedge (fderiv ℝ π₁ x) (fderiv ℝ π₂ x)| ≤
      (π₁.lipschitzConstant : ℝ) * π₂.lipschitzConstant *
        ∫ x, ‖ρ x - σ x‖ := by
  have hρInt : Integrable (fun x => ρ x *
      planeWedge (fderiv ℝ π₁ x) (fderiv ℝ π₂ x)) := by
    simpa using integrable_planeDensityCurrentAction_integrand ρ
      (LipschitzTest.const 1) π₁ π₂ (by simpa using hρ)
  have hσInt : Integrable (fun x => σ x *
      planeWedge (fderiv ℝ π₁ x) (fderiv ℝ π₂ x)) := by
    simpa using integrable_planeDensityCurrentAction_integrand σ
      (LipschitzTest.const 1) π₁ π₂ (by simpa using hσ)
  rw [← integral_sub hρInt hσInt]
  have hIntegralEq :
      (∫ x, ρ x * planeWedge (fderiv ℝ π₁ x) (fderiv ℝ π₂ x) -
        σ x * planeWedge (fderiv ℝ π₁ x) (fderiv ℝ π₂ x)) =
      ∫ x, (ρ - σ) x * planeWedge (fderiv ℝ π₁ x) (fderiv ℝ π₂ x) := by
    apply integral_congr_ae
    filter_upwards [] with x
    simp only [Pi.sub_apply]
    ring
  rw [hIntegralEq]
  have hCoeffInt : Integrable (fun x => (ρ - σ) x *
      (LipschitzTest.const (X := Plane) 1) x) := by
    exact (hρ.sub hσ).congr (Eventually.of_forall fun x => by
      simp only [Pi.sub_apply, LipschitzTest.coe_const, mul_one])
  have hAction := abs_planeDensityCurrentAction_le (ρ - σ)
    (LipschitzTest.const 1) π₁ π₂ hCoeffInt
  simpa only [planeDensityCurrentAction, LipschitzTest.coe_const, Pi.one_apply,
    mul_one, Pi.sub_apply, Real.norm_eq_abs] using hAction

/-- The determinant pairing is simultaneously continuous for every integrable
coefficient.  Smooth compactly supported coefficients are dense in `L¹`, and
the determinant mass estimate makes the smooth result uniform in both moving
coordinate tests. -/
theorem tendsto_integral_mul_planeWedge_fderiv_of_integrable
    (ρ : Plane → ℝ) (hρ : Integrable ρ)
    (π₁ π₂ : ℕ → LipschitzTest Plane) (π₁lim π₂lim : LipschitzTest Plane)
    (K₁ K₂ : ℝ≥0)
    (hK₁ : ∀ n, (π₁ n).lipschitzConstant ≤ K₁)
    (hK₂ : ∀ n, (π₂ n).lipschitzConstant ≤ K₂)
    (hπ₁ : ∀ x, Tendsto (fun n => π₁ n x) atTop (𝓝 (π₁lim x)))
    (hπ₂ : ∀ x, Tendsto (fun n => π₂ n x) atTop (𝓝 (π₂lim x))) :
    Tendsto
      (fun n => ∫ x, ρ x *
        planeWedge (fderiv ℝ (π₁ n) x) (fderiv ℝ (π₂ n) x)) atTop
      (𝓝 (∫ x, ρ x *
        planeWedge (fderiv ℝ π₁lim x) (fderiv ℝ π₂lim x))) := by
  apply Metric.tendsto_atTop.mpr
  intro ε hε
  let C := max ((K₁ : ℝ) * K₂)
    ((π₁lim.lipschitzConstant : ℝ) * π₂lim.lipschitzConstant)
  let δ := ε / (3 * (C + 1))
  have hC : 0 ≤ C := by
    dsimp [C]
    positivity
  have hδ : 0 < δ := by dsimp [δ]; positivity
  obtain ⟨g, hgSupp, hgSmooth, hgNear⟩ :=
    exists_smooth_hasCompactSupport_integral_norm_sub_le ρ hρ hδ
  have hgInt : Integrable g :=
    hgSmooth.continuous.integrable_of_hasCompactSupport hgSupp
  have hSmooth :=
    tendsto_integral_mul_planeWedge_fderiv_simultaneous_of_pointwise
      g π₁ π₂ π₁lim π₂lim K₁ K₂ (hgSmooth.of_le (by simp)) hgSupp
        hK₁ hK₂ hπ₁ hπ₂
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hSmooth (ε / 3) (by positivity)
  have hδBound : C * δ ≤ ε / 3 := by
    dsimp [δ]
    rw [← mul_div_assoc, div_le_iff₀ (by positivity : 0 < 3 * (C + 1))]
    nlinarith
  have hBound (a b : LipschitzTest Plane)
      (hab : (a.lipschitzConstant : ℝ) * b.lipschitzConstant ≤ C) :
      dist (∫ x, ρ x * planeWedge (fderiv ℝ a x) (fderiv ℝ b x))
        (∫ x, g x * planeWedge (fderiv ℝ a x) (fderiv ℝ b x)) ≤ ε / 3 := by
    rw [Real.dist_eq]
    exact (abs_integral_mul_planeWedge_fderiv_sub_le ρ g hρ hgInt a b).trans
      ((mul_le_mul_of_nonneg_right hab (integral_nonneg fun _ => norm_nonneg _)).trans
        ((mul_le_mul_of_nonneg_left hgNear hC).trans hδBound))
  refine ⟨N, fun n hn => ?_⟩
  have hSeqProd :
      ((π₁ n).lipschitzConstant : ℝ) * (π₂ n).lipschitzConstant ≤ C := by
    have h₁ : ((π₁ n).lipschitzConstant : ℝ) ≤ K₁ := by exact_mod_cast hK₁ n
    have h₂ : ((π₂ n).lipschitzConstant : ℝ) ≤ K₂ := by exact_mod_cast hK₂ n
    exact (mul_le_mul h₁ h₂ (by positivity) (by positivity)).trans (le_max_left _ _)
  have hLimProd :
      (π₁lim.lipschitzConstant : ℝ) * π₂lim.lipschitzConstant ≤ C :=
    le_max_right _ _
  have hFirst := hBound (π₁ n) (π₂ n) hSeqProd
  have hLast := (dist_comm _ _).le.trans (hBound π₁lim π₂lim hLimProd)
  calc
    _ ≤ dist (∫ x, ρ x * planeWedge (fderiv ℝ (π₁ n) x) (fderiv ℝ (π₂ n) x))
          (∫ x, g x * planeWedge (fderiv ℝ (π₁ n) x) (fderiv ℝ (π₂ n) x)) +
        dist (∫ x, g x * planeWedge (fderiv ℝ (π₁ n) x) (fderiv ℝ (π₂ n) x))
          (∫ x, ρ x * planeWedge (fderiv ℝ π₁lim x) (fderiv ℝ π₂lim x)) :=
      dist_triangle _ _ _
    _ ≤ dist (∫ x, ρ x * planeWedge (fderiv ℝ (π₁ n) x) (fderiv ℝ (π₂ n) x))
          (∫ x, g x * planeWedge (fderiv ℝ (π₁ n) x) (fderiv ℝ (π₂ n) x)) +
        (dist (∫ x, g x * planeWedge (fderiv ℝ (π₁ n) x) (fderiv ℝ (π₂ n) x))
            (∫ x, g x * planeWedge (fderiv ℝ π₁lim x) (fderiv ℝ π₂lim x)) +
          dist (∫ x, g x * planeWedge (fderiv ℝ π₁lim x) (fderiv ℝ π₂lim x))
            (∫ x, ρ x * planeWedge (fderiv ℝ π₁lim x) (fderiv ℝ π₂lim x))) :=
      add_le_add (le_refl _) (dist_triangle _ _ _)
    _ < ε := by linarith [hN n hn]

/-- The canonical control measure for a signed planar density is `|u| dx`. -/
noncomputable def planarDensityControl (u : Plane → ℝ) (hu : Integrable u) :
    FiniteMeasure Plane :=
  ⟨(volume : Measure Plane).withDensity (fun x => ENNReal.ofReal |u x|),
    isFiniteMeasure_withDensity_ofReal hu.abs.2⟩

/-- Integration against the chosen control is weighted integration against
the absolute density. -/
theorem integral_planarDensityControl (u : Plane → ℝ) (hu : Integrable u)
    (g : Plane → ℝ) :
    (∫ x, g x ∂(planarDensityControl u hu : Measure Plane)) =
      ∫ x, |u x| * g x := by
  simp only [planarDensityControl, FiniteMeasure.toMeasure_mk]
  rw [integral_withDensity_eq_integral_toReal_smul₀
    hu.abs.aemeasurable.ennreal_ofReal
    (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top) g]
  simp only [ENNReal.toReal_ofReal (abs_nonneg _), smul_eq_mul]

/-- The total mass of the canonical control is exactly the `L¹` norm of the
density. -/
theorem planarDensityControl_real_univ (u : Plane → ℝ) (hu : Integrable u) :
    (planarDensityControl u hu : Measure Plane).real univ = ∫ x, |u x| := by
  have h := integral_planarDensityControl u hu (fun _ => (1 : ℝ))
  simpa only [integral_const, smul_eq_mul, mul_one] using h

/-- The determinant integral of a boundedly supported integrable planar
density, bundled as an intrinsic metric two-current. -/
noncomputable def planarDensityMetricTwoCurrent
    (u : Plane → ℝ) (hu : Integrable u) (V : Set Plane)
    (hVmeas : MeasurableSet V) (hV : Bornology.IsBounded V)
    (huV : support u ⊆ V) : MetricTwoCurrent Plane where
  action := planeDensityCurrentAction u
  control := planarDensityControl u hu
  add_coefficient := planeDensityCurrentAction_add_coefficient u hu V hVmeas hV huV
  smul_coefficient c f π₁ π₂ :=
    planeDensityCurrentAction_smul_coefficient u f π₁ π₂ c
  add_first := planeDensityCurrentAction_add_first u hu V hVmeas hV huV
  smul_first c f π₁ π₂ := planeDensityCurrentAction_smul_first u f π₁ π₂ c
  add_second := planeDensityCurrentAction_add_second u hu V hVmeas hV huV
  smul_second c f π₁ π₂ := planeDensityCurrentAction_smul_second u f π₁ π₂ c
  locality_first f π₁ π₂ c U hU hπ hf :=
    planeDensityCurrentAction_eq_zero_of_locally_constant u f π₁ π₂ hU c hπ hf
  locality_second f π₁ π₂ c U hU hπ hf :=
    planeDensityCurrentAction_eq_zero_of_locally_constant_second u f π₁ π₂ hU c hπ hf
  coordinate_continuous f π₁ π₂ π₁lim π₂lim K₁ K₂ hK₁ hK₂ hπ₁ hπ₂ := by
    have huf := integrable_mul_lipschitzTest_of_support_subset_isBounded
      u hu V hVmeas hV huV f
    simpa only [planeDensityCurrentAction, mul_assoc] using
      tendsto_integral_mul_planeWedge_fderiv_of_integrable
        (fun x => u x * f x) huf π₁ π₂ π₁lim π₂lim K₁ K₂
          hK₁ hK₂ hπ₁ hπ₂
  mass_le f π₁ π₂ hf := by
    have huf := integrable_mul_lipschitzTest_of_support_subset_isBounded
      u hu V hVmeas hV huV f
    have hBound := abs_planeDensityCurrentAction_le u f π₁ π₂ huf
    rw [integral_planarDensityControl]
    simpa only [abs_mul] using hBound

/-- The selected control of the bundled current has exactly the density's
`L¹` mass. -/
theorem planarDensityMetricTwoCurrent_control_real_univ
    (u : Plane → ℝ) (hu : Integrable u) (V : Set Plane)
    (hVmeas : MeasurableSet V) (hV : Bornology.IsBounded V)
    (huV : support u ⊆ V) :
    ((planarDensityMetricTwoCurrent u hu V hVmeas hV huV).control :
      Measure Plane).real univ = ∫ x, |u x| := by
  exact planarDensityControl_real_univ u hu

/-- Evaluation of the planar density current on the oriented identity chart. -/
theorem planarDensityMetricTwoCurrent_identity_action
    (u : Plane → ℝ) (hu : Integrable u) (V : Set Plane)
    (hVmeas : MeasurableSet V) (hV : Bornology.IsBounded V)
    (huV : support u ⊆ V) (f : LipschitzTest Plane) :
    (planarDensityMetricTwoCurrent u hu V hVmeas hV huV).action f
        (planeCoordinate 0) (planeCoordinate 1) = ∫ x, u x * f x := by
  simp only [planarDensityMetricTwoCurrent, planeDensityCurrentAction]
  apply integral_congr_ae
  filter_upwards [] with x
  rw [planeWedge_fderiv_identity_coordinates]
  ring

/-- An almost-everywhere integer-valued density equips the canonical current
with the independently defined integral identity-chart certificate. -/
noncomputable def planarDensityIntegralIdentityChart
    (u : Plane → ℝ) (hu : Integrable u) (V : Set Plane)
    (hVmeas : MeasurableSet V) (hV : Bornology.IsBounded V)
    (huV : support u ⊆ V)
    (huInt : ∀ᵐ x ∂(volume : Measure Plane), ∃ z : ℤ, u x = z) :
    IntegralPlanarIdentityChart
      (planarDensityMetricTwoCurrent u hu V hVmeas hV huV) where
  multiplicity := u
  integrable_multiplicity := hu
  integer_valued := huInt
  identity_action f _hf _huf :=
    planarDensityMetricTwoCurrent_identity_action u hu V hVmeas hV huV f

end MinMax.MetricCurrent
