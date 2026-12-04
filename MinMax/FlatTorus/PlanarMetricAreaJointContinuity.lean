import MinMax.FlatTorus.PlanarMetricAreaCoordinateLimits

/-! # Joint coordinate continuity for planar area actions -/

namespace MinMax.MetricCurrent

open Filter FlatTorus MeasureTheory Metric Set Topology
open scoped ContDiff NNReal

private theorem measurable_jacobian (f g : Plane → ℝ) :
    Measurable (fun x => planeWedge (fderiv ℝ f x) (fderiv ℝ g x)) := by
  unfold planeWedge
  exact ((measurable_fderiv_apply_const ℝ f (coordinateVector 0)).mul
      (measurable_fderiv_apply_const ℝ g (coordinateVector 1))).sub
    ((measurable_fderiv_apply_const ℝ f (coordinateVector 1)).mul
      (measurable_fderiv_apply_const ℝ g (coordinateVector 0)))

private theorem abs_jacobian_le (f g : LipschitzTest Plane) (x : Plane) :
    |planeWedge (fderiv ℝ f x) (fderiv ℝ g x)| ≤ (f.lipschitzConstant : ℝ) * g.lipschitzConstant :=
  (abs_planeWedge_le _ _).trans (mul_le_mul
    (norm_fderiv_le_of_lipschitz ℝ f.lipschitzWith)
    (norm_fderiv_le_of_lipschitz ℝ g.lipschitzWith) (norm_nonneg _) f.lipschitzConstant.coe_nonneg)

private theorem integrable_mul_jacobian {a : Plane → ℝ} (ha : Integrable a)
    (f g : LipschitzTest Plane) :
    Integrable (fun x => a x * planeWedge (fderiv ℝ f x) (fderiv ℝ g x)) := by
  apply (ha.norm.mul_const ((f.lipschitzConstant : ℝ) * g.lipschitzConstant)).mono'
    (ha.aestronglyMeasurable.mul (measurable_jacobian f g).aestronglyMeasurable)
  filter_upwards [] with x
  change ‖a x * planeWedge (fderiv ℝ f x) (fderiv ℝ g x)‖ ≤ _
  rw [norm_mul, Real.norm_eq_abs (planeWedge _ _)]
  exact mul_le_mul_of_nonneg_left (abs_jacobian_le f g x) (norm_nonneg _)

private theorem tendsto_integral_mul_jacobian_of_smooth (a : Plane → ℝ)
    (ha : ContDiff ℝ 1 a) (hSupp : HasCompactSupport a)
    (fₙ gₙ : ℕ → LipschitzTest Plane) (f g : LipschitzTest Plane) (K L : ℝ≥0)
    (hK : ∀ n, (fₙ n).lipschitzConstant ≤ K) (hL : ∀ n, (gₙ n).lipschitzConstant ≤ L)
    (hf : ∀ x, Tendsto (fun n => fₙ n x) atTop (𝓝 (f x)))
    (hg : ∀ x, Tendsto (fun n => gₙ n x) atTop (𝓝 (g x))) :
    Tendsto (fun n => ∫ x, a x * planeWedge (fderiv ℝ (fₙ n) x) (fderiv ℝ (gₙ n) x)) atTop
      (𝓝 (∫ x, a x * planeWedge (fderiv ℝ f x) (fderiv ℝ g x))) := by
  let W (v : LipschitzTest Plane) (x : Plane) := planeWedge (fderiv ℝ a x) (fderiv ℝ v x)
  have hW (v : LipschitzTest Plane) (H : ℝ≥0) (hv : v.lipschitzConstant ≤ H) (x : Plane) :
      |W v x| ≤ ‖fderiv ℝ a x‖ * H :=
    (abs_planeWedge_le _ _).trans (mul_le_mul_of_nonneg_left
      ((norm_fderiv_le_of_lipschitz ℝ v.lipschitzWith).trans (by exact_mod_cast hv)) (norm_nonneg _))
  have hEq (n : ℕ) := integral_mul_planeWedge_fderiv_eq_neg_of_lipschitz a (fₙ n) (gₙ n) ha hSupp
  rw [integral_mul_planeWedge_fderiv_eq_neg_of_lipschitz a f g ha hSupp]
  suffices h : Tendsto (fun n => ∫ x, fₙ n x * W (gₙ n) x) atTop (𝓝 (∫ x, f x * W g x)) by
    exact h.neg.congr' (Eventually.of_forall fun n => (hEq n).symm)
  have hInt (p v : LipschitzTest Plane) : Integrable (fun x => p x * W v x) := by
    have hMajorant : Integrable (fun x => |p x| * ‖fderiv ℝ a x‖ * (v.lipschitzConstant : ℝ)) :=
      ((p.lipschitzWith.continuous.abs.mul (ha.continuous_fderiv one_ne_zero).norm).mul
        continuous_const).integrable_of_hasCompactSupport ((hSupp.fderiv ℝ).norm.mul_left.mul_right)
    apply hMajorant.mono'
      (p.lipschitzWith.continuous.aestronglyMeasurable.mul (measurable_jacobian a v).aestronglyMeasurable)
    filter_upwards [] with x
    change ‖p x * W v x‖ ≤ _
    rw [Real.norm_eq_abs, abs_mul]
    exact (mul_le_mul_of_nonneg_left (hW v _ le_rfl x) (abs_nonneg _)).trans_eq (by ring)
  have hAnchor := Metric.isBounded_range_of_tendsto (fun n => fₙ n 0) (hf 0)
  obtain ⟨C, hC, hCₙ⟩ := hAnchor.exists_pos_norm_le
  have hBound (n : ℕ) (x : Plane) : |fₙ n x - f x| ≤ C + (K : ℝ) * ‖x‖ + |f x| := by
    have hLip := ((fₙ n).lipschitzWith.weaken (hK n)).dist_le_mul x 0
    rw [Real.dist_eq, dist_zero_right] at hLip
    have hValue : |fₙ n 0| ≤ C := by simpa only [Real.norm_eq_abs] using hCₙ _ ⟨n, rfl⟩
    have hSub : |fₙ n 0 - f x| ≤ |fₙ n 0| + |f x| := by
      simpa only [sub_zero, zero_sub, abs_neg] using abs_sub_le (fₙ n 0) 0 (f x)
    calc
      _ = |(fₙ n x - fₙ n 0) + (fₙ n 0 - f x)| := by ring_nf
      _ ≤ |fₙ n x - fₙ n 0| + |fₙ n 0 - f x| := abs_add_le _ _
      _ ≤ _ := by linarith
  have hErr : Tendsto (fun n => ∫ x, (fₙ n x - f x) * W (gₙ n) x) atTop (𝓝 0) := by
    rw [← integral_zero Plane ℝ]
    apply tendsto_integral_of_dominated_convergence
      (fun x => (C + (K : ℝ) * ‖x‖ + |f x|) * ‖fderiv ℝ a x‖ * L)
    · intro n
      exact (((fₙ n).lipschitzWith.continuous.sub f.lipschitzWith.continuous).aestronglyMeasurable.mul
        (measurable_jacobian a (gₙ n)).aestronglyMeasurable)
    · exact ((((continuous_const.add (continuous_norm.const_mul _)).add f.lipschitzWith.continuous.abs).mul
        (ha.continuous_fderiv one_ne_zero).norm).mul continuous_const).integrable_of_hasCompactSupport
          ((hSupp.fderiv ℝ).norm.mul_left.mul_right)
    · intro n
      filter_upwards [] with x
      rw [Real.norm_eq_abs, abs_mul]
      exact (mul_le_mul (hBound n x) (hW _ L (hL n) x) (abs_nonneg _) (by positivity)).trans_eq (by ring)
    · filter_upwards [] with x
      apply squeeze_zero_norm' (a := fun n => |fₙ n x - f x| * (‖fderiv ℝ a x‖ * L))
      · exact Eventually.of_forall fun n => by
          rw [Real.norm_eq_abs, abs_mul]
          exact mul_le_mul_of_nonneg_left (hW _ L (hL n) x) (abs_nonneg _)
      · simpa only [sub_self, abs_zero, zero_mul] using ((hf x).sub_const (f x)).abs.mul_const
          (‖fderiv ℝ a x‖ * (L : ℝ))
  let w (i : Fin 2) (x : Plane) := f x * fderiv ℝ a x (coordinateVector i)
  have hw (i : Fin 2) : Integrable (w i) :=
    (f.lipschitzWith.continuous.mul ((ContinuousLinearMap.apply ℝ ℝ (coordinateVector i)).continuous.comp
      (ha.continuous_fderiv one_ne_zero))).integrable_of_hasCompactSupport
      (((hSupp.fderiv ℝ).comp_left (by simp)).mul_left)
  have hPair := (tendsto_integral_mul_fderiv_coordinate (w 0) 1 (hw 0) gₙ g L hL hg).sub
    (tendsto_integral_mul_fderiv_coordinate (w 1) 0 (hw 1) gₙ g L hL hg)
  have hPairEq (v : LipschitzTest Plane) : (∫ x, f x * W v x) =
      (∫ x, w 0 x * fderiv ℝ v x (coordinateVector 1)) -
        ∫ x, w 1 x * fderiv ℝ v x (coordinateVector 0) := by
    have hIntegrable (i j : Fin 2) : Integrable (fun x => w i x * fderiv ℝ v x (coordinateVector j)) := by
      apply ((hw i).norm.mul_const (v.lipschitzConstant : ℝ)).mono'
        ((hw i).aestronglyMeasurable.mul (measurable_fderiv_apply_const ℝ _ _).aestronglyMeasurable)
      filter_upwards [] with x
      change ‖w i x * fderiv ℝ v x (coordinateVector j)‖ ≤ _
      rw [norm_mul]
      apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
      exact ((fderiv ℝ v x).le_opNorm (coordinateVector j)).trans (by
        simpa [coordinateVector] using norm_fderiv_le_of_lipschitz ℝ v.lipschitzWith (x₀ := x))
    rw [← integral_sub (hIntegrable 0 1) (hIntegrable 1 0)]
    apply integral_congr_ae
    filter_upwards [] with x
    dsimp [W, w, planeWedge]
    ring
  have hMid : Tendsto (fun n => ∫ x, f x * W (gₙ n) x) atTop (𝓝 (∫ x, f x * W g x)) := by
    rw [hPairEq g]
    exact hPair.congr' (Eventually.of_forall fun n => (hPairEq (gₙ n)).symm)
  have hSplit (n : ℕ) : (∫ x, fₙ n x * W (gₙ n) x) =
      (∫ x, (fₙ n x - f x) * W (gₙ n) x) + (∫ x, f x * W (gₙ n) x) := by
    simp only [sub_mul, integral_sub (hInt (fₙ n) (gₙ n)) (hInt f (gₙ n)), sub_add_cancel]
  simpa only [zero_add, ← hSplit] using hErr.add hMid

/-- The Jacobian pairing against an arbitrary integrable density is jointly
continuous under pointwise, uniformly Lipschitz coordinate convergence. -/
theorem tendsto_integral_mul_planarJacobian (a : Plane → ℝ) (ha : Integrable a)
    (fₙ gₙ : ℕ → LipschitzTest Plane) (f g : LipschitzTest Plane) (K L : ℝ≥0)
    (hK : ∀ n, (fₙ n).lipschitzConstant ≤ K) (hL : ∀ n, (gₙ n).lipschitzConstant ≤ L)
    (hf : ∀ x, Tendsto (fun n => fₙ n x) atTop (𝓝 (f x)))
    (hg : ∀ x, Tendsto (fun n => gₙ n x) atTop (𝓝 (g x))) :
    Tendsto (fun n => ∫ x, a x * planeWedge (fderiv ℝ (fₙ n) x) (fderiv ℝ (gₙ n) x)) atTop
      (𝓝 (∫ x, a x * planeWedge (fderiv ℝ f x) (fderiv ℝ g x))) := by
  let J (b : Plane → ℝ) (v w : LipschitzTest Plane) :=
    ∫ x, b x * planeWedge (fderiv ℝ v x) (fderiv ℝ w x)
  change Tendsto (fun n => J a (fₙ n) (gₙ n)) atTop (𝓝 (J a f g))
  apply Metric.tendsto_atTop.mpr
  intro ε hε
  let M := max ((K : ℝ) * L) ((f.lipschitzConstant : ℝ) * g.lipschitzConstant) + 1
  have hM : 0 < M := add_pos_of_nonneg_of_pos
    (le_trans (by positivity : (0 : ℝ) ≤ (K : ℝ) * L) (le_max_left _ _)) zero_lt_one
  let δ := ε / (4 * M)
  have hδ : 0 < δ := by dsimp [δ]; positivity
  obtain ⟨b, hb, hSupp, hApprox⟩ := exists_smooth_planarDensity_integral_sub_le ha hδ
  have hbInt : Integrable b := hb.continuous.integrable_of_hasCompactSupport hSupp
  have hError (v w : LipschitzTest Plane) (hvw : (v.lipschitzConstant : ℝ) * w.lipschitzConstant ≤ M) :
      dist (J a v w) (J b v w) ≤ ε / 4 := by
    rw [dist_eq_norm]
    dsimp only [J]
    rw [← integral_sub (integrable_mul_jacobian ha v w) (integrable_mul_jacobian hbInt v w)]
    apply (norm_integral_le_of_norm_le ((ha.sub hbInt).norm.mul_const M) ?_).trans
    · rw [integral_mul_const]
      calc
        _ ≤ δ * M := mul_le_mul_of_nonneg_right hApprox hM.le
        _ = ε / 4 := by dsimp only [δ]; field_simp
    · filter_upwards [] with x
      change ‖a x * planeWedge _ _ - b x * planeWedge _ _‖ ≤ ‖a x - b x‖ * M
      rw [← sub_mul, norm_mul, Real.norm_eq_abs (planeWedge _ _)]
      exact mul_le_mul_of_nonneg_left ((abs_jacobian_le v w x).trans hvw) (norm_nonneg _)
  have hbLim := tendsto_integral_mul_jacobian_of_smooth b (hb.of_le (by simp)) hSupp fₙ gₙ f g K L hK hL hf hg
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hbLim (ε / 2) (half_pos hε)
  refine ⟨N, fun n hn => ?_⟩
  have hSeq : (((fₙ n).lipschitzConstant : ℝ) * (gₙ n).lipschitzConstant) ≤ M :=
    (mul_le_mul (by exact_mod_cast hK n) (by exact_mod_cast hL n)
      (gₙ n).lipschitzConstant.coe_nonneg K.coe_nonneg).trans
      ((le_max_left _ _).trans (le_add_of_nonneg_right zero_le_one))
  have hLim : (f.lipschitzConstant : ℝ) * g.lipschitzConstant ≤ M :=
    (le_max_right _ _).trans (le_add_of_nonneg_right zero_le_one)
  have hTriangle := dist_triangle (J a (fₙ n) (gₙ n)) (J b (fₙ n) (gₙ n)) (J a f g)
  have hTail := dist_triangle (J b (fₙ n) (gₙ n)) (J b f g) (J a f g)
  change ∀ n ≥ N, dist (J b (fₙ n) (gₙ n)) (J b f g) < ε / 2 at hN
  linarith [hError (fₙ n) (gₙ n) hSeq, hN n hn, dist_comm (J b f g) (J a f g), hError f g hLim]

/-- A planar metric area action is sequentially continuous in both distance
coordinates when the coefficient is bounded and the density is integrable. -/
theorem tendsto_planeDensityCurrentAction (u : Plane → ℝ) (hu : Integrable u)
    (c : LipschitzTest Plane) {B : ℝ} (hB : ∀ x, |c x| ≤ B)
    (fₙ gₙ : ℕ → LipschitzTest Plane) (f g : LipschitzTest Plane) (K L : ℝ≥0)
    (hK : ∀ n, (fₙ n).lipschitzConstant ≤ K) (hL : ∀ n, (gₙ n).lipschitzConstant ≤ L)
    (hf : ∀ x, Tendsto (fun n => fₙ n x) atTop (𝓝 (f x)))
    (hg : ∀ x, Tendsto (fun n => gₙ n x) atTop (𝓝 (g x))) :
    Tendsto (fun n => planeDensityCurrentAction u c (fₙ n) (gₙ n)) atTop
      (𝓝 (planeDensityCurrentAction u c f g)) := by
  have hc : Integrable (fun x => u x * c x) := by
    apply (hu.norm.mul_const B).mono'
      (hu.aestronglyMeasurable.mul c.lipschitzWith.continuous.aestronglyMeasurable)
    filter_upwards [] with x
    change ‖u x * c x‖ ≤ ‖u x‖ * B
    rw [norm_mul, Real.norm_eq_abs (c x)]
    exact mul_le_mul_of_nonneg_left (hB x) (norm_nonneg _)
  exact tendsto_integral_mul_planarJacobian _ hc fₙ gₙ f g K L hK hL hf hg

end MinMax.MetricCurrent
