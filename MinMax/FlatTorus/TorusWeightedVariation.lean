import MinMax.FlatTorus.TorusBV

/-!
# Local control of variation under scalar composition

Weighted translation increments retain information about the underlying
variation measure. The finite difference argument for contraction by
a scalar Lipschitz map then applies with the same measure as control.
-/

namespace MinMax.FlatTorus

open Filter Function MeasureTheory Set Topology

variable {basis : LatticeBasis}

/-- A measure controls a directional derivative when it bounds each
smooth test by its integral against the absolute value of the test. -/
def TorusDirectionalVariationControlled (u : Torus basis → ℝ) (v : Plane)
    (ν : Measure (Torus basis)) : Prop :=
  ∀ ψ : C(Torus basis, ℝ), ψ ∈ differentiableTestAlgebra basis →
    ‖∫ x, u x * testDerivative ψ x v ∂latticeProbability basis‖ ≤ ∫ x, ‖ψ x‖ ∂ν

private theorem TorusDirectionalVariationControlled.smooth_pairing_increment
    {u : Torus basis → ℝ} {v : Plane} {ν : Measure (Torus basis)} [IsFiniteMeasure ν]
    (hV : TorusDirectionalVariationControlled u v ν)
    (hu : Integrable u (latticeProbability basis)) (q : C(Torus basis, ℝ))
    (hq : q ∈ differentiableTestAlgebra basis) (t : ℝ) {C : ℝ}
    (hC : ∀ s ∈ Icc (0 : ℝ) 1, (∫ x, ‖q (x + ((s • (t • v) : Plane) : Torus basis))‖ ∂ν) ≤ C) :
    ‖∫ x, (u (x - ((t • v : Plane) : Torus basis)) - u x) * q x ∂latticeProbability basis‖ ≤ ‖t‖ * C := by
  let F (s : ℝ) := ∫ x, u x * q (x + ((s • (t • v) : Plane) : Torus basis)) ∂latticeProbability basis
  let D (s : ℝ) := ∫ x, u x * testDerivative (translateTest q (s • (t • v))) x v ∂latticeProbability basis
  have hDeriv (s : ℝ) : HasDerivAt F (t * D s) s := by
    have h := hasDerivAt_integral_mul_translate hu q hq (t • v) s
    simp only [map_smul, smul_eq_mul] at h
    have he (x : Torus basis) :
        u x * (t * testDerivative q (x + ((s • (t • v) : Plane) : Torus basis)) v) =
          t * (u x * testDerivative q (x + ((s • (t • v) : Plane) : Torus basis)) v) := by ring
    simp_rw [he, integral_const_mul] at h
    simpa only [F, D, testDerivative_translateTest] using h
  have hBound (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) : ‖t * D s‖ ≤ ‖t‖ * C := by
    rw [norm_mul]
    apply mul_le_mul_of_nonneg_left _ (norm_nonneg t)
    exact (hV _ (translateTest_mem hq _)).trans (hC s hs)
  have h := norm_image_sub_le_of_norm_deriv_le_segment_01'
    (fun s _ => (hDeriv s).hasDerivWithinAt) (fun s hs => hBound s (Ico_subset_Icc_self hs))
  rw [integral_sub_translate_mul hu]
  simpa only [F, one_smul, zero_smul, QuotientAddGroup.mk_zero, add_zero] using h

set_option maxHeartbeats 950000 in
private theorem TorusDirectionalVariationControlled.weighted_pairing_increment
    {u : Torus basis → ℝ} {v : Plane} {ν : Measure (Torus basis)} [IsFiniteMeasure ν]
    (hV : TorusDirectionalVariationControlled u v ν)
    (hu : Integrable u (latticeProbability basis)) (B χ : C(Torus basis, ℝ)) {K : ℝ} (hK : 0 ≤ K)
    (hχ : ∀ x, ‖χ x‖ ≤ K * B x) (t : ℝ) {ε : ℝ}
    (hShift : ∀ s ∈ Icc (0 : ℝ) 1, ∀ x : Torus basis,
      B (x + ((s • (t • v) : Plane) : Torus basis)) ≤ B x + ε) :
    ‖∫ x, (u (x - ((t • v : Plane) : Torus basis)) - u x) * χ x ∂latticeProbability basis‖ ≤
      ‖t‖ * (K * ((∫ x, B x ∂ν) + ε * ν.real univ)) := by
  let y : Torus basis := ((t • v : Plane) : Torus basis)
  let f := integralMulContinuousMap ((hu.comp_sub_right y).sub hu)
  let C := K * ((∫ x, B x ∂ν) + ε * ν.real univ)
  let S : Set C(Torus basis, ℝ) := {q | ‖f q‖ ≤ ‖t‖ * (C + ‖q - χ‖ * ν.real univ)}
  have hS : IsClosed S := isClosed_le f.continuous.norm (by fun_prop)
  have hSub : (differentiableTestAlgebra basis : Set C(Torus basis, ℝ)) ⊆ S := by
    intro q hq
    apply hV.smooth_pairing_increment hu q hq t
    intro s hs
    let z : Torus basis := ((s • (t • v) : Plane) : Torus basis)
    have hNorm (x : Torus basis) : ‖q (x + z)‖ ≤ K * (B x + ε) + ‖q - χ‖ := by
      have h := (q - χ).norm_coe_le_norm (x + z)
      calc
        _ ≤ ‖χ (x + z)‖ + ‖(q - χ) (x + z)‖ := by
          have he : q (x + z) = χ (x + z) + (q - χ) (x + z) := by simp [ContinuousMap.sub_apply]
          nth_rw 1 [he]
          exact norm_add_le _ _
        _ ≤ K * B (x + z) + ‖q - χ‖ := add_le_add (hχ _) h
        _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_left (hShift s hs x) hK) le_rfl
    have hqI : Integrable (fun x => ‖q (x + z)‖) ν :=
      ((q.continuous.comp (continuous_id.add continuous_const)).norm).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    have hBI : Integrable B ν := B.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have hR : Integrable (fun x => K * (B x + ε)) ν := (hBI.add (integrable_const ε)).const_mul K
    calc
      _ ≤ ∫ x, K * (B x + ε) + ‖q - χ‖ ∂ν := integral_mono hqI (hR.add (integrable_const _)) hNorm
      _ = _ := by
        rw [integral_add hR (integrable_const _), integral_const_mul, integral_add hBI (integrable_const ε)]
        simp only [integral_const, smul_eq_mul, C, mul_comm (ν.real univ)]
  have hAll : univ ⊆ S := (dense_differentiableTestAlgebra basis).closure_eq ▸ closure_minimal hSub hS
  have h := hAll (mem_univ χ)
  change ‖∫ x, (u (x - y) - u x) * χ x ∂latticeProbability basis‖ ≤
    ‖t‖ * (C + ‖χ - χ‖ * ν.real univ) at h
  simpa only [sub_self, norm_zero, zero_mul, add_zero, C, y] using h

/-- A small translation changes a density in a weighted `L¹` norm
by at most the weighted variation, up to the error in the shifted weight. -/
theorem TorusDirectionalVariationControlled.integral_weighted_increment
    {u : Torus basis → ℝ} {v : Plane} {ν : Measure (Torus basis)} [IsFiniteMeasure ν]
    (hV : TorusDirectionalVariationControlled u v ν)
    (hu : Integrable u (latticeProbability basis)) (B : C(Torus basis, ℝ)) (hB : ∀ x, 0 ≤ B x)
    (t : ℝ) {ε : ℝ} (hε : 0 ≤ ε)
    (hShift : ∀ s ∈ Icc (0 : ℝ) 1, ∀ x : Torus basis,
      B (x + ((s • (t • v) : Plane) : Torus basis)) ≤ B x + ε) :
    (∫ x, ‖u (x - ((t • v : Plane) : Torus basis)) - u x‖ * B x ∂latticeProbability basis) ≤
      ‖t‖ * ((∫ x, B x ∂ν) + ε * ν.real univ) := by
  let y : Torus basis := ((t • v : Plane) : Torus basis)
  let w (x : Torus basis) := (u (x - y) - u x) * B x
  have hw : Integrable w (latticeProbability basis) := integral_mul_continuousMap_integrable
    ((hu.comp_sub_right y).sub hu) B
  have hR (x : Torus basis) : ‖w x‖ = ‖u (x - y) - u x‖ * B x := by
    change ‖(u (x - y) - u x) * B x‖ = _
    rw [norm_mul, Real.norm_eq_abs (B x), abs_of_nonneg (hB x)]
  change (∫ x, ‖u (x - y) - u x‖ * B x ∂latticeProbability basis) ≤ _
  simp_rw [← hR]
  apply integral_norm_le_of_continuous_tests hw
    (mul_nonneg (norm_nonneg t) (add_nonneg (integral_nonneg hB) (mul_nonneg hε measureReal_nonneg)))
  intro ψ
  let χ := B * ψ
  have hχ (x : Torus basis) : ‖χ x‖ ≤ ‖ψ‖ * B x := by
    change ‖B x * ψ x‖ ≤ _
    rw [norm_mul, Real.norm_eq_abs (B x), abs_of_nonneg (hB x), mul_comm]
    exact mul_le_mul_of_nonneg_right (ψ.norm_coe_le_norm x) (hB x)
  have h := hV.weighted_pairing_increment hu B χ (norm_nonneg ψ) hχ t hShift
  simp only [w, mul_assoc]
  exact h.trans_eq (by ring)

private theorem eventually_translate_weight_le (B : C(Torus basis, ℝ)) (v : Plane) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ t : ℝ in 𝓝 0, ∀ s ∈ Icc (0 : ℝ) 1, ∀ x : Torus basis,
      B (x + ((s • (t • v) : Plane) : Torus basis)) ≤ B x + ε := by
  obtain ⟨δ, hδ, hB⟩ := Metric.uniformContinuous_iff.mp
    (CompactSpace.uniformContinuous_of_continuous B.continuous) ε hε
  have hv : 0 < ‖v‖ + 1 := by positivity
  filter_upwards [Metric.ball_mem_nhds (0 : ℝ) (div_pos hδ hv)] with t ht s hs x
  have ht₁ : ‖t‖ * (‖v‖ + 1) < δ := by
    apply (lt_div_iff₀ hv).mp
    simpa only [Metric.mem_ball, dist_zero_right] using ht
  let z : Torus basis := ((s • (t • v) : Plane) : Torus basis)
  have hDist : dist (x + z) x < δ := by
    rw [dist_eq_norm, add_comm x z, add_sub_cancel_right]
    have hNorm : ‖s • (t • v)‖ ≤ ‖t‖ * ‖v‖ := by
      rw [norm_smul, norm_smul, Real.norm_of_nonneg hs.1]
      exact mul_le_of_le_one_left (mul_nonneg (norm_nonneg _) (norm_nonneg _)) hs.2
    exact QuotientAddGroup.norm_mk_le_norm.trans_lt
      (hNorm.trans_lt ((mul_le_mul_of_nonneg_left (by linarith) (norm_nonneg t)).trans_lt ht₁))
  have hDiff := hB hDist
  rw [Real.dist_eq] at hDiff
  dsimp [z] at hDiff
  linarith only [le_abs_self (B (x + ((s • (t • v) : Plane) : Torus basis)) - B x), hDiff]

set_option maxHeartbeats 950000 in
/-- A scalar 1-Lipschitz map retains every measure controlling the
directional variation of the density. -/
theorem TorusDirectionalVariationControlled.comp_lipschitz
    {u : Torus basis → ℝ} {v : Plane} {ν : Measure (Torus basis)} [IsFiniteMeasure ν]
    (hV : TorusDirectionalVariationControlled u v ν)
    (hu : Integrable u (latticeProbability basis)) {φ : ℝ → ℝ} (hφ : LipschitzWith 1 φ) (hφ₀ : φ 0 = 0) :
    TorusDirectionalVariationControlled (φ ∘ u) v ν := by
  let w := φ ∘ u
  have hw : Integrable w (latticeProbability basis) :=
    memLp_one_iff_integrable.mp (hφ.comp_memLp hφ₀ (memLp_one_iff_integrable.mpr hu))
  intro ψ hψ
  let B : C(Torus basis, ℝ) := ⟨fun x => ‖ψ x‖, ψ.continuous.norm⟩
  have hB (x : Torus basis) : 0 ≤ B x := show 0 ≤ ‖ψ x‖ from norm_nonneg _
  let F (t : ℝ) := ∫ x, w x * ψ (x + ((t • v : Plane) : Torus basis)) ∂latticeProbability basis
  let D := ∫ x, w x * testDerivative ψ x v ∂latticeProbability basis
  have hD : HasDerivAt F D 0 := by
    simpa only [F, D, zero_smul, QuotientAddGroup.mk_zero, add_zero] using
      hasDerivAt_integral_mul_translate hw ψ hψ v 0
  have hUpper (ε : ℝ) (hε : 0 < ε) : ‖D‖ ≤ (∫ x, B x ∂ν) + ε * ν.real univ := by
    apply hD.le_of_lip' (add_nonneg (integral_nonneg hB) (mul_nonneg hε.le measureReal_nonneg))
    filter_upwards [eventually_translate_weight_le B v hε] with t ht
    let y : Torus basis := ((t • v : Plane) : Torus basis)
    have hEval : F t - F 0 = ∫ x, (w (x - y) - w x) * ψ x ∂latticeProbability basis := by
      rw [integral_sub_translate_mul hw]
      simp only [F, y, zero_smul, QuotientAddGroup.mk_zero, add_zero]
    rw [hEval]
    calc
      _ ≤ ∫ x, ‖w (x - y) - w x‖ * B x ∂latticeProbability basis := by
        simp_rw [show ∀ x : Torus basis, ‖w (x - y) - w x‖ * B x = ‖(w (x - y) - w x) * ψ x‖
          from fun x => (norm_mul _ _).symm]
        exact norm_integral_le_integral_norm _
      _ ≤ ∫ x, ‖u (x - y) - u x‖ * B x ∂latticeProbability basis := by
        have hwB := integral_mul_continuousMap_integrable ((hw.comp_sub_right y).sub hw).norm B
        have huB := integral_mul_continuousMap_integrable ((hu.comp_sub_right y).sub hu).norm B
        refine integral_mono hwB huB fun x => ?_
        change ‖w (x - y) - w x‖ * B x ≤ ‖u (x - y) - u x‖ * B x
        apply mul_le_mul_of_nonneg_right _ (hB x)
        simpa only [w, comp_apply, Real.dist_eq, Real.norm_eq_abs, NNReal.coe_one, one_mul] using
          hφ.dist_le_mul (u (x - y)) (u x)
      _ ≤ ‖t‖ * ((∫ x, B x ∂ν) + ε * ν.real univ) :=
        hV.integral_weighted_increment hu B hB t hε.le ht
      _ = ((∫ x, B x ∂ν) + ε * ν.real univ) * ‖t - 0‖ := by rw [sub_zero, mul_comm]
  change ‖D‖ ≤ ∫ x, B x ∂ν
  apply le_of_forall_pos_le_add
  intro δ hδ
  let ε := δ / (ν.real univ + 1)
  have hε : 0 < ε := div_pos hδ (by positivity)
  have hErr : ε * ν.real univ ≤ δ := by
    calc
      _ ≤ ε * (ν.real univ + 1) := mul_le_mul_of_nonneg_left (by linarith) hε.le
      _ = δ := div_mul_cancel₀ _ (by positivity)
  exact (hUpper ε hε).trans (add_le_add le_rfl hErr)

/-- Weighted bounds on smooth scalar pairings bound the total absolute
value of the represented scalar density against every nonnegative weight. -/
theorem integral_nonneg_weight_mul_norm_le_of_smooth_pairings
    {μ ν : Measure (Torus basis)} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    {f : Torus basis → ℝ} (hf : Integrable f μ)
    (hV : ∀ q : C(Torus basis, ℝ), q ∈ differentiableTestAlgebra basis →
      ‖∫ x, f x * q x ∂μ‖ ≤ ∫ x, ‖q x‖ ∂ν)
    (B : C(Torus basis, ℝ)) (hB : ∀ x, 0 ≤ B x) :
    (∫ x, B x * ‖f x‖ ∂μ) ≤ ∫ x, B x ∂ν := by
  let F (x : Torus basis) := f x * B x
  have hF : Integrable F μ := integral_mul_continuousMap_integrable hf B
  have hR (x : Torus basis) : ‖F x‖ = B x * ‖f x‖ := by
    change ‖f x * B x‖ = _
    rw [norm_mul, Real.norm_eq_abs (B x), abs_of_nonneg (hB x), mul_comm]
  simp_rw [← hR]
  apply integral_norm_le_of_continuous_tests hF (integral_nonneg hB)
  intro ψ
  let χ := B * ψ
  let L := integralMulContinuousMap hf
  let C := (∫ x, B x ∂ν) * ‖ψ‖
  let S : Set C(Torus basis, ℝ) := {q | ‖L q‖ ≤ C + ‖q - χ‖ * ν.real univ}
  have hS : IsClosed S := isClosed_le L.continuous.norm (by fun_prop)
  have hSub : (differentiableTestAlgebra basis : Set C(Torus basis, ℝ)) ⊆ S := by
    intro q hq
    have hPoint (x : Torus basis) : ‖q x‖ ≤ B x * ‖ψ‖ + ‖q - χ‖ := by
      calc
        _ ≤ ‖χ x‖ + ‖(q - χ) x‖ := by
          have h : q x = χ x + (q - χ) x := by simp [ContinuousMap.sub_apply]
          nth_rw 1 [h]
          exact norm_add_le _ _
        _ ≤ _ := by
          apply add_le_add ?_ ((q - χ).norm_coe_le_norm x)
          change ‖B x * ψ x‖ ≤ _
          rw [norm_mul, Real.norm_eq_abs (B x), abs_of_nonneg (hB x)]
          exact mul_le_mul_of_nonneg_left (ψ.norm_coe_le_norm x) (hB x)
    have hBI : Integrable B ν := B.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have hVI : Integrable (fun x => B x * ‖ψ‖) ν := hBI.mul_const _
    have hQI : Integrable (fun x => ‖q x‖) ν :=
      q.continuous.norm.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    change ‖∫ x, f x * q x ∂μ‖ ≤ _
    calc
      _ ≤ ∫ x, ‖q x‖ ∂ν := hV q hq
      _ ≤ ∫ x, B x * ‖ψ‖ + ‖q - χ‖ ∂ν :=
        integral_mono hQI (hVI.add (integrable_const _)) hPoint
      _ = _ := by
        rw [integral_add hVI (integrable_const _), integral_mul_const]
        simp only [C, integral_const, smul_eq_mul, mul_comm (ν.real univ)]
  have hAll : univ ⊆ S := (dense_differentiableTestAlgebra basis).closure_eq ▸ closure_minimal hSub hS
  have h := hAll (mem_univ χ)
  change ‖∫ x, f x * χ x ∂μ‖ ≤ C + ‖χ - χ‖ * ν.real univ at h
  simpa only [F, C, χ, ContinuousMap.mul_apply, mul_assoc, sub_self, norm_zero, zero_mul, add_zero] using h

end MinMax.FlatTorus
