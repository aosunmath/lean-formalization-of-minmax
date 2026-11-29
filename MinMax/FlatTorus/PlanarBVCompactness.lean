import MinMax.FlatTorus.PlanarBV
import MinMax.FlatTorus.TorusBVCompactness
import Mathlib.Analysis.Convolution
import Mathlib.Topology.ContinuousMap.Bounded.ArzelaAscoli

/-!
# Compactness of planar bounded-variation densities

For densities supported in a fixed ball, convolution gives a uniformly
equicontinuous family supported in a slightly larger ball. The variation
bound controls the error in `L¹`.
-/

namespace MinMax.FlatTorus

open Filter MeasureTheory Metric Set Topology
open scoped Convolution ENNReal

private theorem exists_planar_averaging_kernel (r : ℝ) (hr : 0 < r) :
    ∃ κ : C(Plane, ℝ), HasCompactSupport κ ∧ (∀ x, 0 ≤ κ x) ∧
      (∫ x, κ x) = 1 ∧ ∀ x, r ≤ ‖x‖ → κ x = 0 := by
  let g (x : Plane) := max (r - ‖x‖) 0
  have hgc : Continuous g := (continuous_const.sub continuous_norm).max continuous_const
  have hgz (x : Plane) (hx : r ≤ ‖x‖) : g x = 0 := max_eq_right (sub_nonpos.mpr hx)
  have hgS : HasCompactSupport g := by
    apply (isCompact_closedBall (0 : Plane) r).of_isClosed_subset isClosed_closure
    apply closure_minimal _ isClosed_closedBall
    intro x hx
    by_contra hx'
    exact hx (hgz _ (le_of_lt (by simpa only [mem_closedBall, dist_zero_right, not_le] using hx')))
  have hgI : Integrable g volume := hgc.integrable_of_hasCompactSupport hgS
  have hgP (x : Plane) : 0 ≤ g x := le_max_right _ _
  let a := ∫ x, g x
  have ha : 0 < a := integral_pos_of_integrable_nonneg_nonzero hgc hgI hgP (x := 0) (by simp [g, hr])
  let κ : C(Plane, ℝ) := ⟨fun x => g x / a, hgc.div_const _⟩
  refine ⟨κ, hgS.comp_left (g := fun t => t / a) (zero_div _), fun x => div_nonneg (hgP x) ha.le, ?_, ?_⟩
  · change (∫ x, g x / a) = 1
    rw [integral_div, div_self ha.ne']
  · intro x hx
    change g x / a = 0
    rw [hgz x hx, zero_div]

private noncomputable def planarAverage (κ : C(Plane, ℝ)) (hκS : HasCompactSupport κ)
    (u : Lp ℝ 1 (volume : Measure Plane)) : C(Plane, ℝ) := by
  let L := ContinuousLinearMap.mul ℝ ℝ
  refine ⟨(u : Plane → ℝ) ⋆[L, volume] κ, ?_⟩
  have hκ : BddAbove (range fun x => ‖κ x‖) := by
    obtain ⟨C, hC⟩ := hκS.exists_bound_of_continuous κ.continuous
    exact ⟨C, by rintro _ ⟨x, rfl⟩; exact hC x⟩
  exact hκ.continuous_convolution_right_of_integrable L (L1.integrable_coeFn u) κ.continuous

private theorem planarAverage_apply (κ : C(Plane, ℝ)) (hκS : HasCompactSupport κ)
    (u : Lp ℝ 1 (volume : Measure Plane)) (x : Plane) :
    planarAverage κ hκS u x = ∫ y, u y * κ (x - y) := rfl

private theorem planarAverage_apply_swap (κ : C(Plane, ℝ)) (hκS : HasCompactSupport κ)
    (u : Lp ℝ 1 (volume : Measure Plane)) (x : Plane) :
    planarAverage κ hκS u x = ∫ y, u (x - y) * κ y := convolution_mul_swap

private theorem integrable_planarAverage (κ : C(Plane, ℝ)) (hκS : HasCompactSupport κ)
    (u : Lp ℝ 1 (volume : Measure Plane)) : Integrable (planarAverage κ hκS u) volume :=
  (L1.integrable_coeFn u).integrable_convolution _ (κ.continuous.integrable_of_hasCompactSupport hκS)

private noncomputable def planarAverageL1 (κ : C(Plane, ℝ)) (hκS : HasCompactSupport κ)
    (u : Lp ℝ 1 (volume : Measure Plane)) : Lp ℝ 1 (volume : Measure Plane) :=
  (memLp_one_iff_integrable.mpr (integrable_planarAverage κ hκS u)).toLp (planarAverage κ hκS u)

private theorem ae_planarAverageL1 (κ : C(Plane, ℝ)) (hκS : HasCompactSupport κ)
    (u : Lp ℝ 1 (volume : Measure Plane)) :
    (⇑(planarAverageL1 κ hκS u) : Plane → ℝ) =ᵐ[(volume : Measure Plane)] planarAverage κ hκS u :=
  MemLp.coeFn_toLp _

private theorem norm_planarAverage_le (κ : C(Plane, ℝ)) (hκS : HasCompactSupport κ)
    {C : ℝ} (hC : ∀ y, ‖κ y‖ ≤ C) (u : Lp ℝ 1 (volume : Measure Plane)) (x : Plane) :
    ‖planarAverage κ hκS u x‖ ≤ ‖u‖ * C := by
  rw [planarAverage_apply, L1.norm_eq_integral_norm, ← integral_mul_const]
  refine norm_integral_le_of_norm_le ((L1.integrable_coeFn u).norm.mul_const _) ?_
  filter_upwards with y
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_left (hC _) (norm_nonneg _)

private theorem dist_planarAverage_le (κ : C(Plane, ℝ)) (hκS : HasCompactSupport κ)
    (u : Lp ℝ 1 (volume : Measure Plane)) (x z : Plane) {η : ℝ}
    (hη : ∀ y, dist (κ (x - y)) (κ (z - y)) ≤ η) :
    dist (planarAverage κ hκS u x) (planarAverage κ hκS u z) ≤ ‖u‖ * η := by
  obtain ⟨C, hC⟩ := hκS.exists_bound_of_continuous κ.continuous
  have hU (x : Plane) : Integrable (fun y => u y * κ (x - y)) volume :=
    (L1.integrable_coeFn u).mul_bdd (κ.continuous.comp (continuous_const.sub continuous_id)).aestronglyMeasurable
      (Eventually.of_forall fun y => hC (x - y))
  rw [dist_eq_norm, planarAverage_apply, planarAverage_apply, ← integral_sub (hU x) (hU z),
    L1.norm_eq_integral_norm, ← integral_mul_const]
  refine norm_integral_le_of_norm_le ((L1.integrable_coeFn u).norm.mul_const _) ?_
  filter_upwards with y
  rw [← mul_sub, norm_mul]
  exact mul_le_mul_of_nonneg_left (by simpa only [dist_eq_norm] using hη y) (norm_nonneg _)

set_option maxHeartbeats 520000 in
private theorem norm_planarAverageL1_sub_le (κ : C(Plane, ℝ)) (hκS : HasCompactSupport κ)
    (hκ₀ : ∀ y, 0 ≤ κ y) (hκ₁ : (∫ y, κ y) = 1)
    {r : ℝ} (hκr : ∀ y, r ≤ ‖y‖ → κ y = 0)
    (u : Lp ℝ 1 (volume : Measure Plane)) {B : ℝ} (hB : 0 ≤ B) (hvar : PlanarVariationBound u B) :
    ‖planarAverageL1 κ hκS u - u‖ ≤ B * r := by
  let μ := (volume : Measure Plane)
  have hu := L1.integrable_coeFn u
  have hκI : Integrable κ μ := κ.continuous.integrable_of_hasCompactSupport hκS
  let F (p : Plane × Plane) := (u (p.1 - p.2) - u p.1) * κ p.2
  have hF : Integrable F (μ.prod μ) := by
    have h := (hκI.convolution_integrand (ContinuousLinearMap.mul ℝ ℝ) hu).sub (hu.mul_prod hκI)
    convert h using 1
    funext p
    change (u (p.1 - p.2) - u p.1) * κ p.2 = κ p.2 * u (p.1 - p.2) - u p.1 * κ p.2
    ring
  obtain ⟨C, hC⟩ := hκS.exists_bound_of_continuous κ.continuous
  have hEval (x : Plane) : (∫ y, F (x, y) ∂μ) = planarAverage κ hκS u x - u x := by
    have hs := (hu.comp_sub_left x).mul_bdd κ.continuous.aestronglyMeasurable (Eventually.of_forall hC)
    simp only [F, sub_mul]
    rw [integral_sub hs (hκI.const_mul _), ← planarAverage_apply_swap, integral_const_mul, hκ₁, mul_one]
  have hnorm (y : Plane) : (∫ x, ‖F (x, y)‖ ∂μ) ≤ B * r * κ y := by
    simp only [F, norm_mul, Real.norm_of_nonneg (hκ₀ y), integral_mul_const]
    by_cases hy : r ≤ ‖y‖
    · simp only [hκr y hy, mul_zero, le_refl]
    · exact mul_le_mul_of_nonneg_right ((integral_norm_sub_translate_le_of_planarVariation hu hvar y).trans
        (mul_le_mul_of_nonneg_left (le_of_not_ge hy) hB)) (hκ₀ y)
  rw [L1.norm_eq_integral_norm]
  calc
    _ = ∫ x, ‖planarAverage κ hκS u x - u x‖ := by
      apply integral_congr_ae
      filter_upwards [Lp.coeFn_sub (planarAverageL1 κ hκS u) u, ae_planarAverageL1 κ hκS u] with x hx hu'
      rw [hx]
      change ‖planarAverageL1 κ hκS u x - u x‖ = _
      rw [hu']
    _ ≤ ∫ x, (∫ y, ‖F (x, y)‖ ∂μ) ∂μ := by
      simp only [← hEval]
      exact integral_mono hF.integral_prod_left.norm hF.norm.integral_prod_left (fun _ => norm_integral_le_integral_norm _)
    _ = ∫ y, (∫ x, ‖F (x, y)‖ ∂μ) ∂μ := (integral_prod _ hF.norm).symm.trans (integral_prod_symm _ hF.norm)
    _ ≤ ∫ y, B * r * κ y ∂μ := integral_mono hF.norm.integral_prod_right (hκI.const_mul _) hnorm
    _ = B * r := by rw [integral_const_mul, hκ₁, mul_one]

private theorem planarAverage_eq_zero_outside (κ : C(Plane, ℝ)) (hκS : HasCompactSupport κ)
    {R r : ℝ} (hκr : ∀ y, r ≤ ‖y‖ → κ y = 0) (u : Lp ℝ 1 (volume : Measure Plane))
    (hu : ∀ᵐ y ∂(volume : Measure Plane), y ∉ closedBall (0 : Plane) R → u y = 0)
    {x : Plane} (hx : x ∉ closedBall (0 : Plane) (R + r)) : planarAverage κ hκS u x = 0 := by
  rw [planarAverage_apply, ← integral_zero (α := Plane)]
  apply integral_congr_ae
  filter_upwards [hu] with y huy
  by_cases hy : y ∈ closedBall (0 : Plane) R
  · have hy' : ‖y‖ ≤ R := by simpa only [mem_closedBall, dist_zero_right] using hy
    have hx' : R + r < ‖x‖ := by simpa only [mem_closedBall, dist_zero_right, not_le] using hx
    have hdist : ‖x‖ ≤ ‖x - y‖ + ‖y‖ := by simpa only [sub_add_cancel] using norm_add_le (x - y) y
    rw [hκr _ (by linarith), mul_zero]
  · rw [huy hy, zero_mul]

private noncomputable def planarAverageRestrict (κ : C(Plane, ℝ)) (hκS : HasCompactSupport κ)
    (R : ℝ) (u : Lp ℝ 1 (volume : Measure Plane)) : BoundedContinuousFunction (closedBall (0 : Plane) R) ℝ :=
  ContinuousMap.linearIsometryBoundedOfCompact _ ℝ ℝ
    ((planarAverage κ hκS u).comp ⟨Subtype.val, continuous_subtype_val⟩)

set_option maxHeartbeats 470000 in
private theorem totallyBounded_planarAverageRestrict (κ : C(Plane, ℝ)) (hκS : HasCompactSupport κ)
    (R M : ℝ) (hM : 0 ≤ M) :
    TotallyBounded (planarAverageRestrict κ hκS R '' {u | ‖u‖ ≤ M}) := by
  let K := closedBall (0 : Plane) R
  let A : Set (BoundedContinuousFunction K ℝ) := planarAverageRestrict κ hκS R '' {u | ‖u‖ ≤ M}
  obtain ⟨C, hC⟩ := hκS.exists_bound_of_continuous κ.continuous
  have hC₀ : 0 ≤ C := (norm_nonneg _).trans (hC 0)
  have hEq : UniformEquicontinuous ((↑) : A → K → ℝ) := by
    apply (Metric.uniformity_basis_dist.uniformEquicontinuous_iff Metric.uniformity_basis_dist).2
    intro ε hε
    let η := ε / (M + 1)
    have hη : 0 < η := div_pos hε (by positivity)
    obtain ⟨δ, hδ, hκ⟩ := Metric.uniformContinuous_iff.mp
      (hκS.uniformContinuous_of_continuous κ.continuous) η hη
    refine ⟨δ, hδ, ?_⟩
    intro x z hx f
    obtain ⟨u, hu, he⟩ := f.property
    have hdist : dist (f.val x) (f.val z) ≤ ‖u‖ * η := by
      rw [← he]
      change dist (planarAverage κ hκS u x) (planarAverage κ hκS u z) ≤ _
      apply dist_planarAverage_le
      intro y
      apply (hκ ?_).le
      rw [dist_sub_right]
      exact hx
    exact hdist.trans_lt (by
      have h₁ : ‖u‖ * η ≤ M * η := mul_le_mul_of_nonneg_right hu hη.le
      have h₂ : (M + 1) * η = ε := by dsimp [η]; field_simp
      linarith)
  have hc : IsCompact (closure A) := BoundedContinuousFunction.arzela_ascoli
    (Icc (-(M * C)) (M * C)) isCompact_Icc A (by
      rintro f x ⟨u, hu, rfl⟩
      apply abs_le.mp
      exact (norm_planarAverage_le κ hκS hC u x).trans (mul_le_mul_of_nonneg_right hu hC₀))
    hEq.equicontinuous
  exact hc.totallyBounded.subset subset_closure

set_option maxHeartbeats 500000 in
private theorem dist_planarAverageL1_le_restrict (κ : C(Plane, ℝ)) (hκS : HasCompactSupport κ)
    {R r : ℝ} (hκr : ∀ y, r ≤ ‖y‖ → κ y = 0) (u v : Lp ℝ 1 (volume : Measure Plane))
    (hu : ∀ᵐ y ∂(volume : Measure Plane), y ∉ closedBall (0 : Plane) R → u y = 0)
    (hv : ∀ᵐ y ∂(volume : Measure Plane), y ∉ closedBall (0 : Plane) R → v y = 0) :
    dist (planarAverageL1 κ hκS u) (planarAverageL1 κ hκS v) ≤
      (volume : Measure Plane).real (closedBall 0 (R + r)) *
        dist (planarAverageRestrict κ hκS (R + r) u) (planarAverageRestrict κ hκS (R + r) v) := by
  let K := closedBall (0 : Plane) (R + r)
  let F (x : Plane) := dist (planarAverage κ hκS u x) (planarAverage κ hκS v x)
  let C := dist (planarAverageRestrict κ hκS (R + r) u) (planarAverageRestrict κ hκS (R + r) v)
  have hNorm : dist (planarAverageL1 κ hκS u) (planarAverageL1 κ hκS v) = ∫ x, F x := by
    rw [dist_eq_norm, L1.norm_eq_integral_norm]
    apply integral_congr_ae
    filter_upwards [Lp.coeFn_sub (planarAverageL1 κ hκS u) (planarAverageL1 κ hκS v),
      ae_planarAverageL1 κ hκS u, ae_planarAverageL1 κ hκS v] with x hx hu' hv'
    rw [hx]
    change ‖planarAverageL1 κ hκS u x - planarAverageL1 κ hκS v x‖ = F x
    rw [hu', hv']
    exact (dist_eq_norm _ _).symm
  have hSupport : K.indicator F = F := by
    funext x
    by_cases hx : x ∈ K
    · exact indicator_of_mem hx _
    · rw [indicator_of_notMem hx]
      simp only [F, planarAverage_eq_zero_outside κ hκS hκr u hu hx,
        planarAverage_eq_zero_outside κ hκS hκr v hv hx, dist_self]
  have hF : Integrable F (volume : Measure Plane) := by
    simpa only [F, dist_eq_norm, Pi.sub_apply] using
      ((integrable_planarAverage κ hκS u).sub (integrable_planarAverage κ hκS v)).norm
  let : IsFiniteMeasure ((volume : Measure Plane).restrict K) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact (isCompact_closedBall _ _).measure_lt_top⟩
  rw [hNorm, ← hSupport, integral_indicator measurableSet_closedBall]
  calc
    _ ≤ ∫ _ : Plane, C ∂(volume : Measure Plane).restrict K := by
      apply integral_mono_ae hF.integrableOn (integrable_const _)
      filter_upwards [ae_restrict_mem (measurableSet_closedBall : MeasurableSet K)] with x hx
      exact BoundedContinuousFunction.dist_coe_le_dist (f := planarAverageRestrict κ hκS (R + r) u)
        (g := planarAverageRestrict κ hκS (R + r) v) (⟨x, hx⟩ : K)
    _ = _ := by rw [integral_const, measureReal_restrict_apply_univ, smul_eq_mul]

set_option maxHeartbeats 500000 in
private theorem totallyBounded_planarAverageL1 (κ : C(Plane, ℝ)) (hκS : HasCompactSupport κ)
    {r : ℝ} (hκr : ∀ y, r ≤ ‖y‖ → κ y = 0) (R M : ℝ) (hM : 0 ≤ M) :
    TotallyBounded (planarAverageL1 κ hκS '' {u | ‖u‖ ≤ M ∧
      ∀ᵐ y ∂(volume : Measure Plane), y ∉ closedBall (0 : Plane) R → u y = 0}) := by
  let μ := (volume : Measure Plane)
  let K := closedBall (0 : Plane) (R + r)
  let S := {u : Lp ℝ 1 μ | ‖u‖ ≤ M ∧ ∀ᵐ y ∂μ, y ∉ closedBall (0 : Plane) R → u y = 0}
  let A := planarAverageRestrict κ hκS (R + r) '' S
  have hA : TotallyBounded A :=
    (totallyBounded_planarAverageRestrict κ hκS (R + r) M hM).subset (image_mono fun _ hu => hu.1)
  apply Metric.totallyBounded_iff.mpr
  intro ε hε
  let δ := ε / (μ.real K + 1)
  have hδ : 0 < δ := div_pos hε (by positivity)
  obtain ⟨t, htA, htFin, ht⟩ := Metric.finite_approx_of_totallyBounded hA δ hδ
  let v (p : t) : Lp ℝ 1 μ := (htA p.property).choose
  have hv (p : t) : v p ∈ S ∧ planarAverageRestrict κ hκS (R + r) (v p) = p.val :=
    (htA p.property).choose_spec
  let : Finite t := htFin
  refine ⟨range (fun p : t => planarAverageL1 κ hκS (v p)), finite_range _, ?_⟩
  rintro _ ⟨u, hu, rfl⟩
  obtain ⟨p, hp, hdist⟩ := mem_iUnion₂.mp (ht ⟨u, hu, rfl⟩)
  let q : t := ⟨p, hp⟩
  refine mem_iUnion₂.mpr ⟨planarAverageL1 κ hκS (v q), ⟨q, rfl⟩, mem_ball.mpr ?_⟩
  have hDist := dist_planarAverageL1_le_restrict κ hκS hκr u (v q) hu.2 (hv q).1.2
  rw [(hv q).2] at hDist
  have hp' : dist (planarAverageRestrict κ hκS (R + r) u) q.val < δ := mem_ball.mp hdist
  have hD : μ.real K * dist (planarAverageRestrict κ hκS (R + r) u) q.val ≤ μ.real K * δ :=
    mul_le_mul_of_nonneg_left hp'.le ENNReal.toReal_nonneg
  have hProd : (μ.real K + 1) * δ = ε := by dsimp [δ]; field_simp
  exact hDist.trans_lt (by linarith)

set_option maxHeartbeats 460000 in
/-- Uniform `L¹` and directional variation bounds give compactness in the
plane when all densities are carried by a fixed ball. -/
theorem isCompact_closure_of_planarVariationBound (R M B : ℝ) (hM : 0 ≤ M) (hB : 0 ≤ B) :
    IsCompact (closure {u : Lp ℝ 1 (volume : Measure Plane) | ‖u‖ ≤ M ∧ PlanarVariationBound u B ∧
      ∀ᵐ y ∂(volume : Measure Plane), y ∉ closedBall (0 : Plane) R → u y = 0}) := by
  apply TotallyBounded.isCompact_of_isClosed _ isClosed_closure
  apply TotallyBounded.closure
  refine Metric.totallyBounded_iff.mpr fun ε hε => ?_
  let r := ε / (2 * (B + 1))
  have hr : 0 < r := div_pos hε (by positivity)
  obtain ⟨κ, hκS, hκ₀, hκ₁, hκr⟩ := exists_planar_averaging_kernel r hr
  have hTot := totallyBounded_planarAverageL1 κ hκS hκr R M hM
  obtain ⟨t, htf, ht⟩ := Metric.totallyBounded_iff.mp hTot (ε / 2) (by positivity)
  refine ⟨t, htf, fun u hu => ?_⟩
  obtain ⟨v, hv, hd⟩ := mem_iUnion₂.mp (ht ⟨u, ⟨hu.1, hu.2.2⟩, rfl⟩)
  refine mem_iUnion₂.mpr ⟨v, hv, mem_ball.mpr ?_⟩
  have hclose : dist u (planarAverageL1 κ hκS u) ≤ B * r := by
    rw [dist_comm, dist_eq_norm]
    exact norm_planarAverageL1_sub_le κ hκS hκ₀ hκ₁ hκr u hB hu.2.1
  have hR : 2 * (B + 1) * r = ε := by dsimp [r]; field_simp
  have hd' : dist (planarAverageL1 κ hκS u) v < ε / 2 := mem_ball.mp hd
  have htri := dist_triangle u (planarAverageL1 κ hκS u) v
  linarith

/-- Strong `L¹` limits preserve almost-everywhere vanishing outside a fixed set. -/
theorem isClosed_ae_zero_outside {X : Type*} [MeasurableSpace X] (μ : Measure X) (s : Set X) :
    IsClosed {u : Lp ℝ 1 μ | ∀ᵐ x ∂μ, x ∉ s → u x = 0} := by
  apply isSeqClosed_iff_isClosed.mp
  intro f g hf hg
  obtain ⟨k, _, hk⟩ := (tendstoInMeasure_of_tendsto_Lp hg).exists_seq_tendsto_ae
  have he : ∀ᵐ x ∂μ, ∀ n, x ∉ s → f (k n) x = 0 := ae_all_iff.mpr fun n => hf (k n)
  filter_upwards [he, hk] with x hz hgx
  intro hx
  exact isClosed_singleton.mem_of_tendsto hgx (Eventually.of_forall fun n => hz n hx)

/-- Integer-valued planar densities with uniform norm, variation and
support bounds form a compact subspace of `L¹`. -/
theorem isCompact_planarIntegralDensities (R M B : ℝ) (hM : 0 ≤ M) (hB : 0 ≤ B) :
    IsCompact {u : Lp ℝ 1 (volume : Measure Plane) | ‖u‖ ≤ M ∧ PlanarVariationBound u B ∧
      (∀ᵐ y ∂(volume : Measure Plane), y ∉ closedBall (0 : Plane) R → u y = 0) ∧
      (∀ᵐ y ∂(volume : Measure Plane), ∃ k : ℤ, u y = k)} := by
  let μ := (volume : Measure Plane)
  let S := {u : Lp ℝ 1 μ | ‖u‖ ≤ M ∧ PlanarVariationBound u B ∧
      (∀ᵐ y ∂μ, y ∉ closedBall (0 : Plane) R → u y = 0) ∧ (∀ᵐ y ∂μ, ∃ k : ℤ, u y = k)}
  have hI : IsClosed {u : Lp ℝ 1 μ | ∀ᵐ x ∂μ, ∃ k : ℤ, u x = k} := by
    convert isClosed_ae_mem_of_closed μ Real.isClosed_range_intCast using 1
    ext u
    simp only [mem_ofPred_eq, mem_range, eq_comm]
  have hNorm : IsClosed {u : Lp ℝ 1 μ | ‖u‖ ≤ M} := isClosed_le continuous_norm continuous_const
  have hClosed : IsClosed S := hNorm.inter ((isClosed_planarVariationBound B).inter
    ((isClosed_ae_zero_outside μ (closedBall 0 R)).inter hI))
  apply (isCompact_closure_of_planarVariationBound R M B hM hB).of_isClosed_subset hClosed
  intro u hu
  exact subset_closure ⟨hu.1, hu.2.1, hu.2.2.1⟩

end MinMax.FlatTorus
