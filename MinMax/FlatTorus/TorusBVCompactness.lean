import MinMax.FlatTorus.TorusBV
import Mathlib.Analysis.Convolution
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.Topology.ContinuousMap.Bounded.ArzelaAscoli

/-!
# Compactness of bounded-variation densities on the flat torus

Averaging at a fixed radius gives a uniformly equicontinuous family.
The `L¹` translation estimate bounds the approximation error uniformly
by the radius times the variation bound.
-/

namespace MinMax.FlatTorus

open Filter MeasureTheory Metric Set Topology
open scoped Convolution

variable {basis : LatticeBasis}

private theorem exists_torus_averaging_kernel (r : ℝ) (hr : 0 < r) :
    ∃ κ : C(Torus basis, ℝ), (∀ x, 0 ≤ κ x) ∧
      (∫ x, κ x ∂latticeProbability basis) = 1 ∧ ∀ x, r ≤ ‖x‖ → κ x = 0 := by
  let μ := latticeProbability basis
  let g (x : Torus basis) := max (r - ‖x‖) 0
  have hg : Continuous g := (continuous_const.sub continuous_norm).max continuous_const
  have hgi : Integrable g μ := hg.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hgp (x : Torus basis) : 0 ≤ g x := le_max_right _ _
  let a := ∫ x, g x ∂μ
  have ha : 0 < a := integral_pos_of_integrable_nonneg_nonzero hg hgi hgp (x := 0) (by simp [g, hr])
  refine ⟨⟨fun x => g x / a, hg.div_const _⟩, fun x => div_nonneg (hgp x) ha.le, ?_, ?_⟩
  · change (∫ x, g x / a ∂μ) = 1
    rw [integral_div, div_self ha.ne']
  · intro x hx
    change g x / a = 0
    rw [show g x = 0 from max_eq_right (sub_nonpos.mpr hx), zero_div]

private noncomputable def torusAverage (κ : C(Torus basis, ℝ)) (u : Lp ℝ 1 (latticeProbability basis)) :
    C(Torus basis, ℝ) := by
  let L := ContinuousLinearMap.mul ℝ ℝ
  refine ⟨(u : Torus basis → ℝ) ⋆[L, latticeProbability basis] κ, ?_⟩
  have hκ : BddAbove (range fun x => ‖κ x‖) := ⟨‖κ‖, by
    rintro _ ⟨x, rfl⟩
    exact κ.norm_coe_le_norm x⟩
  exact hκ.continuous_convolution_right_of_integrable L (L1.integrable_coeFn u) κ.continuous

private theorem torusAverage_apply (κ : C(Torus basis, ℝ)) (u : Lp ℝ 1 (latticeProbability basis))
    (x : Torus basis) : torusAverage κ u x = ∫ y, u y * κ (x - y) ∂latticeProbability basis :=
  rfl

private theorem torusAverage_apply_swap (κ : C(Torus basis, ℝ)) (u : Lp ℝ 1 (latticeProbability basis))
    (x : Torus basis) : torusAverage κ u x = ∫ y, u (x - y) * κ y ∂latticeProbability basis :=
  convolution_mul_swap

private theorem abs_torusAverage_le (κ : C(Torus basis, ℝ)) (u : Lp ℝ 1 (latticeProbability basis))
    (x : Torus basis) : ‖torusAverage κ u x‖ ≤ ‖u‖ * ‖κ‖ := by
  rw [torusAverage_apply, L1.norm_eq_integral_norm, ← integral_mul_const]
  refine norm_integral_le_of_norm_le ((L1.integrable_coeFn u).norm.mul_const _) ?_
  filter_upwards with y
  exact (norm_mul _ _).le.trans (mul_le_mul_of_nonneg_left (κ.norm_coe_le_norm _) (norm_nonneg _))

private theorem dist_torusAverage_le (κ : C(Torus basis, ℝ)) (u : Lp ℝ 1 (latticeProbability basis))
    (x z : Torus basis) {η : ℝ} (hη : ∀ y, dist (κ (x - y)) (κ (z - y)) ≤ η) :
    dist (torusAverage κ u x) (torusAverage κ u z) ≤ ‖u‖ * η := by
  let U (t : Torus basis) : C(Torus basis, ℝ) :=
    ⟨fun y => κ (t - y), κ.continuous.comp (continuous_const.sub continuous_id)⟩
  have hu (t : Torus basis) := integral_mul_continuousMap_integrable (L1.integrable_coeFn u) (U t)
  rw [dist_eq_norm, torusAverage_apply, torusAverage_apply]
  change ‖(∫ y, u y * U x y ∂latticeProbability basis) -
    (∫ y, u y * U z y ∂latticeProbability basis)‖ ≤ _
  rw [← integral_sub (hu x) (hu z), L1.norm_eq_integral_norm, ← integral_mul_const]
  refine norm_integral_le_of_norm_le ((L1.integrable_coeFn u).norm.mul_const _) ?_
  filter_upwards with y
  change ‖u y * κ (x - y) - u y * κ (z - y)‖ ≤ _
  rw [← mul_sub, norm_mul]
  exact mul_le_mul_of_nonneg_left (by simpa only [dist_eq_norm] using hη y) (norm_nonneg _)

private theorem norm_torusAverage_sub_le (κ : C(Torus basis, ℝ))
    (hκ₀ : ∀ x, 0 ≤ κ x) (hκ₁ : (∫ x, κ x ∂latticeProbability basis) = 1)
    {r : ℝ} (hκr : ∀ x, r ≤ ‖x‖ → κ x = 0)
    (u : Lp ℝ 1 (latticeProbability basis)) {B : ℝ} (hB : 0 ≤ B) (hvar : TorusVariationBound u B) :
    ‖ContinuousMap.toLp 1 (latticeProbability basis) ℝ (torusAverage κ u) - u‖ ≤ B * r := by
  let μ := latticeProbability basis
  have hu := L1.integrable_coeFn u
  let F (p : Torus basis × Torus basis) := (u (p.1 - p.2) - u p.1) * κ p.2
  have hprod : Integrable F (μ.prod μ) := by
    have h1 := (measurePreserving_sub_prod μ μ).integrable_comp_of_integrable (hu.comp_fst μ)
    exact (h1.sub (hu.comp_fst μ)).mul_bdd
      (κ.continuous.comp continuous_snd).aestronglyMeasurable
      (Eventually.of_forall fun p => κ.norm_coe_le_norm p.2)
  have hκint : Integrable κ μ := κ.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hF (x : Torus basis) : (∫ y, F (x, y) ∂μ) = torusAverage κ u x - u x := by
    have hI := (hu.comp_sub_left x).mul_bdd κ.continuous.aestronglyMeasurable
      (Eventually.of_forall κ.norm_coe_le_norm)
    simp only [F, sub_mul]
    rw [integral_sub hI (hκint.const_mul _), ← torusAverage_apply_swap, integral_const_mul, hκ₁, mul_one]
  have hnorm (y : Torus basis) : (∫ x, ‖F (x, y)‖ ∂μ) ≤ B * r * κ y := by
    simp only [F, norm_mul, Real.norm_of_nonneg (hκ₀ y), integral_mul_const]
    by_cases hy : r ≤ ‖y‖
    · simp only [hκr y hy, mul_zero, le_refl]
    · exact mul_le_mul_of_nonneg_right ((integral_norm_sub_translate_le_of_variation hu hB hvar y).trans
        (mul_le_mul_of_nonneg_left (le_of_not_ge hy) hB)) (hκ₀ y)
  rw [L1.norm_eq_integral_norm]
  calc
    _ = ∫ x, ‖torusAverage κ u x - u x‖ ∂μ := by
      apply integral_congr_ae
      filter_upwards [Lp.coeFn_sub (ContinuousMap.toLp 1 μ ℝ (torusAverage κ u)) u,
        ContinuousMap.coeFn_toLp (p := 1) (𝕜 := ℝ) μ (torusAverage κ u)] with x hsub hx
      rw [hsub]
      change ‖(ContinuousMap.toLp 1 μ ℝ (torusAverage κ u)) x - u x‖ = _
      rw [hx]
    _ ≤ ∫ x, (∫ y, ‖F (x, y)‖ ∂μ) ∂μ := by
      simp only [← hF]
      exact integral_mono hprod.integral_prod_left.norm hprod.norm.integral_prod_left
        (fun _ => norm_integral_le_integral_norm _)
    _ = ∫ y, (∫ x, ‖F (x, y)‖ ∂μ) ∂μ :=
      (integral_prod _ hprod.norm).symm.trans (integral_prod_symm _ hprod.norm)
    _ ≤ ∫ y, B * r * κ y ∂μ :=
      integral_mono hprod.norm.integral_prod_right (hκint.const_mul _) hnorm
    _ = B * r := by rw [integral_const_mul, hκ₁, mul_one]

private theorem isCompact_closure_torusAverage (κ : C(Torus basis, ℝ)) (M : ℝ) (hM : 0 ≤ M) :
    IsCompact (closure (torusAverage κ '' {u | ‖u‖ ≤ M})) := by
  let A : Set C(Torus basis, ℝ) := torusAverage κ '' {u | ‖u‖ ≤ M}
  let e := ContinuousMap.linearIsometryBoundedOfCompact (Torus basis) ℝ ℝ
  let A' := e '' A
  have hEq : UniformEquicontinuous ((↑) : A' → Torus basis → ℝ) := by
    apply (Metric.uniformity_basis_dist.uniformEquicontinuous_iff
      Metric.uniformity_basis_dist).2
    intro ε hε
    let η := ε / (M + 1)
    have hη : 0 < η := div_pos hε (by positivity)
    obtain ⟨δ, hδ, hκ⟩ := Metric.uniformContinuous_iff.mp
      (CompactSpace.uniformContinuous_of_continuous κ.continuous) η hη
    refine ⟨δ, hδ, ?_⟩
    intro x z hx f
    obtain ⟨_, ⟨u, hu, rfl⟩, he⟩ := f.property
    have hdist : dist (f.val x) (f.val z) ≤ ‖u‖ * η := by
      rw [← he]
      apply dist_torusAverage_le
      intro y
      apply (hκ ?_).le
      rwa [dist_sub_right]
    exact hdist.trans_lt (by
      have h₁ : ‖u‖ * η ≤ M * η := mul_le_mul_of_nonneg_right hu hη.le
      have h₂ : (M + 1) * η = ε := by dsimp [η]; field_simp
      linarith)
  have hc : IsCompact (closure A') := BoundedContinuousFunction.arzela_ascoli
    (Icc (-(M * ‖κ‖)) (M * ‖κ‖)) isCompact_Icc A' (by
      rintro f x ⟨_, ⟨u, hu, rfl⟩, rfl⟩
      apply abs_le.mp
      exact (abs_torusAverage_le κ u x).trans (mul_le_mul_of_nonneg_right hu (norm_nonneg _)))
    hEq.equicontinuous
  apply e.toHomeomorph.isEmbedding.isCompact_iff.mpr
  change IsCompact (e.toHomeomorph '' closure A)
  rw [← e.toHomeomorph.isClosedEmbedding.closure_image_eq]
  exact hc

/-- A family with uniform `L¹` and distributional variation bounds is
precompact in `L¹` on a flat torus. -/
theorem isCompact_closure_of_torusVariationBound (M B : ℝ) (hM : 0 ≤ M) (hB : 0 ≤ B) :
    IsCompact (closure {u : Lp ℝ 1 (latticeProbability basis) | ‖u‖ ≤ M ∧ TorusVariationBound u B}) := by
  let μ := latticeProbability basis
  apply TotallyBounded.isCompact_of_isClosed _ isClosed_closure
  apply TotallyBounded.closure
  refine Metric.totallyBounded_iff.mpr fun ε hε => ?_
  let r := ε / (2 * (B + 1))
  have hr : 0 < r := div_pos hε (by positivity)
  obtain ⟨κ, hκ₀, hκ₁, hκr⟩ := exists_torus_averaging_kernel (basis := basis) r hr
  let toL : C(Torus basis, ℝ) →L[ℝ] Lp ℝ 1 μ := ContinuousMap.toLp 1 μ ℝ
  have hc := (isCompact_closure_torusAverage κ M hM).image toL.continuous
  obtain ⟨t, htf, hts⟩ := Metric.totallyBounded_iff.mp hc.totallyBounded (ε / 2) (by positivity)
  refine ⟨t, htf, fun u hu => ?_⟩
  have hav : toL (torusAverage κ u) ∈ toL '' closure (torusAverage κ '' {u | ‖u‖ ≤ M}) :=
    ⟨_, subset_closure ⟨u, hu.1, rfl⟩, rfl⟩
  obtain ⟨v, hv, hd⟩ := mem_iUnion₂.mp (hts hav)
  refine mem_iUnion₂.mpr ⟨v, hv, mem_ball.mpr ?_⟩
  have hclose : dist u (toL (torusAverage κ u)) ≤ B * r := by
    rw [dist_comm, dist_eq_norm]
    exact norm_torusAverage_sub_le κ hκ₀ hκ₁ hκr u hB hu.2
  have hR : 2 * (B + 1) * r = ε := by dsimp [r]; field_simp
  have hd' : dist (toL (torusAverage κ u)) v < ε / 2 := mem_ball.mp hd
  have ht := dist_triangle u (toL (torusAverage κ u)) v
  linarith

/-- A fixed bound on distributional variation is closed under `L¹` convergence. -/
theorem isClosed_torusVariationBound (B : ℝ) :
    IsClosed {u : Lp ℝ 1 (latticeProbability basis) | TorusVariationBound u B} := by
  let μ := latticeProbability basis
  let testSet (ψ : C(Torus basis, ℝ)) (v : Plane) :=
    {u : Lp ℝ 1 μ | ‖∫ x, u x * testDerivative ψ x v ∂μ‖ ≤ B * ‖v‖ * ‖ψ‖}
  have htest (ψ : C(Torus basis, ℝ)) (hψ : ψ ∈ differentiableTestAlgebra basis) (v : Plane) :
      IsClosed (testSet ψ v) := by
    let d : C(Torus basis, ℝ) :=
      ⟨fun x => testDerivative ψ x v, (continuous_testDerivative hψ).clm_apply continuous_const⟩
    let f := integralAgainstBoundedTest μ d d.continuous.aestronglyMeasurable
      (Eventually.of_forall d.norm_coe_le_norm)
    exact isClosed_le f.continuous.norm continuous_const
  suffices he : {u : Lp ℝ 1 μ | TorusVariationBound u B} =
      ⋂ ψ : differentiableTestAlgebra basis, ⋂ v : Plane, testSet ψ.val v by
    rw [he]
    exact isClosed_iInter fun ψ => isClosed_iInter fun v => htest ψ.val ψ.property v
  ext u
  simp only [mem_ofPred_eq, mem_iInter, Subtype.forall, testSet]
  rfl

/-- The almost-everywhere closed range constraint on an `L¹` function
is preserved by strong convergence. -/
theorem isClosed_ae_mem_of_closed {X : Type*} [MeasurableSpace X] (μ : Measure X)
    {s : Set ℝ} (hs : IsClosed s) : IsClosed {u : Lp ℝ 1 μ | ∀ᵐ x ∂μ, u x ∈ s} := by
  apply isSeqClosed_iff_isClosed.mp
  intro f g hf hg
  obtain ⟨k, _, hk⟩ := (tendstoInMeasure_of_tendsto_Lp hg).exists_seq_tendsto_ae
  have he : ∀ᵐ x ∂μ, ∀ n, f (k n) x ∈ s := ae_all_iff.mpr fun n => hf (k n)
  filter_upwards [he, hk] with x hmem hlim
  exact hs.mem_of_tendsto hlim (Eventually.of_forall hmem)

/-- The integral densities with mean in `[0, 2]` and uniformly
bounded variation form a compact space in `L¹`. -/
theorem isCompact_even_normalized_integral_densities (B : ℝ) (hB : 0 ≤ B) :
    IsCompact {u : Lp ℝ 1 (latticeProbability basis) |
      (∀ᵐ x ∂latticeProbability basis, ∃ k : ℤ, u x = k) ∧
      (∫ x, u x ∂latticeProbability basis) ∈ Icc 0 2 ∧ TorusVariationBound u B} := by
  let μ := latticeProbability basis
  let S := {u : Lp ℝ 1 μ | (∀ᵐ x ∂μ, ∃ k : ℤ, u x = k) ∧
    (∫ x, u x ∂μ) ∈ Icc 0 2 ∧ TorusVariationBound u B}
  have hC : IsClosed {u : Lp ℝ 1 μ | ∀ᵐ x ∂μ, ∃ k : ℤ, u x = k} := by
    convert isClosed_ae_mem_of_closed μ Real.isClosed_range_intCast using 1
    ext u
    simp only [mem_ofPred_eq, mem_range, eq_comm]
  have hI : IsClosed {u : Lp ℝ 1 μ | (∫ x, u x ∂μ) ∈ Icc 0 2} :=
    isClosed_Icc.preimage MeasureTheory.continuous_integral
  have hClosed : IsClosed S := hC.inter (hI.inter (isClosed_torusVariationBound B))
  let M := 2 + B * (∫ y : Torus basis, ‖y‖ ∂μ)
  have hM : 0 ≤ M := add_nonneg (by norm_num) (mul_nonneg hB (integral_nonneg (fun _ => norm_nonneg _)))
  apply (isCompact_closure_of_torusVariationBound M B hM hB).of_isClosed_subset hClosed
  intro u hu
  apply subset_closure
  refine ⟨?_, hu.2.2⟩
  have hm : ‖∫ x, u x ∂μ‖ ≤ 2 := by rw [Real.norm_of_nonneg hu.2.1.1]; exact hu.2.1.2
  rw [L1.norm_eq_integral_norm]
  exact (integral_norm_le_average_add_variation (L1.integrable_coeFn u) hB hu.2.2).trans (add_le_add hm le_rfl)

end MinMax.FlatTorus
