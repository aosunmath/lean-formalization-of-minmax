import MinMax.FlatTorus.PlanarLiftedLoopFamilies
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.PSeries
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Topology.MetricSpace.UniformConvergence

/-!
# Compactness of uniformly Lipschitz planar loops

Uniform limits preserve the support and endpoint conditions. The dyadic
polygon estimate gives continuity of the induced boundary action, and
inscribed chord sums give lower semicontinuity of length.
-/

namespace MinMax.FlatTorus

open Filter Function MeasureTheory Metric Set Topology unitInterval
open scoped BoundedContinuousFunction ENNReal NNReal

/-- Paths with a common Lipschitz bound and compact carrier form a compact
subset of the uniform path space when their endpoint displacements lie in a closed set. -/
theorem isCompact_planarLipschitzPaths_of_displacement {s D : Set Plane}
    (hs : IsCompact s) (hD : IsClosed D) (K : ℝ≥0) :
    IsCompact {F : C(I, Plane) | LipschitzWith K F ∧ F 1 - F 0 ∈ D ∧ range F ⊆ s} := by
  let A := {F : I →ᵇ Plane | LipschitzWith K F ∧ F 1 - F 0 ∈ D ∧ range F ⊆ s}
  have hEval (t : I) : Continuous fun F : I →ᵇ Plane => F t :=
    (BoundedContinuousFunction.lipschitz_eval_const t).continuous
  have hL : IsClosed {F : I →ᵇ Plane | LipschitzWith K F} := by
    suffices he : {F : I →ᵇ Plane | LipschitzWith K F} =
        ⋂ t : I, ⋂ u : I, {F : I →ᵇ Plane | dist (F t) (F u) ≤ (K : ℝ) * dist t u} by
      rw [he]
      exact isClosed_iInter fun t => isClosed_iInter fun u => isClosed_le ((hEval t).dist (hEval u)) continuous_const
    ext F
    simp only [mem_ofPred_eq, mem_iInter]
    exact ⟨fun h => h.dist_le_mul, LipschitzWith.of_dist_le_mul⟩
  have hS : IsClosed {F : I →ᵇ Plane | range F ⊆ s} := by
    suffices he : {F : I →ᵇ Plane | range F ⊆ s} = ⋂ t : I, {F : I →ᵇ Plane | F t ∈ s} by
      rw [he]
      exact isClosed_iInter fun t => hs.isClosed.preimage (hEval t)
    ext F
    simp only [mem_ofPred_eq, mem_iInter, range_subset_iff]
  have hA : IsClosed A := hL.inter ((hD.preimage ((hEval 1).sub (hEval 0))).inter hS)
  have hEq : UniformEquicontinuous (fun F : A => (F.val : I → Plane)) :=
    LipschitzWith.uniformEquicontinuous _ K fun F => F.property.1
  have hComp : IsCompact A := BoundedContinuousFunction.arzela_ascoli₂ s hs A hA
    (fun F t hF => hF.2.2 (mem_range_self t)) hEq.equicontinuous
  let e := ContinuousMap.equivBoundedOfCompact I Plane
  apply (ContinuousMap.isUniformEmbedding_equivBoundedOfCompact I Plane).isEmbedding.isCompact_iff.mpr
  have he : e '' {F : C(I, Plane) | LipschitzWith K F ∧ F 1 - F 0 ∈ D ∧ range F ⊆ s} = A := by
    ext F
    constructor
    · rintro ⟨G, hG, rfl⟩
      exact hG
    · intro hF
      exact ⟨e.symm F, hF, e.apply_symm_apply F⟩
  change IsCompact (e '' _)
  rwa [he]

/-- Closed plane paths with a common Lipschitz bound and compact carrier
form a compact subset of the uniform path space. -/
theorem isCompact_planarClosedLipschitzPaths {s : Set Plane} (hs : IsCompact s) (K : ℝ≥0) :
    IsCompact {F : C(I, Plane) | LipschitzWith K F ∧ F 0 = F 1 ∧ range F ⊆ s} := by
  have he (x y : Plane) : y - x ∈ ({0} : Set Plane) ↔ x = y := by
    rw [mem_singleton_iff, sub_eq_zero, eq_comm]
  simpa only [he] using
    isCompact_planarLipschitzPaths_of_displacement hs (isClosed_singleton (x := (0 : Plane))) K

private theorem continuous_planeSegmentEval (ω : Plane → Plane →L[ℝ] ℝ) (hω : Continuous ω) :
    Continuous fun p : Plane × Plane => planeSegmentEval p.1 p.2 ω := by
  let f (p : Plane × Plane) (t : ℝ) := ω (p.1 + t • (p.2 - p.1)) (p.2 - p.1)
  have hf : Continuous f.uncurry := by
    dsimp only [f, Function.uncurry]
    fun_prop
  exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hf 0 1

private theorem continuous_dyadicPolygonEval_paths (ω : Plane → Plane →L[ℝ] ℝ) (hω : Continuous ω)
    (m : ℕ) : Continuous fun F : C(I, Plane) =>
      dyadicPolygonEval (fun t : ℝ => F (projIcc 0 1 zero_le_one t)) m ω := by
  change Continuous fun F : C(I, Plane) => ∑ j ∈ Finset.range (2 ^ m),
    planeSegmentEval (F (projIcc 0 1 zero_le_one ((j : ℝ) / 2 ^ m)))
      (F (projIcc 0 1 zero_le_one (((j + 1 : ℕ) : ℝ) / 2 ^ m))) ω
  apply continuous_finsetSum
  intro j _
  exact (continuous_planeSegmentEval ω hω).comp ((continuous_eval_const _).prodMk (continuous_eval_const _))

/-- Uniform convergence with a common path Lipschitz bound gives weak
convergence of the one-form integrals on compactly supported smooth tests. -/
theorem tendsto_planePathOneFormEval_of_uniform {F : ℕ → C(I, Plane)} {G : C(I, Plane)}
    (hF : Tendsto F atTop (𝓝 G)) {K : ℝ≥0} (hLip : ∀ n, LipschitzWith K (F n))
    (hG : LipschitzWith K G) {ω : Plane → Plane →L[ℝ] ℝ} (hω : ContDiff ℝ 1 ω)
    (hωS : HasCompactSupport ω) :
    Tendsto (fun n => planePathOneFormEval (F n) ω) atTop (𝓝 (planePathOneFormEval G ω)) := by
  obtain ⟨M, hM⟩ := hωS.exists_bound_of_continuous hω.continuous
  obtain ⟨L, hωLip⟩ := ContDiff.lipschitzWith_of_hasCompactSupport hωS hω one_ne_zero
  let p (H : C(I, Plane)) (m : ℕ) := dyadicPolygonEval (fun t : ℝ => H (projIcc 0 1 zero_le_one t)) m ω
  let C : ℝ := 2 * (L : ℝ) * (K : ℝ)^2
  have hErr (H : C(I, Plane)) (hH : LipschitzWith K H) (m : ℕ) :
      dist (p H m) (planePathOneFormEval H ω) ≤ C / (2 : ℝ)^m := by
    have hInt : IntervalIntegrable (planePathVelocity H) volume 0 1 :=
      ⟨integrable_planePathVelocity hH, by simp⟩
    rw [dist_eq_norm, planePathOneFormEval, ← intervalIntegral.integral_of_le zero_le_one]
    exact norm_dyadicPolygonEval_sub_integral_le (lipschitzWith_pathExtension hH)
      (ae_hasDerivAt_planePathVelocity hH) hInt hωLip hM m
  have hPow : Tendsto (fun m : ℕ => (1 / 2 : ℝ)^m) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  have hSmall : Tendsto (fun m : ℕ => C / (2 : ℝ)^m) atTop (𝓝 0) := by
    simpa only [mul_zero, div_pow, one_pow, mul_one_div] using hPow.const_mul C
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨m, hm⟩ := (hSmall.eventually_lt_const (show 0 < ε / 3 by positivity)).exists
  have hP := ((continuous_dyadicPolygonEval_paths ω hω.continuous m).tendsto G).comp hF
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hP (ε / 3) (by positivity)
  refine ⟨N, fun n hn => ?_⟩
  have hFErr := hErr (F n) (hLip n) m
  have hGErr := hErr G hG m
  have hN' : dist (p (F n) m) (p G m) < ε / 3 := hN n hn
  rw [dist_comm] at hFErr
  calc
    _ ≤ dist (planePathOneFormEval (F n) ω) (p (F n) m) + dist (p (F n) m) (planePathOneFormEval G ω) :=
      dist_triangle _ _ _
    _ ≤ dist (planePathOneFormEval (F n) ω) (p (F n) m) + (dist (p (F n) m) (p G m) +
        dist (p G m) (planePathOneFormEval G ω)) := add_le_add_right (dist_triangle _ _ _) _
    _ < ε := by linarith

/-- Length of a planar path is lower semicontinuous in the uniform path space. -/
theorem lowerSemicontinuous_planarPathLength :
    LowerSemicontinuous (fun F : C(I, Plane) => eVariationOn F univ) := by
  unfold eVariationOn
  apply lowerSemicontinuous_iSup
  intro p
  apply Continuous.lowerSemicontinuous
  exact continuous_finsetSum _ fun i _ => (continuous_eval_const _).edist (continuous_eval_const _)

private theorem norm_closedPlanePathOneFormEval_le {F : C(I, Plane)} {K L : ℝ≥0}
    (hF : LipschitzWith K F) (hc : F 0 = F 1) {ω : Plane → Plane →L[ℝ] ℝ}
    (hω : LipschitzWith L ω) {A : ℝ} (hA : ∀ p, ‖ω p‖ ≤ A) :
    ‖planePathOneFormEval F ω‖ ≤ (L : ℝ) * (K : ℝ)^2 := by
  have hI : IntervalIntegrable (planePathVelocity F) volume 0 1 := ⟨integrable_planePathVelocity hF, by simp⟩
  have h0 : projIcc (0 : ℝ) 1 zero_le_one 0 = (0 : I) := Subtype.ext (by simp [projIcc])
  have h1 : projIcc (0 : ℝ) 1 zero_le_one 1 = (1 : I) := Subtype.ext (by simp [projIcc])
  have h := norm_form_velocity_sub_endpoint_le zero_le_one (lipschitzWith_pathExtension hF)
    hω hA (ae_hasDerivAt_planePathVelocity hF) hI
  rw [planePathOneFormEval, ← intervalIntegral.integral_of_le zero_le_one]
  simpa only [pathExtension, h0, h1, hc, sub_self, map_zero, sub_zero, one_pow, mul_one] using h

/-- Termwise uniform convergence of length-ranked loops whose short terms are closed preserves
the series of evaluations on any smooth compactly supported one-form. -/
theorem tendsto_tsum_planePathOneFormEval_of_ranked_eventually_closed {F : ℕ → ℕ → C(I, Plane)} {G : ℕ → C(I, Plane)}
    {R : ℝ≥0} (hF : ∀ n j : ℕ, LipschitzWith (R / (j + 1 : ℝ≥0)) (F n j))
    {N : ℕ} (hClosed : ∀ n j : ℕ, N ≤ j → F n j 0 = F n j 1)
    (hG : ∀ j : ℕ, LipschitzWith (R / (j + 1 : ℝ≥0)) (G j))
    (hCoord : ∀ j, Tendsto (fun n => F n j) atTop (𝓝 (G j)))
    {ω : Plane → Plane →L[ℝ] ℝ} (hω : ContDiff ℝ 1 ω) (hωS : HasCompactSupport ω) :
    Tendsto (fun n => ∑' j, planePathOneFormEval (F n j) ω) atTop
      (𝓝 (∑' j, planePathOneFormEval (G j) ω)) := by
  obtain ⟨A, hA⟩ := hωS.exists_bound_of_continuous hω.continuous
  obtain ⟨L, hL⟩ := ContDiff.lipschitzWith_of_hasCompactSupport hωS hω one_ne_zero
  let M (j : ℕ) : ℝ := (L : ℝ) * (R : ℝ)^2 * (1 / (j + 1 : ℝ)^2)
  have hM : Summable M := by
    have hs := Real.summable_one_div_nat_pow.mpr (by decide : 1 < 2)
    have hs' := hs.comp_injective (i := Nat.succ) Nat.succ_injective
    simpa only [M, Function.comp_apply, Nat.cast_succ] using hs'.mul_left ((L : ℝ) * (R : ℝ)^2)
  let P (j : ℕ) : ℝ := if N ≤ j then M j else A * (R : ℝ)
  have hP : Summable P := (summable_congr_atTop (eventually_atTop.mpr
    ⟨N, fun j hj => ite_eq_left hj⟩)).mpr hM
  apply tendsto_tsum_of_dominated_convergence hP
    (fun j => tendsto_planePathOneFormEval_of_uniform (hCoord j) (fun n => hF n j) (hG j) hω hωS)
  refine Eventually.of_forall fun n j => ?_
  by_cases hj : N ≤ j
  · have he := norm_closedPlanePathOneFormEval_le (hF n j) (hClosed n j hj) hL hA
    simpa only [P, ite_eq_left hj, M, NNReal.coe_div, NNReal.coe_add, NNReal.coe_natCast,
      NNReal.coe_one, div_pow, mul_one_div, mul_div_assoc] using he
  · have hFR : LipschitzWith R (F n j) :=
      (hF n j).weaken (div_le_self zero_le (le_add_of_nonneg_left zero_le))
    have hLength : (eVariationOn (F n j) univ).toReal ≤ (R : ℝ) := by
      have he := eVariationOn_Icc_le_of_lipschitz (lipschitzWith_pathExtension hFR) 0 1
      rw [eVariationOn_pathExtension, sub_zero, ENNReal.ofReal_one, mul_one] at he
      exact ENNReal.toReal_mono ENNReal.coe_ne_top he
    have hA₀ : 0 ≤ A := (norm_nonneg (ω 0)).trans (hA 0)
    change ‖planePathOneFormEval (F n j) ω‖ ≤ if N ≤ j then M j else A * (R : ℝ)
    rw [ite_eq_right hj, Real.norm_eq_abs]
    exact (abs_planePathOneFormEval_le_length hFR hA).trans (mul_le_mul_of_nonneg_left hLength hA₀)

/-- Termwise uniform convergence of length-ranked closed loops preserves
the series of evaluations on any smooth compactly supported one-form. -/
theorem tendsto_tsum_planePathOneFormEval_of_ranked {F : ℕ → ℕ → C(I, Plane)} {G : ℕ → C(I, Plane)}
    {R : ℝ≥0} (hF : ∀ n j : ℕ, LipschitzWith (R / (j + 1 : ℝ≥0)) (F n j) ∧ F n j 0 = F n j 1)
    (hG : ∀ j : ℕ, LipschitzWith (R / (j + 1 : ℝ≥0)) (G j))
    (hCoord : ∀ j, Tendsto (fun n => F n j) atTop (𝓝 (G j)))
    {ω : Plane → Plane →L[ℝ] ℝ} (hω : ContDiff ℝ 1 ω) (hωS : HasCompactSupport ω) :
    Tendsto (fun n => ∑' j, planePathOneFormEval (F n j) ω) atTop
      (𝓝 (∑' j, planePathOneFormEval (G j) ω)) :=
  tendsto_tsum_planePathOneFormEval_of_ranked_eventually_closed (fun n j => (hF n j).1)
    (N := 0) (fun n j _ => (hF n j).2) hG hCoord hω hωS

set_option maxHeartbeats 650000 in
/-- Ranked path families with closed endpoint-displacement conditions and
closed short paths have a coordinatewise limit along a subsequence, with a
bound on total length and convergence of the summed boundary actions. -/
theorem exists_subseq_planarLoopFamilies_of_displacement {s D : Set Plane} (hs : IsCompact s) (hD : IsClosed D)
    (F : ℕ → ℕ → C(I, Plane)) {R : ℝ≥0}
    (hF : ∀ n j : ℕ, LipschitzWith (R / (j + 1 : ℝ≥0)) (F n j) ∧ F n j 1 - F n j 0 ∈ D ∧ range (F n j) ⊆ s)
    {N : ℕ} (hClosed : ∀ n j : ℕ, N ≤ j → F n j 0 = F n j 1)
    {B : ℕ → ℝ≥0∞} {b : ℝ≥0∞} (hB : Tendsto B atTop (𝓝 b))
    (hLength : ∀ n, ∑' j, eVariationOn (F n j) univ ≤ B n) :
    ∃ (G : ℕ → C(I, Plane)) (k : ℕ → ℕ), StrictMono k ∧
      (∀ j : ℕ, LipschitzWith (R / (j + 1 : ℝ≥0)) (G j) ∧ G j 1 - G j 0 ∈ D ∧ range (G j) ⊆ s) ∧
      (∀ j, Tendsto (fun n => F (k n) j) atTop (𝓝 (G j))) ∧ (∑' j, eVariationOn (G j) univ) ≤ b ∧
      ∀ ω : Plane → Plane →L[ℝ] ℝ, ContDiff ℝ 1 ω → HasCompactSupport ω →
        Tendsto (fun n => ∑' j, planePathOneFormEval (F (k n) j) ω) atTop
          (𝓝 (∑' j, planePathOneFormEval (G j) ω)) := by
  let A (j : ℕ) := {H : C(I, Plane) | LipschitzWith (R / (j + 1 : ℝ≥0)) H ∧ H 1 - H 0 ∈ D ∧ range H ⊆ s}
  have hA : IsCompact (Set.pi univ A) := isCompact_univ_pi fun j => isCompact_planarLipschitzPaths_of_displacement hs hD _
  obtain ⟨G, hG, k, hk, hT⟩ := hA.tendsto_subseq (x := F) (fun n j _ => hF n j)
  have hG' (j : ℕ) := hG j (mem_univ j)
  have hCoord (j : ℕ) : Tendsto (fun n => F (k n) j) atTop (𝓝 (G j)) := tendsto_pi_nhds.mp hT j
  refine ⟨G, k, hk, hG', hCoord, ?_, ?_⟩
  · rw [ENNReal.tsum_eq_iSup_sum]
    apply iSup_le
    intro J
    let lengthSum (H : ℕ → C(I, Plane)) := ∑ j ∈ J, eVariationOn (H j) univ
    have hClosed : LowerSemicontinuous lengthSum := by
      apply lowerSemicontinuous_sum
      intro j _
      exact lowerSemicontinuous_planarPathLength.comp (continuous_apply j)
    have hPair : Tendsto (fun n => (F (k n), B (k n))) atTop (𝓝 (G, b)) :=
      hT.prodMk_nhds (hB.comp hk.tendsto_atTop)
    have hFin (n : ℕ) : lengthSum (F (k n)) ≤ B (k n) := by
      change (∑ j ∈ J, eVariationOn (F (k n) j) univ) ≤ B (k n)
      exact (ENNReal.sum_le_tsum (f := fun j => eVariationOn (F (k n) j) univ) J).trans (hLength (k n))
    let S := {p : (ℕ → C(I, Plane)) × ℝ≥0∞ | lengthSum p.1 ≤ p.2}
    have hS : IsClosed S := hClosed.isClosed_epigraph
    have hMem (n : ℕ) : (F (k n), B (k n)) ∈ S := hFin n
    change lengthSum G ≤ b
    exact hS.mem_of_tendsto (x := (G, b)) hPair (Eventually.of_forall hMem)
  · intro ω hω hωS
    exact tendsto_tsum_planePathOneFormEval_of_ranked_eventually_closed (F := fun n => F (k n))
      (fun n j => (hF (k n) j).1) (fun n j hj => hClosed (k n) j hj) (fun j => (hG' j).1) hCoord hω hωS

/-- A length-ranked sequence of bounded planar loop families has a
subsequence with a countable loop limit. The limit preserves the upper
total length bound and the sum of the weak boundary actions. -/
theorem exists_subseq_planarClosedLoopFamilies {s : Set Plane} (hs : IsCompact s)
    (F : ℕ → ℕ → C(I, Plane)) {R : ℝ≥0}
    (hF : ∀ n j : ℕ, LipschitzWith (R / (j + 1 : ℝ≥0)) (F n j) ∧ F n j 0 = F n j 1 ∧ range (F n j) ⊆ s)
    {B : ℕ → ℝ≥0∞} {b : ℝ≥0∞} (hB : Tendsto B atTop (𝓝 b))
    (hLength : ∀ n, ∑' j, eVariationOn (F n j) univ ≤ B n) :
    ∃ (G : ℕ → C(I, Plane)) (k : ℕ → ℕ), StrictMono k ∧
      (∀ j : ℕ, LipschitzWith (R / (j + 1 : ℝ≥0)) (G j) ∧ G j 0 = G j 1 ∧ range (G j) ⊆ s) ∧
      (∀ j, Tendsto (fun n => F (k n) j) atTop (𝓝 (G j))) ∧ (∑' j, eVariationOn (G j) univ) ≤ b ∧
      ∀ ω : Plane → Plane →L[ℝ] ℝ, ContDiff ℝ 1 ω → HasCompactSupport ω →
        Tendsto (fun n => ∑' j, planePathOneFormEval (F (k n) j) ω) atTop
          (𝓝 (∑' j, planePathOneFormEval (G j) ω)) := by
  have he (x y : Plane) : y - x ∈ ({0} : Set Plane) ↔ x = y := by
    rw [mem_singleton_iff, sub_eq_zero, eq_comm]
  obtain ⟨G, k, hk, hG, hC, hL, hEval⟩ := exists_subseq_planarLoopFamilies_of_displacement
    hs (isClosed_singleton (x := (0 : Plane))) F (fun n j => by simpa only [he] using hF n j)
    (N := 0) (fun n j _ => (hF n j).2.1) hB hLength
  exact ⟨G, k, hk, fun j => by simpa only [he] using hG j, hC, hL, hEval⟩

end MinMax.FlatTorus
