import MinMax.VolumeSpectrum.QuaternaryPrefixes
import MinMax.VolumeSpectrum.DiscreteRefinementLimit
import Mathlib.Topology.Path

/-!
# Continuous paths from quaternary parameter meshes

Compatible values on successively refined quaternary meshes converge to a
continuous path, even though rounding a parameter to its left mesh vertex is
not itself continuous.
-/

namespace MinMax

open Filter Topology
open scoped unitInterval

/-- Dividing a level-`n + m` parameter index by the number of its level-`m`
descendants recovers the level-`n` index. -/
theorem quaternaryParameterIndex_add_div_pow_four (n m : ℕ) (t : I) :
    quaternaryParameterIndex (n + m) t / 4 ^ m = quaternaryParameterIndex n t := by
  induction m with
  | zero => simp
  | succ m ih =>
      calc
        quaternaryParameterIndex (n + (m + 1)) t / 4 ^ (m + 1) =
            (quaternaryParameterIndex (n + (m + 1)) t / 4) / 4 ^ m := by
              rw [pow_succ, Nat.mul_comm, Nat.div_div_eq_div_mul]
        _ = quaternaryParameterIndex (n + m) t / 4 ^ m := by
              rw [show n + (m + 1) = (n + m) + 1 by omega,
                quaternaryParameterIndex_succ_div_four]
        _ = quaternaryParameterIndex n t := ih

/-- Rounded values at two parameters closer than one level-`n` mesh interval
are equal or adjacent, hence obey the adjacent-vertex error bound. -/
private theorem dist_quaternaryRounded_le_of_dist_lt {Y : Type*} [PseudoMetricSpace Y]
    (g : ℕ → ℕ → Y) (E : ℕ → ℝ)
    (hAdjacent : ∀ n k, k < 4 ^ n → dist (g n k) (g n (k + 1)) ≤ E n)
    (n : ℕ) (s t : I) (hst : dist s t < 1 / (4 : ℝ) ^ n) :
    dist (g n (quaternaryParameterIndex n s))
      (g n (quaternaryParameterIndex n t)) ≤ E n := by
  let i := quaternaryParameterIndex n s
  let j := quaternaryParameterIndex n t
  have hij : i ≤ j + 1 := by
    simpa [i, j] using quaternaryParameterIndex_le_succ_of_dist_lt n s t hst
  have hji : j ≤ i + 1 := by
    simpa [i, j, dist_comm] using
      quaternaryParameterIndex_le_succ_of_dist_lt n t s (by simpa [dist_comm] using hst)
  change dist (g n i) (g n j) ≤ E n
  by_cases hEq : i = j
  · rw [hEq, dist_self]
    exact dist_nonneg.trans (hAdjacent n 0 (by positivity))
  · rcases (show i = j + 1 ∨ j = i + 1 by omega) with hij' | hji'
    · rw [hij', dist_comm]
      apply hAdjacent
      have := quaternaryParameterIndex_le n s
      dsimp [i, j] at hij' ⊢
      omega
    · rw [hji']
      apply hAdjacent
      have := quaternaryParameterIndex_le n t
      dsimp [i, j] at hji' ⊢
      omega

/-- Compatible quaternary vertex maps in a complete metric space converge to
a continuous path with the prescribed endpoints. The path remains within the
coarse/fine error `E n` of every rounded level-`n` value. -/
theorem exists_path_of_quaternary_meshes {Y : Type*} [MetricSpace Y] [CompleteSpace Y]
    (g : ℕ → ℕ → Y) (E : ℕ → ℝ) (y₀ y₁ : Y)
    (hE : Tendsto E atTop (𝓝 0))
    (hAdjacent : ∀ n k, k < 4 ^ n → dist (g n k) (g n (k + 1)) ≤ E n)
    (hRefine : ∀ n m t, dist (g n (quaternaryParameterIndex n t))
      (g (n + m) (quaternaryParameterIndex (n + m) t)) ≤ E n)
    (hZero : ∀ n, g n 0 = y₀) (hOne : ∀ n, g n (4 ^ n) = y₁) :
    ∃ γ : Path y₀ y₁, ∀ n t,
      dist (g n (quaternaryParameterIndex n t)) (γ t) ≤ E n := by
  let F (n : ℕ) (t : I) := g n (quaternaryParameterIndex n t)
  have hCauchy (t : I) : CauchySeq (fun n => F n t) := by
    apply Metric.cauchySeq_iff.mpr
    intro ε hε
    obtain ⟨N, hN⟩ := eventually_atTop.mp (hE.eventually_lt_const hε)
    refine ⟨N, fun m hm n hn => ?_⟩
    rcases le_total m n with hmn | hnm
    · have hmn' := hRefine m (n - m) t
      rw [Nat.add_sub_of_le hmn] at hmn'
      exact hmn'.trans_lt (hN m hm)
    · rw [dist_comm]
      have hnm' := hRefine n (m - n) t
      rw [Nat.add_sub_of_le hnm] at hnm'
      exact hnm'.trans_lt (hN n hn)
  have hLim (t : I) : ∃ y, Tendsto (fun n => F n t) atTop (𝓝 y) :=
    cauchySeq_tendsto_of_complete (hCauchy t)
  choose f hf using hLim
  have hTail (n : ℕ) (t : I) : dist (F n t) (f t) ≤ E n := by
    have hShift : Tendsto (fun m => F (m + n) t) atTop (𝓝 (f t)) :=
      (hf t).comp (tendsto_add_atTop_nat n)
    have hMem : f t ∈ Metric.closedBall (F n t) (E n) := by
      apply Metric.isClosed_closedBall.mem_of_tendsto hShift
      filter_upwards [] with m
      apply Metric.mem_closedBall.mpr
      simpa only [dist_comm, Nat.add_comm] using hRefine n m t
    simpa only [Metric.mem_closedBall, dist_comm] using hMem
  have hUniform : UniformContinuous f := by
    apply Metric.uniformContinuous_iff.mpr
    intro ε hε
    have hThreeE : Tendsto (fun n => 3 * E n) atTop (𝓝 0) := by
      simpa using hE.const_mul 3
    obtain ⟨n, hn⟩ := (hThreeE.eventually_lt_const hε).exists
    refine ⟨1 / (4 : ℝ) ^ n, by positivity, fun s t hst => ?_⟩
    have hRounded : dist (F n s) (F n t) ≤ E n :=
      dist_quaternaryRounded_le_of_dist_lt g E hAdjacent n s t hst
    have h₁ := dist_triangle (f s) (F n s) (f t)
    have h₂ := dist_triangle (F n s) (F n t) (f t)
    rw [dist_comm (f s) (F n s)] at h₁
    exact (show dist (f s) (f t) ≤ 3 * E n by
      linarith only [h₁, h₂, hTail n s, hTail n t, hRounded]).trans_lt hn
  have hfZero : f 0 = y₀ := by
    apply tendsto_nhds_unique (hf 0)
    simp [F, hZero]
  have hfOne : f 1 = y₁ := by
    apply tendsto_nhds_unique (hf 1)
    simp [F, hOne]
  let γ : Path y₀ y₁ := ⟨⟨f, hUniform.continuous⟩, hfZero, hfOne⟩
  exact ⟨γ, fun n t => hTail n t⟩

/-- A closed constraint containing every admissible mesh vertex also contains
the entire limiting path. -/
theorem exists_path_of_quaternary_meshes_mem_closed {Y : Type*}
    [MetricSpace Y] [CompleteSpace Y]
    (g : ℕ → ℕ → Y) (E : ℕ → ℝ) (y₀ y₁ : Y)
    (hE : Tendsto E atTop (𝓝 0))
    (hAdjacent : ∀ n k, k < 4 ^ n → dist (g n k) (g n (k + 1)) ≤ E n)
    (hRefine : ∀ n m t, dist (g n (quaternaryParameterIndex n t))
      (g (n + m) (quaternaryParameterIndex (n + m) t)) ≤ E n)
    (hZero : ∀ n, g n 0 = y₀) (hOne : ∀ n, g n (4 ^ n) = y₁)
    (S : Set Y) (hS : IsClosed S)
    (hVertex : ∀ n k, k ≤ 4 ^ n → g n k ∈ S) :
    ∃ γ : Path y₀ y₁,
      (∀ n t, dist (g n (quaternaryParameterIndex n t)) (γ t) ≤ E n) ∧
      ∀ t, γ t ∈ S := by
  obtain ⟨γ, hClose⟩ := exists_path_of_quaternary_meshes
    g E y₀ y₁ hE hAdjacent hRefine hZero hOne
  refine ⟨γ, hClose, fun t => ?_⟩
  have hTend : Tendsto (fun n : ℕ => g n (quaternaryParameterIndex n t))
      atTop (𝓝 (γ t)) := by
    apply tendsto_iff_dist_tendsto_zero.mpr
    exact squeeze_zero (fun _ => dist_nonneg) (fun n => hClose n t) hE
  exact hS.mem_of_tendsto hTend (Eventually.of_forall fun n =>
    hVertex n (quaternaryParameterIndex n t) (quaternaryParameterIndex_le n t))

end MinMax
