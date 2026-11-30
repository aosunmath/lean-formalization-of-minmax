import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.ContinuousMap.Defs

/-!
# Continuous limits of discrete parameter refinements

Values on successive finite parameter meshes can converge to a continuous
family even when the chosen extensions on each mesh are discontinuous.
-/

namespace MinMax

open Filter Topology

/-- Compatible finite meshes with decreasing neighbor and refinement bounds
give a uniformly continuous family in a complete metric space. The limit at
each parameter stays within the geometric tail bound of a nearby vertex. -/
theorem exists_continuous_limit_of_discrete_refinements {X Y : Type*}
    [PseudoMetricSpace X] [MetricSpace Y] [CompleteSpace Y]
    (vertices : ℕ → Finset X) (radius : ℕ → ℝ) (value : ℕ → X → Y) (C : ℝ)
    (hRadius : ∀ n, 0 < radius n)
    (hNet : ∀ n x, ∃ a ∈ vertices n, dist a x < radius n)
    (hNeighbors : ∀ n a, a ∈ vertices n → ∀ b, b ∈ vertices n →
      dist a b < 3 * radius n → dist (value n a) (value n b) ≤ C / 2 ^ n)
    (hRefine : ∀ n a, a ∈ vertices n → ∀ b, b ∈ vertices (n + 1) →
      dist a b < radius n + radius (n + 1) →
      dist (value n a) (value (n + 1) b) ≤ C / 2 / 2 ^ n) :
    ∃ f : C(X, Y), UniformContinuous f ∧ ∀ n x, ∃ a ∈ vertices n,
      dist a x < radius n ∧ dist (value n a) (f x) ≤ C / 2 ^ n := by
  classical
  choose a ha hax using hNet
  let F (n : ℕ) (x : X) := value n (a n x)
  have hStep (x : X) (n : ℕ) : dist (F n x) (F (n + 1) x) ≤ C / 2 / 2 ^ n := by
    apply hRefine n _ (ha n x) _ (ha (n + 1) x)
    exact (dist_triangle _ x _).trans_lt (add_lt_add (hax n x)
      ((dist_comm x _).trans_lt (hax (n + 1) x)))
  have hLim (x : X) : ∃ y, Tendsto (fun n => F n x) atTop (𝓝 y) :=
    cauchySeq_tendsto_of_complete (cauchySeq_of_le_geometric_two (hStep x))
  choose f hf using hLim
  have hTail (n : ℕ) (x : X) : dist (F n x) (f x) ≤ C / 2 ^ n :=
    dist_le_of_le_geometric_two_of_tendsto (hStep x) (hf x) n
  have hCont : UniformContinuous f := by
    apply Metric.uniformContinuous_iff.mpr
    intro ε hε
    have hDecay : Tendsto (fun n : ℕ => C / (2 : ℝ) ^ n) atTop (𝓝 0) := by
      simpa only [← div_eq_mul_inv, inv_pow, mul_zero] using
        (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : 0 ≤ (2 : ℝ)⁻¹)
          (by norm_num : (2 : ℝ)⁻¹ < 1)).const_mul C
    obtain ⟨n, hn⟩ := (hDecay.eventually_lt_const (by linarith : 0 < ε / 3)).exists
    refine ⟨radius n, hRadius n, fun x y hxy => ?_⟩
    have hNear : dist (a n x) (a n y) < 3 * radius n := by
      have h₁ := dist_triangle (a n x) x (a n y)
      have h₂ := dist_triangle x y (a n y)
      rw [dist_comm y (a n y)] at h₂
      linarith only [h₁, h₂, hxy, hax n x, hax n y]
    have hVertex := hNeighbors n _ (ha n x) _ (ha n y) hNear
    have h₁ := dist_triangle (f x) (F n x) (f y)
    have h₂ := dist_triangle (F n x) (F n y) (f y)
    rw [dist_comm (f x) (F n x)] at h₁
    exact calc
      _ ≤ C / 2 ^ n + (C / 2 ^ n + C / 2 ^ n) := by
        change dist (F n x) (F n y) ≤ C / 2 ^ n at hVertex
        linarith only [h₁, h₂, hTail n x, hTail n y, hVertex]
      _ < ε := by linarith only [hn]
  exact ⟨⟨f, hCont.continuous⟩, hCont, fun n x => ⟨a n x, ha n x, hax n x, hTail n x⟩⟩

end MinMax
