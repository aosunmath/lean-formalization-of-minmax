import MinMax.VolumeSpectrum.DyadicParameterPath

/-!
# Joint continuity of paths from compatible meshes

With an error bound independent of the auxiliary parameter, continuity of
each mesh vertex in that parameter yields continuity of the resulting paths
on the product with the unit interval.
-/

namespace MinMax

open Filter Metric Set Topology
open scoped unitInterval

/-- A family of compatible quaternary meshes has a jointly continuous
limit when its vertices vary continuously in the auxiliary parameter. -/
theorem exists_continuous_family_of_quaternary_meshes
    {X Y : Type*} [TopologicalSpace X] [MetricSpace Y] [CompleteSpace Y]
    (g : ℕ → ℕ → X → Y) (E : ℕ → ℝ) (y₀ y₁ : X → Y)
    (hg : ∀ n k, k ≤ 4 ^ n → Continuous (g n k))
    (hE : Tendsto E atTop (𝓝 0))
    (hAdj : ∀ x n k, k < 4 ^ n → dist (g n k x) (g n (k + 1) x) ≤ E n)
    (hRefine : ∀ x n m t, dist (g n (quaternaryParameterIndex n t) x)
      (g (n + m) (quaternaryParameterIndex (n + m) t) x) ≤ E n)
    (h₀ : ∀ x n, g n 0 x = y₀ x) (h₁ : ∀ x n, g n (4 ^ n) x = y₁ x) :
    ∃ p : C(X × I, Y), (∀ x, p (x, 0) = y₀ x ∧ p (x, 1) = y₁ x) ∧
      ∀ x n t, dist (g n (quaternaryParameterIndex n t) x) (p (x, t)) ≤ E n := by
  classical
  have hPath (x : X) : ∃ γ : Path (y₀ x) (y₁ x), ∀ n t,
      dist (g n (quaternaryParameterIndex n t) x) (γ t) ≤ E n :=
    exists_path_of_quaternary_meshes (fun n k => g n k x) E (y₀ x) (y₁ x)
      hE (hAdj x) (hRefine x) (h₀ x) (h₁ x)
  choose γ hγ using hPath
  let p (z : X × I) := γ z.1 z.2
  have hContinuous : Continuous p := by
    rw [continuous_iff_continuousAt]
    intro z
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    obtain ⟨n, hn⟩ := (hE.eventually_lt_const (show 0 < ε / 5 by positivity)).exists
    let k := quaternaryParameterIndex n z.2
    have hK : k ≤ 4 ^ n := quaternaryParameterIndex_le n z.2
    have hX : Tendsto (fun w : X × I => g n k w.1) (𝓝 z) (𝓝 (g n k z.1)) :=
      ((hg n k hK).comp continuous_fst).continuousAt
    have hTime : ∀ᶠ w : X × I in 𝓝 z, dist w.2 z.2 < 1 / (4 : ℝ) ^ n :=
      (Metric.tendsto_nhds.mp (continuous_snd.continuousAt : Tendsto Prod.snd (𝓝 z) (𝓝 z.2))) _ (by positivity)
    filter_upwards [Metric.tendsto_nhds.mp hX (ε / 5) (by positivity), hTime] with w hNear hT
    calc
      dist (p w) (p z) ≤ dist (p w) (g n (quaternaryParameterIndex n w.2) w.1) +
        dist (g n (quaternaryParameterIndex n w.2) w.1) (p z) := dist_triangle _ _ _
      _ ≤ E n + (dist (g n (quaternaryParameterIndex n w.2) w.1) (g n k w.1) +
          dist (g n k w.1) (p z)) := by
        rw [dist_comm (p w)]
        exact add_le_add (hγ w.1 n w.2) (dist_triangle _ _ _)
      _ ≤ E n + (E n + (dist (g n k w.1) (g n k z.1) + E n)) := by
        exact add_le_add le_rfl (add_le_add (dist_quaternaryRounded_le_of_dist_lt
          (fun n k => g n k w.1) E (hAdj w.1) n w.2 z.2 hT)
          ((dist_triangle _ _ _).trans (add_le_add le_rfl (hγ z.1 n z.2))))
      _ < ε := by linarith only [hn, hNear, hε]
  exact ⟨⟨p, hContinuous⟩, fun x => ⟨(γ x).source, (γ x).target⟩, hγ⟩

end MinMax
