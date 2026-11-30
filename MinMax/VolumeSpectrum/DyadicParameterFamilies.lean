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

theorem quaternaryRefinedIndex_le (n m k j : ℕ) (hk : k < 4 ^ n) (hj : j ≤ 4 ^ m) :
    4 ^ m * k + j ≤ 4 ^ (n + m) := by
  calc
    _ ≤ 4 ^ m * k + 4 ^ m := add_le_add le_rfl hj
    _ = 4 ^ m * (k + 1) := by rw [Nat.mul_add, mul_one]
    _ ≤ 4 ^ (n + m) := by
      rw [pow_add, Nat.mul_comm (4 ^ n)]
      exact Nat.mul_le_mul_left _ (Nat.succ_le_of_lt hk)

/-- Bounds for a prefix inside one parent block imply the adjacent and
coarse-to-fine bounds for rounded parameter vertices. -/
theorem quaternaryMesh_estimates_of_internal_block {Y : Type*} [PseudoMetricSpace Y]
    (g : ℕ → ℕ → Y) (E : ℕ → ℝ) (y₁ : Y)
    (hE : ∀ n, 0 ≤ E n) (hOne : ∀ n, g n (4 ^ n) = y₁)
    (hBlock : ∀ n m k j : ℕ, k < 4 ^ n → j ≤ 4 ^ m →
      dist (g n k) (g (n + m) (4 ^ m * k + j)) ≤ E n) :
    (∀ n k, k < 4 ^ n → dist (g n k) (g n (k + 1)) ≤ E n) ∧
    ∀ n m t, dist (g n (quaternaryParameterIndex n t))
      (g (n + m) (quaternaryParameterIndex (n + m) t)) ≤ E n := by
  constructor
  · intro n k hk
    simpa only [Nat.add_zero, pow_zero, one_mul] using hBlock n 0 k 1 hk le_rfl
  · intro n m t
    let k := quaternaryParameterIndex n t
    let j := quaternaryParameterIndex (n + m) t
    let q : ℕ := 4 ^ m
    have hk : k ≤ 4 ^ n := quaternaryParameterIndex_le n t
    have hj : j ≤ 4 ^ (n + m) := quaternaryParameterIndex_le (n + m) t
    have hParent : j / q = k := quaternaryParameterIndex_add_div_pow_four n m t
    have hIndex : 4 ^ m * k + j % q = j := by
      change q * k + j % q = j
      rw [← hParent, Nat.add_comm]
      exact Nat.mod_add_div _ _
    change dist (g n k) (g (n + m) j) ≤ E n
    rcases lt_or_eq_of_le hk with hlt | heq
    · have ht : j % q ≤ q := (Nat.mod_lt _ (by dsimp [q]; positivity)).le
      simpa only [hIndex] using hBlock n m k (j % q) hlt ht
    · have hPow : 4 ^ m * k = 4 ^ (n + m) := by rw [heq, pow_add, Nat.mul_comm]
      have hjEq : j = 4 ^ (n + m) := by omega
      rw [heq, hjEq, hOne n, hOne (n + m), dist_self]
      exact hE n

/-- A family of compatible quaternary meshes has a jointly continuous
limit when its vertices vary continuously in the auxiliary parameter. -/
theorem exists_continuous_family_of_uniformly_compatible_quaternary_meshes
    {X Y : Type*} [TopologicalSpace X] [MetricSpace Y] [CompleteSpace Y]
    (g : ℕ → ℕ → X → Y) (E : X → ℕ → ℝ) (y₀ y₁ : X → Y)
    (hg : ∀ n k, k ≤ 4 ^ n → Continuous (g n k))
    (hE : ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ x, E x n < ε)
    (hAdj : ∀ x n k, k < 4 ^ n → dist (g n k x) (g n (k + 1) x) ≤ E x n)
    (hRefine : ∀ x n m t, dist (g n (quaternaryParameterIndex n t) x)
      (g (n + m) (quaternaryParameterIndex (n + m) t) x) ≤ E x n)
    (h₀ : ∀ x n, g n 0 x = y₀ x) (h₁ : ∀ x n, g n (4 ^ n) x = y₁ x) :
    ∃ p : C(X × I, Y), (∀ x, p (x, 0) = y₀ x ∧ p (x, 1) = y₁ x) ∧
      ∀ x n t, dist (g n (quaternaryParameterIndex n t) x) (p (x, t)) ≤ E x n := by
  classical
  have hLimit (x : X) : Tendsto (E x) atTop (𝓝 0) := by
    apply tendsto_order.mpr
    constructor
    · intro a ha
      exact Eventually.of_forall fun n => ha.trans_le (dist_nonneg.trans (hAdj x n 0 (by positivity)))
    · intro a ha
      exact (hE a ha).mono fun _ hn => hn x
  have hPath (x : X) : ∃ γ : Path (y₀ x) (y₁ x), ∀ n t,
      dist (g n (quaternaryParameterIndex n t) x) (γ t) ≤ E x n :=
    exists_path_of_quaternary_meshes (fun n k => g n k x) (E x) (y₀ x) (y₁ x)
      (hLimit x) (hAdj x) (hRefine x) (h₀ x) (h₁ x)
  choose γ hγ using hPath
  let p (z : X × I) := γ z.1 z.2
  have hContinuous : Continuous p := by
    rw [continuous_iff_continuousAt]
    intro z
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    obtain ⟨n, hn⟩ := (hE (ε / 5) (by positivity)).exists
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
      _ ≤ E w.1 n + (dist (g n (quaternaryParameterIndex n w.2) w.1) (g n k w.1) +
          dist (g n k w.1) (p z)) := by
        rw [dist_comm (p w)]
        exact add_le_add (hγ w.1 n w.2) (dist_triangle _ _ _)
      _ ≤ E w.1 n + (E w.1 n + (dist (g n k w.1) (g n k z.1) + E z.1 n)) := by
        exact add_le_add le_rfl (add_le_add (dist_quaternaryRounded_le_of_dist_lt
          (fun n k => g n k w.1) (E w.1) (hAdj w.1) n w.2 z.2 hT)
          ((dist_triangle _ _ _).trans (add_le_add le_rfl (hγ z.1 n z.2))))
      _ < ε := by linarith only [hn w.1, hn z.1, hNear, hε]
  exact ⟨⟨p, hContinuous⟩, fun x => ⟨(γ x).source, (γ x).target⟩, hγ⟩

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
  refine exists_continuous_family_of_uniformly_compatible_quaternary_meshes
    g (fun _ => E) y₀ y₁ hg ?_ hAdj hRefine h₀ h₁
  intro ε hε
  exact (hE.eventually_lt_const hε).mono fun _ hn _ => hn

end MinMax
