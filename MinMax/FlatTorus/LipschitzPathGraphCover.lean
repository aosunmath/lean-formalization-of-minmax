import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Topology.MetricSpace.Lipschitz
import Mathlib.Topology.MetricSpace.Pseudo.Defs

/-!
# Covering the regular part of a Lipschitz path by graphs

Where the derivative in a chosen coordinate is nonzero, a quantitative
lower slope bound on a short parameter interval makes the other coordinate
a Lipschitz function of the first. Countably many rational intervals suffice.
-/

namespace MinMax.FlatTorus

open Filter Function Metric Set Topology
open scoped NNReal

private theorem exists_local_lower_slope_bound {f : ℝ → ℝ} {t : ℝ} (ht : deriv f t ≠ 0) :
    ∃ (δ ε : ℝ), 0 < δ ∧ 0 < ε ∧
      ∀ s, dist s t < δ → ε * dist s t ≤ dist (f s) (f t) := by
  have hDiff : DifferentiableAt ℝ f t := by
    by_contra h
    exact ht (deriv_zero_of_not_differentiableAt h)
  let ε := |deriv f t| / 2
  have hε : 0 < ε := half_pos (abs_pos.mpr ht)
  have hT := (hasDerivAt_iff_tendsto_slope.mp hDiff.hasDerivAt).abs
  have hSmall : ε < |deriv f t| := by dsimp [ε]; linarith [abs_pos.mpr ht]
  have hN : ∀ᶠ s in 𝓝[≠] t, ε < |slope f t s| := hT.eventually (Ioi_mem_nhds hSmall)
  have hA := eventually_nhdsWithin_iff.mp hN
  obtain ⟨δ, hδ, hBall⟩ := Metric.mem_nhds_iff.mp hA
  refine ⟨δ, ε, hδ, hε, fun s hs => ?_⟩
  by_cases hst : s = t
  · simp [hst]
  have hSlope := hBall hs (by simpa using hst)
  rw [slope_def_field, abs_div] at hSlope
  simpa only [Real.dist_eq] using ((lt_div_iff₀ (abs_pos.mpr (sub_ne_zero.mpr hst))).mp hSlope).le

set_option maxHeartbeats 1000000 in
/-- If the second component of a path is Lipschitz, every point where the
first component has nonzero derivative belongs to one of countably many
Lipschitz graphs over that first component. -/
theorem exists_countable_lipschitz_graph_cover_of_deriv_ne_zero
    (f g : ℝ → ℝ) (K : ℝ≥0) (hLip : LipschitzWith K g) :
    ∃ γ : ℕ × ℚ × ℚ → ℝ → ℝ, (∀ i, ∃ L : ℝ≥0, LipschitzWith L (γ i)) ∧
      ∀ t, deriv f t ≠ 0 → ∃ i, γ i (f t) = g t := by
  classical
  let B := ℕ × ℚ × ℚ
  let ε (n : ℕ) : ℝ := 1 / ((n : ℝ) + 1)
  have hε (n : ℕ) : 0 < ε n := by dsimp [ε]; positivity
  let E (i : B) := {t : ℝ | t ∈ Ioo (i.2.1 : ℝ) (i.2.2 : ℝ) ∧
    (i.2.2 : ℝ) - (i.2.1 : ℝ) < ε i.1 ∧
    ∀ s, dist s t < ε i.1 → ε i.1 * dist s t ≤ dist (f s) (f t)}
  have hLocal (i : B) {s t : ℝ} (hs : s ∈ E i) (ht : t ∈ E i) :
      ε i.1 * dist s t ≤ dist (f s) (f t) := by
    apply ht.2.2
    rw [Real.dist_eq, abs_lt]
    exact ⟨by linarith [hs.1.1, ht.1.2, ht.2.1], by linarith [hs.1.2, ht.1.1, ht.2.1]⟩
  have hInjective (i : B) : InjOn f (E i) := by
    intro s hs t ht he
    have h := hLocal i hs ht
    rw [he, dist_self] at h
    exact dist_le_zero.mp (nonpos_of_mul_nonpos_right h (hε i.1))
  let L (i : B) : ℝ≥0 := ⟨(K : ℝ) / ε i.1, div_nonneg K.coe_nonneg (hε _).le⟩
  have hGraph (i : B) : ∃ γ : ℝ → ℝ, LipschitzWith (L i) γ ∧
      ∀ t ∈ E i, γ (f t) = g t := by
    let F (x : ℝ) : ℝ := if hx : x ∈ f '' E i then g (Classical.choose hx) else 0
    have hF (t : ℝ) (ht : t ∈ E i) : F (f t) = g t := by
      have hi : f t ∈ f '' E i := mem_image_of_mem f ht
      have hChoose := Classical.choose_spec hi
      dsimp only [F]
      rw [dite_eq_left hi, hInjective i hChoose.1 ht hChoose.2]
    have hFLip : LipschitzOnWith (L i) F (f '' E i) := by
      apply LipschitzOnWith.of_dist_le_mul
      rintro _ ⟨s, hs, rfl⟩ _ ⟨t, ht, rfl⟩
      rw [hF s hs, hF t ht]
      refine (hLip.dist_le_mul s t).trans ?_
      have h := (le_div_iff₀ (hε i.1)).mpr (by simpa [mul_comm] using hLocal i hs ht)
      exact (mul_le_mul_of_nonneg_left h K.coe_nonneg).trans_eq (by change _ = (↑K / ε i.1) * _; ring)
    obtain ⟨γ, hγ, hEqual⟩ := hFLip.extend_real
    exact ⟨γ, hγ, fun t ht => (hEqual (mem_image_of_mem f ht)).symm.trans (hF t ht)⟩
  choose γ hγ hAgrees using hGraph
  refine ⟨γ, fun i => ⟨L i, hγ i⟩, fun t ht => ?_⟩
  obtain ⟨δ, c, hδ, hc, hLower⟩ := exists_local_lower_slope_bound ht
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt (lt_min hδ hc)
  have hnd : ε n < δ := hn.trans_le (min_le_left _ _)
  have hnc : ε n ≤ c := hn.le.trans (min_le_right _ _)
  obtain ⟨a, ha, hat⟩ := exists_rat_btwn (show t - ε n / 3 < t by linarith [hε n])
  obtain ⟨b, htb, hb⟩ := exists_rat_btwn (show t < t + ε n / 3 by linarith [hε n])
  let i : B := (n, a, b)
  refine ⟨i, hAgrees i t ⟨⟨hat, htb⟩, ?_, ?_⟩⟩
  · change (b : ℝ) - (a : ℝ) < ε n
    linarith [hε n]
  · intro s hs
    exact (mul_le_mul_of_nonneg_right hnc dist_nonneg).trans (hLower s (hs.trans hnd))

end MinMax.FlatTorus
