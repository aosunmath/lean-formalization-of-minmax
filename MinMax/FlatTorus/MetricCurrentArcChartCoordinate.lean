import MinMax.FlatTorus.MetricCurrentArcRestriction

/-! # Real coordinates on bi-Lipschitz arc pieces -/

namespace MinMax.MetricCurrent

open Function Set unitInterval
open scoped NNReal

variable {X : Type*} [MetricSpace X]

/-- On a parameter subset where a Lipschitz arc has a quantitative lower
distance bound, its inverse parameter extends to a scalar Lipschitz test
on the ambient space, with values in the unit interval. -/
theorem exists_arcInverse_lipschitzTest (γ : I → X) (S : Set I)
    (m : ℝ) (hm : 0 < m)
    (h : ∀ s ∈ S, ∀ t ∈ S, m * dist s t ≤ dist (γ s) (γ t)) :
    ∃ β : LipschitzTest X, (∀ x, β x ∈ Icc (0 : ℝ) 1) ∧
      ∀ t ∈ S, β (γ t) = (t : ℝ) := by
  classical
  let D := γ '' S
  have hPick (y : D) : ∃ t ∈ S, γ t = y.val := y.property
  choose r hrS hr using hPick
  let f (x : X) : ℝ := if hx : x ∈ D then (r ⟨x, hx⟩ : ℝ) else 0
  let L : ℝ≥0 := ⟨m⁻¹, inv_nonneg.mpr hm.le⟩
  have hF : LipschitzOnWith L f D := by
    apply LipschitzOnWith.of_dist_le_mul
    intro x hx y hy
    dsimp only [f]
    rw [dite_eq_left hx, dite_eq_left hy]
    have hBound := h (r ⟨x, hx⟩) (hrS ⟨x, hx⟩) (r ⟨y, hy⟩) (hrS ⟨y, hy⟩)
    rw [hr, hr] at hBound
    change m * dist (r ⟨x, hx⟩ : ℝ) (r ⟨y, hy⟩ : ℝ) ≤ dist x y at hBound
    exact (le_inv_mul_iff₀ hm).mpr (by simpa only [mul_comm] using hBound)
  obtain ⟨g, hg, hEq⟩ := hF.extend_real
  let β : LipschitzTest X :=
    ⟨fun x => min (max (g x) 0) 1, L, (hg.max_const 0).min_const 1⟩
  refine ⟨β, fun x => ⟨le_min (le_max_right _ _) zero_le_one, min_le_right _ _⟩, ?_⟩
  intro t ht
  have hy : γ t ∈ D := mem_image_of_mem γ ht
  have hp := h (r ⟨γ t, hy⟩) (hrS ⟨γ t, hy⟩) t ht
  rw [hr, dist_self] at hp
  have hrEq : r ⟨γ t, hy⟩ = t := by
    have hDist : dist (r ⟨γ t, hy⟩) t = 0 := by
      apply le_antisymm _ dist_nonneg
      by_contra! hPos
      exact (not_lt_of_ge hp) (mul_pos hm hPos)
    exact dist_eq_zero.mp hDist
  have hgEq : g (γ t) = (t : ℝ) := by
    rw [← hEq hy]
    simp only [f, dite_eq_left hy, hrEq]
  change min (max (g (γ t)) 0) 1 = (t : ℝ)
  rw [hgEq, max_eq_left t.property.1, min_eq_left t.property.2]

end MinMax.MetricCurrent
