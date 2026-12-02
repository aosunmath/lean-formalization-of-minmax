import MinMax.FlatTorus.LatticePolygon

/-! # Embedded graph parametrizations in the Euclidean plane -/

namespace MinMax.FlatTorus

open Function Metric
open scoped NNReal

/-- A graph over one of the orthonormal coordinate axes. -/
noncomputable def planeGraphPoint (i : Fin 2) (g : ℝ → ℝ) (x : ℝ) : Plane :=
  WithLp.toLp 2 fun j => if j = i then x else g x

theorem planeGraphPoint_base (i : Fin 2) (g : ℝ → ℝ) (x : ℝ) :
    planeGraphPoint i g x i = x := by simp [planeGraphPoint]

theorem planeGraphPoint_eq (i : Fin 2) (g : ℝ → ℝ) {p : Plane}
    (hp : p (1 - i) = g (p i)) : planeGraphPoint i g (p i) = p := by
  ext j
  by_cases h : j = i
  · subst j
    exact planeGraphPoint_base i g (p i)
  · have hj : j = 1 - i := by fin_cases i <;> fin_cases j <;> simp_all
    change (if j = i then p i else g (p i)) = p j
    rw [ite_eq_right h, hj, hp]

theorem injective_planeGraphPoint (i : Fin 2) (g : ℝ → ℝ) : Injective (planeGraphPoint i g) := by
  intro x y h
  simpa only [planeGraphPoint_base] using congrArg (fun p : Plane => p i) h

/-- A Lipschitz graph has a Lipschitz embedding over its base coordinate. -/
theorem exists_lipschitzWith_planeGraphPoint (i : Fin 2) {g : ℝ → ℝ} {K : ℝ≥0}
    (h : LipschitzWith K g) : ∃ L : ℝ≥0, LipschitzWith L (planeGraphPoint i g) := by
  let K' := max 1 K
  have hK' : LipschitzWith K' (fun t : ℝ => fun j : Fin 2 => if j = i then t else g t) := by
    apply LipschitzWith.of_dist_le_mul
    intro u v
    apply (dist_pi_le_iff (mul_nonneg K'.coe_nonneg dist_nonneg)).mpr
    intro j
    by_cases he : j = i
    · simp only [ite_eq_left he]
      exact le_mul_of_one_le_left dist_nonneg (le_max_left 1 K)
    · simp only [ite_eq_right he]
      exact (h.dist_le_mul u v).trans (mul_le_mul_of_nonneg_right (le_max_right 1 K) dist_nonneg)
  exact ⟨_, (PiLp.lipschitzWith_toLp 2 (fun _ : Fin 2 => ℝ)).comp hK'⟩

end MinMax.FlatTorus
