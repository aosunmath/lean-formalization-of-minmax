import Mathlib.Analysis.Normed.Group.Basic
import Mathlib.Topology.MetricSpace.Pseudo.Pi

/-!
# The sup-metric cube and its boundary

In finite product coordinates, the closed unit ball is the centered cube
and the unit sphere is the union of its coordinate faces.
-/

namespace MinMax

open Metric Set

/-- The closed unit ball in the sup metric is the product of the centered
unit intervals. -/
theorem closedBall_pi_real_zero_one (J : Type*) [Fintype J] :
    closedBall (0 : J → ℝ) 1 = {x | ∀ j, x j ∈ Icc (-1 : ℝ) 1} := by
  ext x
  rw [mem_closedBall, dist_pi_le_iff zero_le_one]
  simp only [Pi.zero_apply, Real.dist_eq, sub_zero, abs_le, mem_ofPred_eq, mem_Icc]

/-- The sphere of the sup metric consists of those cube points with at
least one coordinate on a face. -/
theorem sphere_pi_real_zero_one (J : Type*) [Fintype J] :
    sphere (0 : J → ℝ) 1 = {x | (∀ j, x j ∈ Icc (-1 : ℝ) 1) ∧ ∃ j, x j = -1 ∨ x j = 1} := by
  have hAbs (r : ℝ) : |r| = 1 ↔ r = -1 ∨ r = 1 := by
    rw [abs_eq (by norm_num : (0 : ℝ) ≤ 1), or_comm]
  ext x
  rw [mem_sphere, dist_pi_eq_iff zero_lt_one]
  simp only [Pi.zero_apply, Real.dist_eq, sub_zero, abs_le, hAbs, mem_ofPred_eq, mem_Icc, and_comm]

instance (d : ℕ) : Nonempty (sphere (0 : Fin (d + 1) → ℝ) 1) := by
  refine ⟨⟨fun _ => 1, ?_⟩⟩
  rw [sphere_pi_real_zero_one]
  exact ⟨fun _ => ⟨by norm_num, le_rfl⟩, 0, Or.inr rfl⟩

end MinMax
