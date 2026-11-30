import MinMax.FlatTorus.TorusLevelSplice

/-!
# Cut levels with zero boundary mass

A single level can avoid the atoms of countably many pushed-forward
finite measures while still satisfying the weighted cutoff estimate.
-/

namespace MinMax.FlatTorus

open MeasureTheory Set Topology
open scoped ENNReal

variable {basis : LatticeBasis}

theorem frontier_torusLevelCut_subset (ψ : C(Torus basis, ℝ)) (t : ℝ) :
    frontier {x | t < ψ x} ⊆ {x | ψ x = t} := by
  let S := {x | t < ψ x}
  have hOpen : IsOpen S := isOpen_lt continuous_const ψ.continuous
  have hClosed : IsClosed {x | t ≤ ψ x} := isClosed_le continuous_const ψ.continuous
  have hSub : closure S ⊆ {x | t ≤ ψ x} := closure_minimal (fun x h => (show t < ψ x from h).le) hClosed
  intro x hx
  change x ∈ closure S \ interior S at hx
  rw [hOpen.interior_eq] at hx
  exact le_antisymm (le_of_not_gt hx.2) (hSub hx.1)

/-- In a prescribed interval with sufficiently small integral mismatch,
choose a weighted cut whose frontier is null for a countable family of
finite measures. -/
theorem exists_torusSpliceCutoffs_level_null_frontiers
    {J : Type*} [Countable J] (ν : J → Measure (Torus basis)) [∀ j, IsFiniteMeasure (ν j)]
    (ψ : C(Torus basis, ℝ)) (hψ : ψ ∈ differentiableTestAlgebra basis)
    (w : Torus basis → ℝ) (hw : Integrable w (latticeArea basis)) (hw₀ : ∀ x, 0 ≤ w x)
    {a b B L M : ℝ} (hB : 0 < B) (hL₀ : 0 ≤ L)
    (hL : ∀ x, ‖testDerivative ψ x‖ ≤ L) (hD : ∀ y, |deriv Real.smoothTransition y| ≤ M)
    (hMismatch : (∫ x, w x ∂latticeArea basis) < B * (b - a)) :
    ∃ t ∈ Icc a b, (∀ j, (ν j) (frontier {x | t < ψ x}) = 0) ∧
      HasTorusSpliceCutoffs w {x | t < ψ x} (M * L * B) := by
  let N := ⋃ j : J, {t : ℝ | 0 < (ν j) {x | ψ x = t}}
  have hCount : N.Countable :=
    countable_iUnion fun j => Measure.countable_meas_level_set_pos (μ := ν j) ψ.continuous.measurable
  obtain ⟨t, ht, htN, hCut⟩ := exists_torusSpliceCutoffs_level ψ hψ w hw hw₀ hB hL₀ hL hD
    hMismatch (N := N) (hCount.measure_zero volume)
  refine ⟨t, ht, fun j => measure_mono_null (frontier_torusLevelCut_subset ψ t) ?_, hCut⟩
  exact le_antisymm (le_of_not_gt (fun h => htN (mem_iUnion.mpr ⟨j, h⟩))) (by positivity)

/-- A smooth middle-level cut can be chosen with zero frontier mass for
all the given finite measures and a weighted cutoff cost linear in the
integral mismatch threshold. -/
theorem exists_torus_middleLevelCut_constant_null_frontiers
    {J : Type*} [Countable J] (ν : J → Measure (Torus basis)) [∀ j, IsFiniteMeasure (ν j)]
    (ψ : C(Torus basis, ℝ)) (hψ : ψ ∈ differentiableTestAlgebra basis) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (w : Torus basis → ℝ) (_ : Integrable w (latticeArea basis))
      (_ : ∀ x, 0 ≤ w x) (B : ℝ) (_ : 0 < B) (_ : (∫ x, w x ∂latticeArea basis) < B / 2),
      ∃ t ∈ Icc (1 / 4 : ℝ) (3 / 4), (∀ j, (ν j) (frontier {x | t < ψ x}) = 0) ∧
        HasTorusSpliceCutoffs w {x | t < ψ x} (C * B) := by
  let d : C(Torus basis, Plane →L[ℝ] ℝ) :=
    ⟨testDerivative ψ, continuous_testDerivative
      (show ContDiff ℝ 1 (fun p : Plane => ψ (p : Torus basis)) from hψ)⟩
  obtain ⟨M, hM₀, hM⟩ := exists_abs_deriv_smoothTransition_le
  refine ⟨M * ‖d‖, mul_nonneg hM₀ (norm_nonneg d), fun w hw hw₀ B hB hMass => ?_⟩
  exact exists_torusSpliceCutoffs_level_null_frontiers ν ψ hψ w hw hw₀ hB (norm_nonneg d)
    d.norm_coe_le_norm hM (by linarith)

end MinMax.FlatTorus
