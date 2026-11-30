import MinMax.FlatTorus.TorusLevelSplice

/-!
# Covers by small cut regions on a flat torus

For each radius the torus has a fixed finite family of smooth functions
that can be cut at levels between one quarter and three quarters.
The regions cover the torus and each lies in a prescribed ball.
-/

namespace MinMax.FlatTorus

open Filter MeasureTheory Metric Set
open scoped Topology

variable {basis : LatticeBasis}

/-- A smooth periodic function admits cuts at middle levels with weighted
interface cost linear in the mismatch threshold. -/
theorem exists_torus_middleLevelCut_constant (ψ : C(Torus basis, ℝ))
    (hψ : ψ ∈ differentiableTestAlgebra basis) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (w : Torus basis → ℝ) (_ : Integrable w (latticeArea basis))
      (_ : ∀ x, 0 ≤ w x) (B : ℝ) (_ : 0 < B) (_ : (∫ x, w x ∂latticeArea basis) < B / 2),
      ∃ t ∈ Icc (1 / 4 : ℝ) (3 / 4), HasTorusSpliceCutoffs w {y | t < ψ y} (C * B) := by
  let d : C(Torus basis, Plane →L[ℝ] ℝ) :=
    ⟨testDerivative ψ, continuous_testDerivative
      (show ContDiff ℝ 1 (fun p : Plane => ψ (p : Torus basis)) from hψ)⟩
  obtain ⟨M, hM₀, hM⟩ := exists_abs_deriv_smoothTransition_le
  refine ⟨M * ‖d‖, mul_nonneg hM₀ (norm_nonneg d), fun w hw hw₀ B hB hMass => ?_⟩
  obtain ⟨t, ht, _, hCut⟩ := exists_torusSpliceCutoffs_level ψ hψ w hw hw₀
    (a := 1 / 4) (b := 3 / 4) (B := B) (M := M) (L := ‖d‖) hB (norm_nonneg d)
    d.norm_coe_le_norm hM (by linarith) (N := ∅) (by simp)
  exact ⟨t, ht, hCut⟩

/-- At any spatial scale the torus admits a finite cut cover with weighted
cutoff costs linear in the integral mismatch threshold. The centers and
cost coefficients are chosen before the mismatch weight. -/
theorem exists_finite_torusCutCover {r : ℝ} (hr : 0 < r) :
    ∃ (s : Finset (Torus basis)) (C : Torus basis → ℝ),
      (∀ x ∈ s, 0 ≤ C x) ∧
      ∀ (w : Torus basis → ℝ) (_ : Integrable w (latticeArea basis)) (_ : ∀ x, 0 ≤ w x)
        (B : ℝ) (_ : 0 < B) (_ : (∫ x, w x ∂latticeArea basis) < B / 2),
      ∃ A : Torus basis → Set (Torus basis),
        (∀ x ∈ s, ball x (r / 2) ⊆ A x ∧ A x ⊆ ball x r ∧ MeasurableSet (A x) ∧
          HasTorusSpliceCutoffs w (A x) (C x * B)) ∧
        (⋃ x ∈ s, A x) = univ := by
  classical
  have hCover : (univ : Set (Torus basis)) ⊆ ⋃ x, ball x (r / 2) := fun x _ =>
    mem_iUnion.mpr ⟨x, mem_ball_self (half_pos hr)⟩
  obtain ⟨s, hs⟩ := isCompact_univ.elim_finite_subcover (fun x : Torus basis => ball x (r / 2))
    (fun _ => isOpen_ball) hCover
  have hPre (x : Torus basis) :=
    exists_differentiableCutoff (K := closedBall x (r / 2)) (U := ball x r)
      (isCompact_closedBall x (r / 2)) isOpen_ball (closedBall_subset_ball (half_lt_self hr))
  choose ψ hψ hSupp hOne _ using hPre
  choose C hC hCutConstant using fun x => exists_torus_middleLevelCut_constant (ψ x) (hψ x)
  refine ⟨s, C, fun x _ => hC x, ?_⟩
  intro w hw hw₀ B hB hMass
  choose t ht hCut using fun x => hCutConstant x w hw hw₀ B hB hMass
  let A (x : Torus basis) := {y | t x < ψ x y}
  have hSub (x : Torus basis) : ball x (r / 2) ⊆ A x := by
    intro y hy
    have hy' := hOne x (ball_subset_closedBall hy)
    change ψ x y = 1 at hy'
    change t x < ψ x y
    rw [hy']
    exact (ht x).2.trans_lt (by norm_num)
  refine ⟨A, fun x _ => ⟨hSub x, ?_, measurableSet_lt measurable_const (ψ x).continuous.measurable,
    hCut x⟩, eq_univ_of_univ_subset ?_⟩
  · intro y hy
    apply hSupp x
    apply subset_tsupport
    change ψ x y ≠ 0
    exact ((by linarith [(ht x).1] : 0 ≤ t x).trans_lt hy).ne'
  · intro y hy
    obtain ⟨x, hx⟩ := mem_iUnion.mp (hs hy)
    obtain ⟨hxs, hxy⟩ := mem_iUnion.mp hx
    exact mem_iUnion.mpr ⟨x, mem_iUnion.mpr ⟨hxs, hSub x hxy⟩⟩

end MinMax.FlatTorus
