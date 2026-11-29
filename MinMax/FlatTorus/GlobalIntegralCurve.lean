import Mathlib.Analysis.ODE.Basic
import Mathlib.Analysis.ODE.ExistUnique

/-!
# Global integral curves of bounded Lipschitz fields

On each bounded time interval, the bound on the vector field supplies a
valid Picard–Lindelöf radius. Uniqueness on overlapping intervals joins
these curves into a solution defined for all real times.
-/

namespace MinMax.FlatTorus

open Filter Metric Set Topology
open scoped NNReal

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

set_option maxHeartbeats 1250000 in
/-- A bounded globally Lipschitz autonomous field has an integral curve
through each point defined for every real time. -/
theorem exists_globalIntegralCurve_of_bounded_lipschitz
    (F : E → E) {K L : ℝ≥0} (hF : LipschitzWith K F) (hBound : ∀ x, ‖F x‖ ≤ L) (x : E) :
    ∃ γ : ℝ → E, γ 0 = x ∧ IsIntegralCurve γ (fun _ => F) := by
  let r (n : ℕ) : ℝ := (n : ℝ) + 1
  have hr (n : ℕ) : 0 < r n := by dsimp [r]; positivity
  let J (n : ℕ) := Ioo (-r n) (r n)
  have hZero (n : ℕ) : 0 ∈ J n := ⟨neg_lt_zero.mpr (hr n), hr n⟩
  have hMon : Monotone J := by
    intro a b hab t ht
    have hR : r a ≤ r b := by
      dsimp [r]
      exact add_le_add (by exact_mod_cast hab) le_rfl
    exact ⟨(neg_le_neg hR).trans_lt ht.1, ht.2.trans_le hR⟩
  have hLocal (n : ℕ) : ∃ α : ℝ → E, α 0 = x ∧ ∀ t ∈ J n, HasDerivAt α (F (α t)) t := by
    let t₀ : Icc (-r n) (r n) := ⟨0, Ioo_subset_Icc_self (hZero n)⟩
    let a : ℝ≥0 := L * (n + 1)
    have hl : IsPicardLindelof (fun _ => F) t₀ x a 0 L K := by
      refine ⟨fun _ _ => hF.lipschitzOnWith, fun _ _ => continuous_const.continuousOn,
        fun _ _ y _ => hBound y, ?_⟩
      change (L : ℝ) * max (r n - 0) (0 - -r n) ≤ (a : ℝ) - 0
      simp only [sub_zero, zero_sub, neg_neg, max_self, a, NNReal.coe_mul, NNReal.coe_add,
        NNReal.coe_natCast, NNReal.coe_one, r, le_refl]
    obtain ⟨α, hα, hDeriv⟩ := hl.exists_eq_forall_mem_Icc_hasDerivWithinAt₀
    exact ⟨α, hα, fun t ht =>
      (hDeriv t (Ioo_subset_Icc_self ht)).hasDerivAt (Icc_mem_nhds ht.1 ht.2)⟩
  choose α hα hDeriv using hLocal
  have hOverlap (a b : ℕ) (hab : a ≤ b) : EqOn (α a) (α b) (J a) := by
    apply ODE_solution_unique_of_mem_Ioo (v := fun _ => F) (s := fun _ => univ)
      (fun _ _ => hF.lipschitzOnWith) (hZero a)
    · exact fun t ht => ⟨hDeriv a t ht, mem_univ _⟩
    · exact fun t ht => ⟨hDeriv b t (hMon hab ht), mem_univ _⟩
    · exact (hα a).trans (hα b).symm
  let j (t : ℝ) : ℕ := ⌈|t|⌉₊
  have hj (t : ℝ) : t ∈ J (j t) :=
    abs_lt.mp ((Nat.le_ceil |t|).trans_lt (lt_add_one _))
  let γ (t : ℝ) := α (j t) t
  have hSame (n : ℕ) (t : ℝ) (ht : t ∈ J n) : γ t = α n t := by
    rcases le_total (j t) n with h | h
    · exact hOverlap (j t) n h (hj t)
    · exact (hOverlap n (j t) h ht).symm
  refine ⟨γ, hα (j 0), fun t => ?_⟩
  have hEq : γ =ᶠ[𝓝 t] α (j t) :=
    Filter.mem_of_superset (isOpen_Ioo.mem_nhds (hj t)) fun y hy => hSame (j t) y hy
  have h := (hDeriv (j t) t (hj t)).congr_of_eventuallyEq hEq
  rw [← hSame (j t) t (hj t)] at h
  exact h

end MinMax.FlatTorus
