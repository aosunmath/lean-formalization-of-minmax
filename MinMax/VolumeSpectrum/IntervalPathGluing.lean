import Mathlib.Topology.LocallyFinite
import Mathlib.Topology.Path
import Mathlib.Topology.CompactOpen

/-!
# Gluing paths on an interval mesh

Paths on adjacent closed mesh intervals agree at the shared endpoint.
The resulting continuous map has the stated value on each interval.
-/

namespace MinMax

open Set
open scoped unitInterval

/-- Every point of the unit interval lies in a closed edge of the uniform mesh. -/
theorem exists_unitInterval_mesh_edge {N : ℕ} (hN : 0 < N) (t : I) :
    ∃ k : Fin N, (k.val : ℝ) ≤ (N : ℝ) * (t : ℝ) ∧
      (N : ℝ) * (t : ℝ) ≤ (k.val : ℝ) + 1 := by
  let y := (N : ℝ) * (t : ℝ)
  have hy : 0 ≤ y := mul_nonneg (Nat.cast_nonneg _) t.property.1
  have hTop : y ≤ (N : ℝ) := mul_le_of_le_one_right (Nat.cast_nonneg _) t.property.2
  by_cases hLast : ⌊y⌋₊ < N
  · refine ⟨⟨⌊y⌋₊, hLast⟩, Nat.floor_le hy, (Nat.lt_floor_add_one y).le⟩
  · have hFloor : (N : ℝ) ≤ (⌊y⌋₊ : ℝ) := by exact_mod_cast le_of_not_gt hLast
    refine ⟨⟨N - 1, by omega⟩, ?_⟩
    have hCast : ((N - 1 : ℕ) : ℝ) + 1 = (N : ℝ) := by
      exact_mod_cast Nat.sub_add_cancel hN
    change ((N - 1 : ℕ) : ℝ) ≤ y ∧ y ≤ ((N - 1 : ℕ) : ℝ) + 1
    exact ⟨by linarith [Nat.floor_le hy], hTop.trans_eq hCast.symm⟩

/-- Finitely many edge paths with matching vertex values glue on the unit
interval with the prescribed linear parametrization on each edge. -/
theorem exists_continuous_glue_interval_paths {Y : Type*} [TopologicalSpace Y]
    {N : ℕ} (hN : 0 < N) (v : ℕ → Y) (p : ∀ k : Fin N, Path (v k.val) (v (k.val + 1))) :
    ∃ f : C(I, Y), f 0 = v 0 ∧ f 1 = v N ∧ ∀ (k : Fin N) (t : I), (k.val : ℝ) ≤ (N : ℝ) * (t : ℝ) →
      (N : ℝ) * (t : ℝ) ≤ (k.val : ℝ) + 1 →
      f t = p k (projIcc 0 1 zero_le_one ((N : ℝ) * (t : ℝ) - k.val)) := by
  classical
  let S (k : Fin N) := {t : I | (k.val : ℝ) ≤ (N : ℝ) * (t : ℝ) ∧
    (N : ℝ) * (t : ℝ) ≤ (k.val : ℝ) + 1}
  let E (k : Fin N) (t : I) := p k (projIcc 0 1 zero_le_one ((N : ℝ) * (t : ℝ) - k.val))
  have hClosed (k : Fin N) : IsClosed (S k) := by
    have hT : Continuous (fun t : I => (N : ℝ) * (t : ℝ)) := continuous_const.mul continuous_subtype_val
    exact (isClosed_le continuous_const hT).inter (isClosed_le hT continuous_const)
  have hCont (k : Fin N) : Continuous (E k) := by
    have hT : Continuous (fun t : I => (N : ℝ) * (t : ℝ) + -(k.val : ℝ)) :=
      (continuous_const.mul continuous_subtype_val).add continuous_const
    simpa only [E, sub_eq_add_neg, Function.comp_def] using
      (p k).continuous.comp (continuous_projIcc.comp hT)
  have hCover (t : I) : ∃ k : Fin N, t ∈ S k := exists_unitInterval_mesh_edge hN t
  have hAgree_lt (i j : Fin N) (t : I) (hi : t ∈ S i) (hj : t ∈ S j) (hij : i < j) : E i t = E j t := by
    have hNat : i.val + 1 ≤ j.val := Nat.succ_le_of_lt hij
    have hReal : (i.val : ℝ) + 1 ≤ (j.val : ℝ) := by exact_mod_cast hNat
    have hOrder : (j.val : ℝ) ≤ (i.val : ℝ) + 1 := hj.1.trans hi.2
    have hEq : (j.val : ℝ) = (i.val : ℝ) + 1 := hOrder.antisymm hReal
    have hTime : (N : ℝ) * (t : ℝ) = (j.val : ℝ) :=
      (hi.2.trans_eq hEq.symm).antisymm hj.1
    have hRight : (N : ℝ) * (t : ℝ) - (i.val : ℝ) = 1 := by rw [hTime, hEq]; ring
    have hLeft : (N : ℝ) * (t : ℝ) - (j.val : ℝ) = 0 := sub_eq_zero.mpr hTime
    have hIndex : j.val = i.val + 1 := by exact_mod_cast hEq
    change p i (projIcc 0 1 zero_le_one ((N : ℝ) * (t : ℝ) - i.val)) =
      p j (projIcc 0 1 zero_le_one ((N : ℝ) * (t : ℝ) - j.val))
    rw [hRight, hLeft, projIcc_right, projIcc_left]
    exact (p i).target.trans ((congrArg v hIndex.symm).trans (p j).source.symm)
  have hAgree (i j : Fin N) (t : I) (hi : t ∈ S i) (hj : t ∈ S j) : E i t = E j t := by
    rcases lt_trichotomy i j with hl | he | hg
    · exact hAgree_lt i j t hi hj hl
    · subst j
      rfl
    · exact (hAgree_lt j i t hj hi hg).symm
  choose k hk using hCover
  let f (t : I) := E (k t) t
  have hOn (j : Fin N) (t : I) (ht : t ∈ S j) : f t = E j t := hAgree (k t) j t (hk t) ht
  have hFull : ⋃ j, S j = univ := univ_subset_iff.mp (fun t _ => mem_iUnion.mpr ⟨k t, hk t⟩)
  have hContinuous : Continuous f := (locallyFinite_of_finite S).continuous hFull hClosed fun j =>
    (hCont j).continuousOn.congr (hOn j)
  refine ⟨⟨f, hContinuous⟩, ?_, ?_, fun j t hlo hhi => hOn j t ⟨hlo, hhi⟩⟩
  · let j : Fin N := ⟨0, hN⟩
    have hMem : (0 : I) ∈ S j := by simp [S, j]
    change f 0 = v 0
    rw [hOn j 0 hMem]
    have h0 : ((0 : I) : ℝ) = 0 := rfl
    have hArg : (N : ℝ) * ((0 : I) : ℝ) - (j.val : ℝ) = 0 := by simp [j]
    have hProj : projIcc (0 : ℝ) 1 zero_le_one 0 = (0 : I) := by
      apply Subtype.ext
      simp only [coe_projIcc, h0, min_eq_right zero_le_one, max_self]
    change p j (projIcc 0 1 zero_le_one ((N : ℝ) * ((0 : I) : ℝ) - j.val)) = v 0
    rw [hArg, hProj]
    exact (p j).source
  · let j : Fin N := ⟨N - 1, by omega⟩
    have hN' : j.val + 1 = N := Nat.sub_add_cancel hN
    have hCast : (j.val : ℝ) + 1 = (N : ℝ) := by exact_mod_cast hN'
    have hMem : (1 : I) ∈ S j := by
      change (j.val : ℝ) ≤ (N : ℝ) * 1 ∧ (N : ℝ) * 1 ≤ (j.val : ℝ) + 1
      rw [mul_one, hCast]
      exact ⟨by linarith, le_rfl⟩
    change f 1 = v N
    rw [hOn j 1 hMem]
    have hTime : (N : ℝ) * 1 - (j.val : ℝ) = 1 := by linarith
    change p j (projIcc 0 1 zero_le_one ((N : ℝ) * 1 - (j.val : ℝ))) = v N
    rw [hTime, projIcc_right]
    exact (p j).target.trans (congrArg v hN')

/-- Jointly continuous finite families of paths can be concatenated along
one uniform mesh, preserving their endpoints and pointwise image bounds. -/
theorem exists_continuous_glue_interval_path_families
    {X Y : Type*} [TopologicalSpace X] [LocallyCompactSpace X] [TopologicalSpace Y]
    {N : ℕ} (hN : 0 < N) (v : ℕ → C(X, Y)) (H : Fin N → C(X × I, Y))
    (h₀ : ∀ k x, H k (x, 0) = v k.val x) (h₁ : ∀ k x, H k (x, 1) = v (k.val + 1) x) :
    ∃ f : C(X × I, Y), (∀ x, f (x, 0) = v 0 x ∧ f (x, 1) = v N x) ∧
      ∀ x t, ∃ k : Fin N, ∃ s : I, f (x, t) = H k (x, s) := by
  let flip : C(I × X, X × I) := ⟨Prod.swap, continuous_swap⟩
  let flip' : C(X × I, I × X) := ⟨Prod.swap, continuous_swap⟩
  let p (k : Fin N) : Path (v k.val) (v (k.val + 1)) :=
    ⟨((H k).comp flip).curry, ContinuousMap.ext (h₀ k), ContinuousMap.ext (h₁ k)⟩
  obtain ⟨g, hg₀, hg₁, hg⟩ := exists_continuous_glue_interval_paths hN v p
  let f := g.uncurry.comp flip'
  refine ⟨f, fun x => ⟨congrArg (fun u : C(X, Y) => u x) hg₀,
    congrArg (fun u : C(X, Y) => u x) hg₁⟩, fun x t => ?_⟩
  obtain ⟨k, hlo, hhi⟩ := exists_unitInterval_mesh_edge hN t
  exact ⟨k, _, congrArg (fun u : C(X, Y) => u x) (hg k t hlo hhi)⟩

end MinMax
