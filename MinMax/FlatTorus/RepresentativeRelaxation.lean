import MinMax.FlatTorus.LatticePolygon
import Mathlib.Analysis.Convex.Extreme
import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Topology.Algebra.InfiniteSum.Module

/-!
# Homology relaxation from mass-additive loop decompositions

The separating functional argument uses the half-homology classes of
integral representatives. A loop that can be reversed in a maximizing
representative has nonnegative pairing with the maximizing functional.
-/

namespace MinMax.FlatTorus

open Set

variable {C : Type*} [AddCommGroup C]

/-- The convex-hull conclusion of the relaxation argument. The input
decomposition gives the sum of the loop homologies and permits reversing
each loop in the corresponding representative. -/
theorem scaledHomology_mem_convexHull_of_indexed_reversible_loop_decomposition
    (H : C →+ Plane) (R : Set C) (hR : R.Nonempty)
    (hFinite : ((fun U : C => (2 : ℝ)⁻¹ • H U) '' R).Finite)
    (T : C) {n : ℕ} (hn : 0 < n)
    (hDecomp : ∀ U ∈ R, ∃ (ι : Type) (loops : ι → C),
      HasSum (fun j => H (loops j)) (n • H U - H T) ∧
        ∀ j, U - (2 : ℕ) • loops j ∈ R) :
    (2 * (n : ℝ))⁻¹ • H T ∈ convexHull ℝ ((fun U => (2 : ℝ)⁻¹ • H U) '' R) := by
  let S := (fun U => (2 : ℝ)⁻¹ • H U) '' R
  let x := (2 * (n : ℝ))⁻¹ • H T
  by_contra hx
  obtain ⟨f, a, hSep, ha⟩ := geometric_hahn_banach_closed_point
    (convex_convexHull ℝ S) (hFinite.isClosed_convexHull ℝ) (show x ∉ convexHull ℝ S from hx)
  have hSep' (y : Plane) (hy : y ∈ S) : f y < a := hSep y (subset_convexHull ℝ S hy)
  have ha' : a < f x := ha
  obtain ⟨_, ⟨U, hU, rfl⟩, hmax⟩ := Set.exists_max_image S f hFinite (hR.image _)
  obtain ⟨ι, loops, hSum, hflip⟩ := hDecomp U hU
  have hLoop (j : ι) : 0 ≤ f (H (loops j)) := by
    have hj := hmax ((2 : ℝ)⁻¹ • H (U - (2 : ℕ) • loops j)) (mem_image_of_mem _ (hflip j))
    simp only [map_smul, map_sub, map_nsmul, smul_eq_mul, nsmul_eq_mul, Nat.cast_ofNat] at hj
    linarith
  have hTotal : 0 ≤ f (n • H U - H T) := by
    rw [← (hSum.mapL f).tsum_eq]
    exact tsum_nonneg hLoop
  have hBound : f (H T) ≤ (n : ℝ) * f (H U) := by
    simpa only [map_sub, map_nsmul, nsmul_eq_mul, sub_nonneg] using hTotal
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  have hxBound : f x ≤ f ((2 : ℝ)⁻¹ • H U) := by
    simp only [x, map_smul, smul_eq_mul]
    calc
      _ ≤ (2 * (n : ℝ))⁻¹ * ((n : ℝ) * f (H U)) := mul_le_mul_of_nonneg_left hBound (by positivity)
      _ = _ := by field_simp
  have hb := hSep' ((2 : ℝ)⁻¹ • H U) (mem_image_of_mem _ hU)
  linarith

/-- The indexed relaxation argument for a sequence of reversible loops. -/
theorem scaledHomology_mem_convexHull_of_reversible_loop_decomposition
    (H : C →+ Plane) (R : Set C) (hR : R.Nonempty)
    (hFinite : ((fun U : C => (2 : ℝ)⁻¹ • H U) '' R).Finite)
    (T : C) {n : ℕ} (hn : 0 < n)
    (hDecomp : ∀ U ∈ R, ∃ loops : ℕ → C,
      HasSum (fun j => H (loops j)) (n • H U - H T) ∧
        ∀ j, U - (2 : ℕ) • loops j ∈ R) :
    (2 * (n : ℝ))⁻¹ • H T ∈ convexHull ℝ ((fun U => (2 : ℝ)⁻¹ • H U) '' R) :=
  scaledHomology_mem_convexHull_of_indexed_reversible_loop_decomposition H R hR hFinite T hn
    (fun U hU => ⟨ℕ, hDecomp U hU⟩)

/-- If all representative homology classes vanish, so does the homology
of any cycle for which the relaxation conclusion holds. -/
theorem homology_eq_zero_of_relaxation_inessential
    (H : C →+ Plane) (R : Set C) (hR : R.Nonempty) (hZero : ∀ U ∈ R, H U = 0)
    (T : C) {n : ℕ} (hn : 0 < n)
    (hT : (2 * (n : ℝ))⁻¹ • H T ∈ convexHull ℝ ((fun U => (2 : ℝ)⁻¹ • H U) '' R)) :
    H T = 0 := by
  have hSet : (fun U => (2 : ℝ)⁻¹ • H U) '' R = {0} := by
    apply Set.Subset.antisymm
    · rintro _ ⟨U, hU, rfl⟩
      simp [hZero U hU]
    · obtain ⟨U, hU⟩ := hR
      rintro _ rfl
      exact ⟨U, hU, by simp [hZero U hU]⟩
  rw [hSet, convexHull_singleton, mem_singleton_iff] at hT
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  exact (smul_eq_zero.mp hT).resolve_left (by positivity)

/-- A loop cannot have nonzero homology if the two signed perturbations
of an extreme representative class both satisfy the relaxation bound. -/
theorem homology_eq_zero_of_extreme_perturbations (P : Set Plane) {z h : Plane}
    (hz : z ∈ P.extremePoints ℝ) {n : ℕ} (hn : 0 < n)
    (hPos : z + (2 * (n : ℝ))⁻¹ • h ∈ P)
    (hNeg : z - (2 * (n : ℝ))⁻¹ • h ∈ P) : h = 0 := by
  let d := (2 * (n : ℝ))⁻¹ • h
  have hm : midpoint ℝ (z + d) (z - d) = z := by
    rw [midpoint_eq_smul_add, show z + d + (z - d) = z + z by abel, ← two_smul ℝ z, smul_smul]
    norm_num
  have hm' : z ∈ openSegment ℝ (z + d) (z - d) := by
    simpa only [hm] using midpoint_mem_openSegment (𝕜 := ℝ) (z + d) (z - d)
  have he : z + d = z := (mem_extremePoints_iff_left.mp hz).2 _ hPos _ hNeg hm'
  have hd : d = 0 := add_left_cancel (he.trans (add_zero z).symm)
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  exact (smul_eq_zero.mp hd).resolve_left (by positivity)

end MinMax.FlatTorus
