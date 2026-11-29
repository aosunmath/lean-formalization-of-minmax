import MinMax.VolumeSpectrum.SingularSubdivision
import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Geometry.Convex.ConvexSpace.CompactSpaceStdSimplex
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Mesh estimates for affine barycentric subdivision

We measure distances in the standard simplex using the supremum norm of
the barycentric coordinates. In degree `d`, subdivision contracts the
diameter of every simplex by a factor at most `d / (d + 1)`.
-/

namespace MinMax.SingularSubdivision

open Convexity Function Set
open SingularCoverCocycle (Simplex)
open scoped BigOperators

/-- The barycentric coordinate vector. -/
abbrev coordinates {e : ℕ} (t : Simplex e) : Fin (e + 1) → ℝ := t.weights

theorem sum_weights {d : ℕ} (t : Simplex d) : ∑ j, t.weights j = 1 := by
  have h := t.total
  rwa [Finsupp.sum_fintype _ _ (fun _ => rfl)] at h

private theorem coordinates_iConvexComb {d e : ℕ} (t : Simplex d) (v : Fin (d + 1) → Simplex e) :
    coordinates (t.iConvexComb v) = ∑ j, t.weights j • coordinates (v j) := by
  funext j
  rw [Finset.sum_apply]
  exact weights_iConvexComb_apply t v j

private theorem coordinates_iConvexComb_sub {d e : ℕ} (t : Simplex d) (v : Fin (d + 1) → Simplex e)
    (p : Simplex e) :
    coordinates (t.iConvexComb v) - coordinates p = ∑ j, t.weights j • (coordinates (v j) - coordinates p) := by
  rw [coordinates_iConvexComb]
  simp only [smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul, sum_weights, one_smul]

/-- A barycentric combination stays in any coordinate-metric closed ball
that contains all its vertices. -/
theorem dist_iConvexComb_le {d e : ℕ} (t : Simplex d) (v : Fin (d + 1) → Simplex e)
    (p : Simplex e) {D : ℝ} (h : ∀ j, dist (coordinates (v j)) (coordinates p) ≤ D) :
    dist (coordinates (t.iConvexComb v)) (coordinates p) ≤ D := by
  rw [dist_eq_norm, coordinates_iConvexComb_sub]
  calc
    _ ≤ ∑ j, ‖t.weights j • (coordinates (v j) - coordinates p)‖ := norm_sum_le _ _
    _ ≤ ∑ j, t.weights j * D := by
      apply Finset.sum_le_sum
      intro j _
      rw [norm_smul, Real.norm_of_nonneg (t.nonneg j)]
      exact mul_le_mul_of_nonneg_left (by simpa only [dist_eq_norm] using h j) (t.nonneg j)
    _ = D := by rw [← Finset.sum_mul, sum_weights, one_mul]

/-- The barycenter is at distance at most `d / (d + 1)` times the diameter
from each original vertex. The vertex itself contributes zero to the sum. -/
theorem dist_center_vertex_le {d e : ℕ} (v : Fin (d + 1) → Simplex e) {D : ℝ}
    (h : ∀ j k, dist (coordinates (v j)) (coordinates (v k)) ≤ D) (k : Fin (d + 1)) :
    dist (coordinates (center e d v)) (coordinates (v k)) ≤ (d / (d + 1) : ℝ) * D := by
  change dist (coordinates ((uniformWeights d).iConvexComb v)) (coordinates (v k)) ≤ _
  rw [dist_eq_norm, coordinates_iConvexComb_sub]
  calc
    _ ≤ ∑ j, ‖(uniformWeights d).weights j • (coordinates (v j) - coordinates (v k))‖ := norm_sum_le _ _
    _ = ∑ j ∈ Finset.univ.erase k,
        ‖(uniformWeights d).weights j • (coordinates (v j) - coordinates (v k))‖ := by
      rw [Finset.sum_erase_eq_sub (Finset.mem_univ k), sub_self, smul_zero, norm_zero, sub_zero]
    _ ≤ ∑ _j ∈ Finset.univ.erase k, (d + 1 : ℝ)⁻¹ * D := by
      apply Finset.sum_le_sum
      intro j _
      rw [uniformWeights_apply, norm_smul, Real.norm_of_nonneg (by positivity)]
      exact mul_le_mul_of_nonneg_left (by simpa only [dist_eq_norm] using h j k) (by positivity)
    _ = _ := by
      rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ k), Finset.card_univ,
        Fintype.card_fin, Nat.add_sub_cancel, nsmul_eq_mul, div_eq_mul_inv, mul_assoc]

private theorem mem_support_generator_iff {V : Type*} {d : ℕ} {v w : Fin (d + 1) → V} :
    w ∈ (SimplexChains.generator v).support ↔ w = v := by
  classical
  simp [SimplexChains.generator]

private theorem mem_support_subdivision_succ {V : Type*} (b : SimplexChains.SimplexCenters V)
    {d : ℕ} {v : Fin (d + 2) → V} {w : Fin (d + 2) → V}
    (hw : w ∈ (SimplexChains.subdivision b (d + 1) (SimplexChains.generator v)).support) :
    ∃ (i : Fin (d + 2)) (u : Fin (d + 1) → V),
      u ∈ (SimplexChains.subdivision b d (SimplexChains.generator (v ∘ i.succAbove))).support ∧
        w = Fin.cons (b (d + 1) v) u := by
  classical
  rw [SimplexChains.subdivision_succ_generator] at hw
  change w ∈ (Finsupp.linearCombination (ZMod 2) (fun u =>
    SimplexChains.generator (Fin.cons (b (d + 1) v) u))
    (SimplexChains.subdivision b d (SimplexChains.boundary d (SimplexChains.generator v)))).support at hw
  obtain ⟨u, hu, hwu⟩ := SimplexChains.exists_mem_support_of_linearCombination _ _ hw
  rw [SimplexChains.boundary_generator, map_sum] at hu
  obtain ⟨i, _, hui⟩ := SimplexChains.exists_mem_support_of_sum _ _ hu
  exact ⟨i, u, hui, mem_support_generator_iff.mp hwu⟩

/-- In a center-closed region, every vertex of a subdivided simplex
stays in the region. -/
private theorem vertices_subdivision_mem {V : Type*} (b : SimplexChains.SimplexCenters V) {S : Set V}
    (hS : ∀ d v, (∀ j, v j ∈ S) → b d v ∈ S)
    (d : ℕ) {v w : Fin (d + 1) → V} (hv : ∀ j, v j ∈ S)
    (hw : w ∈ (SimplexChains.subdivision b d (SimplexChains.generator v)).support) :
    ∀ j, w j ∈ S := by
  induction d with
  | zero =>
    rw [SimplexChains.subdivision_zero, mem_support_generator_iff] at hw
    subst w
    exact hv
  | succ d ih =>
    obtain ⟨i, u, hu, rfl⟩ := mem_support_subdivision_succ b hw
    intro j
    refine Fin.cases ?_ (fun k => ?_) j
    · exact hS (d + 1) v hv
    · exact ih (fun k => hv (i.succAbove k)) hu k

/-- Each vertex simplex surviving barycentric subdivision has the
claimed contracted diameter. -/
theorem mesh_subdivision_generator {e : ℕ} (d : ℕ) {D : ℝ} (hD : 0 ≤ D)
    {v w : Fin (d + 1) → Simplex e}
    (hv : ∀ j k, dist (coordinates (v j)) (coordinates (v k)) ≤ D)
    (hw : w ∈ (SimplexChains.subdivision (center e) d (SimplexChains.generator v)).support) :
    ∀ j k, dist (coordinates (w j)) (coordinates (w k)) ≤ (d / (d + 1) : ℝ) * D := by
  induction d with
  | zero =>
    intro j k
    have he : j = k := Subsingleton.elim (α := Fin 1) j k
    rw [he, dist_self]
    simp
  | succ d ih =>
    obtain ⟨i, u, hu, rfl⟩ := mem_support_subdivision_succ (center e) hw
    let a := center e (d + 1) v
    let R := ((d + 1 : ℕ) / ((d + 1 : ℕ) + 1) : ℝ) * D
    have hR : 0 ≤ R := by dsimp [R]; positivity
    have hsub : ∀ j, dist (coordinates (u j)) (coordinates a) ≤ R := by
      apply vertices_subdivision_mem (center e)
        (S := {p | dist (coordinates p) (coordinates a) ≤ R}) ?_ d ?_ hu
      · intro k t ht
        exact dist_iConvexComb_le (uniformWeights k) t a ht
      · intro j
        change dist (coordinates (v (i.succAbove j))) (coordinates a) ≤ R
        rw [dist_comm]
        exact dist_center_vertex_le v hv (i.succAbove j)
    have hratio : (d / (d + 1) : ℝ) ≤ ((d + 1 : ℕ) / ((d + 1 : ℕ) + 1) : ℝ) := by
      push_cast
      apply (div_le_div_iff₀ (by positivity) (by positivity)).2
      nlinarith
    intro j k
    refine Fin.cases ?_ (fun j' => ?_) j
    · refine Fin.cases ?_ (fun k' => ?_) k
      · simpa only [Fin.cons_zero, dist_self] using hR
      · change dist (coordinates a) (coordinates (u k')) ≤ R
        rw [dist_comm]
        exact hsub k'
    · refine Fin.cases ?_ (fun k' => ?_) k
      · exact hsub j'
      · exact (ih (fun r s => hv (i.succAbove r) (i.succAbove s)) hu j' k').trans
          (mul_le_mul_of_nonneg_right hratio hD)

private theorem vertexDistance_le_one {d : ℕ} (a b : Simplex d) :
    dist (coordinates a) (coordinates b) ≤ 1 :=
  (Metric.dist_le_diam_of_mem (StdSimplex.isBounded_range_toFun_comp_weights (Fin (d + 1)))
    (mem_range_self a) (mem_range_self b)).trans
    (StdSimplex.diam_range_toFun_comp_weights_subset_closedBall (Fin (d + 1)))

/-- An iterated subdivision contracts the mesh by a power of the
one-step mesh factor. -/
theorem mesh_iterated_subdivision {d : ℕ} (k : ℕ) {v : Fin (d + 1) → Simplex d}
    (hv : v ∈ (((SimplexChains.subdivision (center d) d) : SimplexChains.Chain (Simplex d) d → _)^[k]
      (standardChain d)).support) :
    ∀ j l, dist (coordinates (v j)) (coordinates (v l)) ≤ (d / (d + 1) : ℝ) ^ k := by
  induction k generalizing v with
  | zero =>
    intro j l
    rw [pow_zero]
    exact vertexDistance_le_one (v j) (v l)
  | succ k ih =>
    rw [Function.iterate_succ_apply'] at hv
    have he : SimplexChains.subdivision (center d) d = Finsupp.linearCombination (ZMod 2)
        (fun w => SimplexChains.subdivision (center d) d (SimplexChains.generator w)) := by
      apply SimplexChains.linearMap_ext_on_generators
      intro w
      simp only [SimplexChains.generator, Finsupp.linearCombination_single, one_smul]
    nth_rw 1 [he] at hv
    obtain ⟨w, hw, hwv⟩ := SimplexChains.exists_mem_support_of_linearCombination _ _ hv
    intro j l
    simpa only [pow_succ', Nat.succ_eq_add_one] using
      mesh_subdivision_generator d (by positivity) (ih hw) hwv j l

/-- Any two points of an affine simplex are at most the vertex diameter
apart in barycentric coordinates. -/
theorem dist_affineSimplex_le {d e : ℕ} (v : Fin (d + 1) → Simplex e) {D : ℝ}
    (hv : ∀ j l, dist (coordinates (v j)) (coordinates (v l)) ≤ D) (a b : Simplex d) :
    dist (coordinates (affineSimplex v a)) (coordinates (affineSimplex v b)) ≤ D := by
  apply dist_iConvexComb_le a v
  intro j
  rw [dist_comm]
  exact dist_iConvexComb_le b v (v j) (fun l => hv l j)

end MinMax.SingularSubdivision
