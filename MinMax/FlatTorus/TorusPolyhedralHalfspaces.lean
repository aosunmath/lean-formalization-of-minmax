import MinMax.FlatTorus.PlanarTriangleHalfspaces
import MinMax.FlatTorus.TorusPolyhedralCoordinates

/-! # Integer polyhedral densities in halfspace coordinates -/

namespace MinMax.FlatTorus

open MeasureTheory Set

/-- An integer multiple of the indicator of an intersection of finitely many halfspaces. -/
structure IntegerHalfspaces where
  coefficient : ℤ
  bounds : List ((Plane →L[ℝ] ℝ) × ℝ)
  normal_ne_zero : ∀ l ∈ bounds, l.1 ≠ 0

noncomputable def IntegerHalfspaces.eval (T : IntegerHalfspaces) (x : Plane) : ℝ :=
  (T.coefficient : ℝ) * ({y : Plane | ∀ l ∈ T.bounds, l.1 y ≤ l.2} : Set Plane).indicator (1 : Plane → ℝ) x

private theorem exists_eq_eval_oriented_triangle (a b c v : Plane) (k : ℤ) :
    ∃ T : IntegerHalfspaces, ∀ x : Plane, T.eval x =
      (k : ℝ) * (convexHull ℝ ({a, b, c} : Set Plane)).indicator (fun _ => (triangleOrientation a b c : ℝ)) (v + x) := by
  classical
  by_cases hd : parallelogramDet (b - a) (c - b) = 0
  · refine ⟨⟨0, [], by simp⟩, fun x => ?_⟩
    simp [IntegerHalfspaces.eval, triangleOrientation, hd]
  · obtain ⟨ls, hn, hHull⟩ := exists_planarTriangleHull_eq_halfspaces a (b - a) (c - b) hd
    have h₁ : a + (b - a) = b := by abel
    have h₂ : b + (c - b) = c := by abel
    simp only [h₁, h₂, planarTriangleHull] at hHull
    let L := ls.map fun l => (l.1, l.2 - l.1 v)
    have hL : ∀ l ∈ L, l.1 ≠ 0 := by
      intro l hl
      obtain ⟨m, hm, rfl⟩ := List.mem_map.mp hl
      exact hn m hm
    let T : IntegerHalfspaces := ⟨k * triangleOrientation a b c, L, hL⟩
    refine ⟨T, fun x => ?_⟩
    let Tset := {y : Plane | ∀ l ∈ L, l.1 y ≤ l.2}
    have he : x ∈ Tset ↔ v + x ∈ convexHull ℝ ({a, b, c} : Set Plane) := by
      rw [hHull]
      change (∀ l ∈ L, l.1 x ≤ l.2) ↔ ∀ l ∈ ls, l.1 (v + x) ≤ l.2
      simp only [L, List.forall_mem_map, map_add, le_sub_iff_add_le, add_comm]
    change ((k * triangleOrientation a b c : ℤ) : ℝ) * Tset.indicator (1 : Plane → ℝ) x = _
    by_cases hx : x ∈ Tset
    · rw [indicator_of_mem hx, indicator_of_mem (he.mp hx), Pi.one_apply, mul_one, Int.cast_mul]
    · rw [indicator_of_notMem hx, indicator_of_notMem (he.not.mp hx), mul_zero, mul_zero]

/-- Every projected polyhedral density is almost everywhere a finite sum of
integer multiples of halfspace-intersection indicators on the lifted domain. -/
theorem exists_integerHalfspaces_sum_torusPolyhedralDensity (u : torusPolyhedralDensities basis) :
    ∃ (s : Finset (Σ _ : Plane × Plane × Plane, lattice basis))
      (T : (Σ _ : Plane × Plane × Plane, lattice basis) → IntegerHalfspaces),
      ∀ᵐ q ∂latticeArea basis, u.val q = ∑ j ∈ s, (T j).eval (torusFractionalLift basis q) := by
  classical
  obtain ⟨c, s, hs⟩ := exists_triangle_indicators_of_torusPolyhedralDensity u
  choose T hT using fun j : (Σ _ : Plane × Plane × Plane, lattice basis) =>
    exists_eq_eval_oriented_triangle j.1.1 j.1.2.1 j.1.2.2 (j.2 : Plane) (c j.1)
  refine ⟨c.support.sigma s, T, hs.mono fun q hq => ?_⟩
  rw [hq, Finset.sum_sigma]
  apply Finset.sum_congr rfl
  intro t _
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun z _ => (hT ⟨t, z⟩ _).symm

/-- On any region lying to one side of every term boundary, the sum has a
constant integer value almost everywhere. -/
theorem exists_int_ae_eq_integerHalfspaces_sum_on {ι : Type*} (s : Finset ι) (T : ι → IntegerHalfspaces)
    (S : Set Plane) (hSide : ∀ j ∈ s, ∀ l ∈ (T j).bounds,
      S ⊆ {x | l.1 x ≤ l.2} ∨ S ⊆ {x | l.2 ≤ l.1 x}) :
    ∃ k : ℤ, ∀ᵐ x ∂(volume : Measure Plane), x ∈ S → ∑ j ∈ s, (T j).eval x = (k : ℝ) := by
  classical
  have hTerm (j : ι) (hj : j ∈ s) : ∃ n : ℤ, ∀ᵐ x ∂(volume : Measure Plane),
      x ∈ S → (T j).eval x = (n : ℝ) := by
    obtain ⟨m, hm⟩ := exists_int_ae_eq_halfspacesIndicator_on (T j).bounds S
      (T j).normal_ne_zero (hSide j hj)
    exact ⟨(T j).coefficient * m, hm.mono fun x hx hxS => by
      rw [IntegerHalfspaces.eval, hx hxS, Int.cast_mul]⟩
  choose k hk using hTerm
  refine ⟨∑ j : s, k j.val j.property, ?_⟩
  have hAE := ae_all_iff.mpr fun j : s => hk j.val j.property
  filter_upwards [hAE] with x hx hxS
  rw [Int.cast_sum, ← Finset.sum_attach s]
  exact Finset.sum_congr rfl fun j _ => hx j hxS

end MinMax.FlatTorus
