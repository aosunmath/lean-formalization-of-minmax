import MinMax.FlatTorus.PlanarTriangleSubdivision

/-! # The halfspace description of a planar triangle -/

namespace MinMax.FlatTorus

open MeasureTheory Set

/-- A nondegenerate triangle is the intersection of three closed halfspaces,
each with a nonzero normal functional. -/
theorem exists_planarTriangleHull_eq_halfspaces (a t z : Plane) (hd : parallelogramDet t z ≠ 0) :
    ∃ lines : List ((Plane →L[ℝ] ℝ) × ℝ),
      (∀ l ∈ lines, l.1 ≠ 0) ∧
      planarTriangleHull a (a + t) (a + t + z) = {x | ∀ l ∈ lines, l.1 x ≤ l.2} := by
  let d := parallelogramDet t z
  let R : Plane →L[ℝ] ℝ := (-d⁻¹) • planarDetLinear z
  let U : Plane →L[ℝ] ℝ := d⁻¹ • planarDetLinear t
  have hR (x : Plane) : (planarTriangleCoordinates a t z x).1 = R x - R a := by
    rw [← map_sub]
    simp only [R, planarTriangleCoordinates, d, smul_apply, smul_eq_mul, planarDetLinear_apply, div_eq_mul_inv,
      parallelogramDet]
    ring
  have hU (x : Plane) : (planarTriangleCoordinates a t z x).2 = U x - U a := by
    rw [← map_sub]
    simp only [U, planarTriangleCoordinates, d, smul_apply, smul_eq_mul, planarDetLinear_apply, div_eq_mul_inv]
    ring
  have hEval (r u : ℝ) : R (r • t + u • z) = r ∧ U (r • t + u • z) = u := by
    have h := planarTriangleCoordinates_sweep a t z hd r u
    exact ⟨by simpa only [hR, map_add, add_sub_cancel_left] using congrArg Prod.fst h,
      by simpa only [hU, map_add, add_sub_cancel_left] using congrArg Prod.snd h⟩
  have hRt : R t = 1 := by simpa only [one_smul, zero_smul, add_zero] using (hEval 1 0).1
  have hUt : U t = 0 := by simpa only [one_smul, zero_smul, add_zero] using (hEval 1 0).2
  have hUz : U z = 1 := by simpa only [one_smul, zero_smul, zero_add] using (hEval 0 1).2
  refine ⟨[(-U, -U a), (U - R, U a - R a), (R, 1 + R a)], ?_, ?_⟩
  · intro l hl
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
    rcases hl with rfl | rfl | rfl
    · change -U ≠ 0
      intro h
      have he := congrArg (fun L : Plane →L[ℝ] ℝ => L z) h
      exact neg_ne_zero.mpr one_ne_zero (by simpa only [neg_apply, hUz, zero_apply] using he)
    · change U - R ≠ 0
      intro h
      have he := congrArg (fun L : Plane →L[ℝ] ℝ => L t) h
      exact neg_ne_zero.mpr one_ne_zero (by simpa only [sub_apply, hUt, hRt, zero_apply, zero_sub] using he)
    · change R ≠ 0
      intro h
      simp [h] at hRt
  · ext x
    change x ∈ convexHull ℝ ({a, a + t, a + t + z} : Set Plane) ↔ _
    rw [mem_convexHull_triangle_iff_coordinates a t z x hd]
    simp only [hR, hU, mem_ofPred_eq, List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff,
      imp_true_iff, and_true, neg_apply, sub_apply, neg_le_neg_iff]
    constructor
    · exact fun ⟨h₁, h₂, h₃⟩ => ⟨by linarith, by linarith, by linarith⟩
    · exact fun ⟨h₁, h₂, h₃⟩ => ⟨by linarith, by linarith, by linarith⟩

/-- On a region lying on a fixed side of every bounding line, the
indicator of their halfspace intersection is almost everywhere constant. -/
theorem exists_int_ae_eq_halfspacesIndicator_on (lines : List ((Plane →L[ℝ] ℝ) × ℝ)) (S : Set Plane)
    (hNormal : ∀ l ∈ lines, l.1 ≠ 0)
    (hSide : ∀ l ∈ lines, S ⊆ {x | l.1 x ≤ l.2} ∨ S ⊆ {x | l.2 ≤ l.1 x}) :
    ∃ n : ℤ, ∀ᵐ x ∂(volume : Measure Plane), x ∈ S →
      ({y : Plane | ∀ l ∈ lines, l.1 y ≤ l.2} : Set Plane).indicator (1 : Plane → ℝ) x = (n : ℝ) := by
  classical
  let C := {y : Plane | ∀ l ∈ lines, l.1 y ≤ l.2}
  by_cases h : ∀ l ∈ lines, S ⊆ {x | l.1 x ≤ l.2}
  · refine ⟨1, Filter.Eventually.of_forall fun x hx => ?_⟩
    have hxC : x ∈ C := fun l hl => h l hl hx
    rw [indicator_of_mem hxC, Pi.one_apply, Int.cast_one]
  · push Not at h
    obtain ⟨l, hl, hNotLow⟩ := h
    have hHigh := (hSide l hl).resolve_left hNotLow
    have hAE : ∀ᵐ x ∂(volume : Measure Plane), l.1 x ≠ l.2 :=
      ae_iff.mpr (by simpa only [not_ne_iff] using volume_planar_linearLevel_eq_zero l.1 (hNormal l hl) l.2)
    refine ⟨0, hAE.mono fun x hne hx => ?_⟩
    have hxC : x ∉ C := fun hxC => hne (le_antisymm (hxC l hl) (hHigh hx))
    rw [indicator_of_notMem hxC, Int.cast_zero]

end MinMax.FlatTorus
