import MinMax.FlatTorus.PlanarTriangleArrangement
import MinMax.FlatTorus.TorusFundamentalTriangles

/-! # Triangulating the fundamental parallelogram along prescribed lines -/

namespace MinMax.FlatTorus

open MeasureTheory Set

/-- Refine both fundamental triangles along a finite family of lines.
The sum of the resulting indicators equals the fundamental-domain
indicator almost everywhere. -/
theorem exists_fundamentalParallelogram_refinement (basis : LatticeBasis)
    (lines : List ((Plane →L[ℝ] ℝ) × ℝ)) :
    ∃ ts : List (Plane × Plane × Plane),
      (∀ t ∈ ts, planarTriangleHull t.1 t.2.1 t.2.2 ⊆ parallelepiped basis) ∧
      (∀ t ∈ ts, ∀ l ∈ lines,
        planarTriangleHull t.1 t.2.1 t.2.2 ⊆ {x | l.1 x ≤ l.2} ∨
          planarTriangleHull t.1 t.2.1 t.2.2 ⊆ {x | l.2 ≤ l.1 x}) ∧
      (parallelepiped basis).indicator (1 : Plane → ℝ) =ᵐ[volume]
        fun x => (ts.map fun t => (planarTriangleHull t.1 t.2.1 t.2.2).indicator (1 : Plane → ℝ) x).sum := by
  classical
  let A := planarTriangleHull 0 (basis 0) (basis 0 + basis 1)
  let B := planarTriangleHull 0 (basis 1) (basis 1 + basis 0)
  have hP : parallelepiped basis = A ∪ B := parallelepiped_eq_fundamentalTriangles basis
  have hDisjoint : ∀ᵐ x ∂(volume : Measure Plane), x ∉ A ∩ B := by
    apply ae_iff.mpr
    rw [show {x | ¬ x ∉ A ∩ B} = A ∩ B by ext x; simp]
    exact volume_fundamentalTriangles_inter_eq_zero basis
  obtain ⟨leftPieces, ha, haSide, haSum⟩ := exists_planarTriangle_refinement_by_lines lines 0 (basis 0) (basis 0 + basis 1)
  obtain ⟨rightPieces, hb, hbSide, hbSum⟩ := exists_planarTriangle_refinement_by_lines lines 0 (basis 1) (basis 1 + basis 0)
  refine ⟨leftPieces ++ rightPieces, ?_, ?_, ?_⟩
  · intro t ht
    rw [hP]
    exact (List.mem_append.mp ht).elim
      (fun h => (ha t h).trans subset_union_left) (fun h => (hb t h).trans subset_union_right)
  · exact fun t ht => (List.mem_append.mp ht).elim (haSide t) (hbSide t)
  · have hInd : (parallelepiped basis).indicator (1 : Plane → ℝ) =ᵐ[volume]
        fun x => A.indicator (1 : Plane → ℝ) x + B.indicator (1 : Plane → ℝ) x := by
      filter_upwards [hDisjoint] with x hx
      rw [hP]
      by_cases ha : x ∈ A <;> by_cases hb : x ∈ B
      · exact (hx ⟨ha, hb⟩).elim
      all_goals simp [ha, hb]
    filter_upwards [hInd, haSum, hbSum] with x hx hAx hBx
    rw [List.map_append, List.sum_append, hx]
    exact congrArg₂ (· + ·) hAx hBx

end MinMax.FlatTorus
