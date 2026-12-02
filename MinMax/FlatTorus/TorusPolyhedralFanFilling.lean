import MinMax.FlatTorus.TorusPolyhedralCycleWinding

/-! # Polyhedral torus fillings by fans of projected triangles -/

namespace MinMax.FlatTorus

open MeasureTheory

variable {basis : LatticeBasis}

/-- A polygonal path minus its chord bounds a fan of projected triangles.
The filling area is at most half the radius from the initial vertex times
the length measured along the lifted polygonal path. -/
theorem exists_polyhedralFilling_polygonalPath_sub_chord (v : ℕ → Plane) (n : ℕ) {r : ℝ}
    (hr : ∀ i < n, ‖v i - v 0‖ ≤ r) :
    ∃ u : torusPolyhedralDensities basis,
      torusPolyhedralBoundary basis u =
        (∑ i ∈ Finset.range n, torusPolyhedralSegment basis (v i) (v (i + 1))) -
          torusPolyhedralSegment basis (v 0) (v n) ∧
      ‖u.val‖ ≤ (r / 2) * ∑ i ∈ Finset.range n, ‖v (i + 1) - v i‖ := by
  let T (i : ℕ) : torusPolyhedralDensities basis :=
    ⟨torusTriangleDensity basis (v 0) (v i) (v (i + 1)), torusTriangleDensity_mem_polyhedral _ _ _⟩
  let S := torusPolyhedralSegment basis
  let e (i : ℕ) := S (v 0) (v i)
  have hT (i : ℕ) : torusPolyhedralBoundary basis (T i) =
      S (v i) (v (i + 1)) - (e (i + 1) - e i) := by
    have h : torusPolyhedralBoundary basis (T i) = e i + S (v i) (v (i + 1)) - e (i + 1) :=
      Subtype.ext (boundary_triangle_eq_segment_sum (v 0) (v i) (v (i + 1)))
    rw [h]
    abel
  refine ⟨∑ i ∈ Finset.range n, T i, ?_, ?_⟩
  · have he₀ : e 0 = 0 := Subtype.ext (torusSegmentVectorMeasure_self (v 0))
    rw [map_sum, Finset.sum_congr rfl (fun _ _ => hT _), Finset.sum_sub_distrib,
      Finset.sum_range_sub e, he₀, sub_zero]
  · change ‖(torusPolyhedralDensities basis).subtype (∑ i ∈ Finset.range n, T i)‖ ≤ _
    rw [map_sum, Finset.mul_sum]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i hi => ?_)
    calc
      ‖(torusPolyhedralDensities basis).subtype (T i)‖ ≤
          |parallelogramDet (v i - v 0) (v (i + 1) - v i)| / 2 := norm_torusTriangleDensity_le _ _ _
      _ ≤ (‖v i - v 0‖ * ‖v (i + 1) - v i‖) / 2 :=
        div_le_div_of_nonneg_right (abs_parallelogramDet_le _ _) (by norm_num)
      _ ≤ (r / 2) * ‖v (i + 1) - v i‖ := by
        have h := mul_le_mul_of_nonneg_right (hr i (Finset.mem_range.mp hi)) (norm_nonneg (v (i + 1) - v i))
        linarith

end MinMax.FlatTorus
