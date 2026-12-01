import MinMax.FlatTorus.TorusPolyhedralSegments

/-! # Intersections of projected straight segments -/

namespace MinMax.FlatTorus

open Function Set

variable {basis : LatticeBasis}

/-- The carrier of a projected segment is the projection of its closed planar segment. -/
theorem range_torusSegmentPath (a b : Plane) :
    range (torusSegmentPath basis a b) = (fun x : Plane => (x : Torus basis)) '' segment ℝ a b := by
  rw [← Path.range_segment, ← range_comp]
  rfl

private theorem isCompact_planarSegment (a b : Plane) : IsCompact (segment ℝ a b) := by
  rw [← Path.range_segment]
  exact isCompact_range (Path.segment a b).continuous

/-- A closed segment meets the lifts of a second projected segment in
only finitely many lattice translates. -/
theorem exists_finset_lattice_translates_segment_inter (a b c d : Plane) :
    ∃ s : Finset (lattice basis), ∀ x : Plane,
      (x ∈ segment ℝ a b ∧ (x : Torus basis) ∈ range (torusSegmentPath basis c d)) ↔
        ∃ z ∈ s, x ∈ segment ℝ a b ∩ segment ℝ ((z : Plane) + c) ((z : Plane) + d) := by
  classical
  let K := (fun p : Plane × Plane => p.1 - p.2) '' (segment ℝ a b ×ˢ segment ℝ c d)
  have hK : IsCompact K := ((isCompact_planarSegment a b).prod (isCompact_planarSegment c d)).image
    (continuous_fst.sub continuous_snd)
  let hFinite := finite_lattice_inter basis hK.isBounded
  refine ⟨hFinite.toFinset, fun x => ?_⟩
  rw [range_torusSegmentPath]
  constructor
  · rintro ⟨hx, y, hy, hqy⟩
    let z : lattice basis := ⟨x - y, QuotientAddGroup.eq_iff_sub_mem.mp hqy.symm⟩
    have hz : z ∈ hFinite.toFinset := hFinite.mem_toFinset.mpr ⟨(x, y), ⟨hx, hy⟩, rfl⟩
    refine ⟨z, hz, hx, ?_⟩
    rw [← segment_translate_image ℝ (z : Plane) c d]
    exact ⟨y, hy, sub_add_cancel x y⟩
  · rintro ⟨z, _, hx, hTrans⟩
    rw [← segment_translate_image ℝ (z : Plane) c d] at hTrans
    obtain ⟨y, hy, rfl⟩ := hTrans
    refine ⟨hx, y, hy, ?_⟩
    have hz : ((z : Plane) : Torus basis) = 0 :=
      (QuotientAddGroup.eq_zero_iff (N := (lattice basis).toAddSubgroup) _).mpr z.property
    rw [QuotientAddGroup.mk_add, hz, zero_add]

/-- Two closed planar segments have empty intersection or a closed
subsegment, including a singleton when the two parameters coincide. -/
theorem segment_inter_eq_empty_or_lineMap_segment (a b c d : Plane) :
    segment ℝ a b ∩ segment ℝ c d = ∅ ∨
      ∃ u v : ℝ, u ∈ Icc (0 : ℝ) 1 ∧ v ∈ Icc (0 : ℝ) 1 ∧ u ≤ v ∧
        segment ℝ a b ∩ segment ℝ c d =
          segment ℝ (AffineMap.lineMap a b u) (AffineMap.lineMap a b v) := by
  let F := AffineMap.lineMap (k := ℝ) a b
  let S := Icc (0 : ℝ) 1 ∩ F ⁻¹' segment ℝ c d
  have hF : Continuous F := by
    have h : Continuous fun u : ℝ => (1 - u) • a + u • b :=
      ((continuous_const.sub continuous_id).smul continuous_const).add (continuous_id.smul continuous_const)
    change Continuous fun u : ℝ => AffineMap.lineMap a b u
    simpa only [AffineMap.lineMap_apply_module] using h
  have hClosed : IsClosed (F ⁻¹' segment ℝ c d) :=
    (isCompact_planarSegment c d).isClosed.preimage hF
  have hCompact : IsCompact S := isCompact_Icc.inter_right hClosed
  have hConvex : Convex ℝ S := (convex_Icc 0 1).inter (Convex.affine_preimage F (convex_segment c d))
  have hImage : F '' S = segment ℝ a b ∩ segment ℝ c d := by
    rw [show S = Icc (0 : ℝ) 1 ∩ F ⁻¹' segment ℝ c d from rfl, image_inter_preimage]
    rw [segment_eq_image_lineMap ℝ a b]
  by_cases hN : S.Nonempty
  · obtain ⟨u, hu⟩ := hCompact.exists_isLeast hN
    obtain ⟨v, hv⟩ := hCompact.exists_isGreatest hN
    have huv := hu.2 hv.1
    have hS : S = Icc u v := by
      apply Subset.antisymm
      · intro x hx
        exact ⟨hu.2 hx, hv.2 hx⟩
      · rw [← segment_eq_Icc huv]
        exact hConvex.segment_subset hu.1 hv.1
    refine Or.inr ⟨u, v, hu.1.1, hv.1.1, huv, ?_⟩
    rw [← hImage, hS, ← segment_eq_Icc huv, image_segment]
  · left
    rw [← hImage, not_nonempty_iff_eq_empty.mp hN, image_empty]

end MinMax.FlatTorus
