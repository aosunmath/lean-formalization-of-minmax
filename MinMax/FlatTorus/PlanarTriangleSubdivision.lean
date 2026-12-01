import Mathlib.Analysis.Convex.Join
import MinMax.FlatTorus.PlanarTriangleCoordinates

/-! # Subdivision of planar triangles by a line -/

namespace MinMax.FlatTorus

open MeasureTheory Set

/-- The closed triangle with the specified vertices. -/
def planarTriangleHull (a b c : Plane) : Set Plane :=
  convexHull ℝ {a, b, c}

private theorem segment_union_at {a b q : Plane} (h : q ∈ segment ℝ a b) :
    segment ℝ a b = segment ℝ a q ∪ segment ℝ q b := by
  have hRange : q ∈ range (AffineMap.lineMap a b : ℝ → Plane) := by
    rw [segment_eq_image_lineMap] at h
    exact (image_subset_range _ _) h
  refine Subset.antisymm ?_ (union_subset
    ((convex_segment (𝕜 := ℝ) a b).segment_subset (left_mem_segment ℝ _ _) h)
    ((convex_segment (𝕜 := ℝ) a b).segment_subset h (right_mem_segment ℝ _ _)))
  apply (openSegment_subset_iff_segment_subset (𝕜 := ℝ) (s := segment ℝ a q ∪ segment ℝ q b)
    (x := a) (y := b) (Or.inl (left_mem_segment ℝ _ _)) (Or.inr (right_mem_segment ℝ _ _))).mp
  refine (openSegment_subset_union a b hRange).trans ?_
  rw [insert_subset_iff]
  exact ⟨Or.inl (right_mem_segment ℝ _ _),
    union_subset_union (openSegment_subset_segment ℝ _ _) (openSegment_subset_segment ℝ _ _)⟩

/-- The segment joining a vertex to a point on the opposite edge divides
the triangle into two closed triangles. -/
theorem planarTriangleHull_split {a b q : Plane} (c : Plane) (h : q ∈ segment ℝ a b) :
    planarTriangleHull c a b = planarTriangleHull c a q ∪ planarTriangleHull c q b := by
  simp only [planarTriangleHull, ← convexJoin_singleton_segment]
  rw [← convexJoin_union_right, ← segment_union_at h]

private theorem planarTriangleHull_left_comm (a b c : Plane) :
    planarTriangleHull a b c = planarTriangleHull b a c := by
  rw [planarTriangleHull, planarTriangleHull, insert_comm]

private theorem planarTriangleHull_right_comm (a b c : Plane) :
    planarTriangleHull a b c = planarTriangleHull a c b := by
  unfold planarTriangleHull
  congr 1
  ext x
  simp only [mem_insert_iff, mem_singleton_iff]
  tauto

private theorem exists_mem_segment_linearLevel (ξ : Plane →L[ℝ] ℝ) {r : ℝ} {a b : Plane}
    (ha : ξ a ≤ r) (hb : r ≤ ξ b) : ∃ q ∈ segment ℝ a b, ξ q = r := by
  have hConvex : Convex ℝ (ξ '' segment ℝ a b) := (convex_segment (𝕜 := ℝ) a b).linear_image ξ.toLinearMap
  have h := hConvex.segment_subset (mem_image_of_mem ξ (left_mem_segment ℝ a b))
    (mem_image_of_mem ξ (right_mem_segment ℝ a b))
  exact h (by rw [segment_eq_Icc (ha.trans hb)]; exact ⟨ha, hb⟩)

private theorem planarTriangleHull_subset_of_mem_convex {a b c : Plane} {S : Set Plane}
    (hS : Convex ℝ S) (ha : a ∈ S) (hb : b ∈ S) (hc : c ∈ S) : planarTriangleHull a b c ⊆ S :=
  convexHull_min (by simpa only [insert_subset_iff, singleton_subset_iff] using And.intro ha (And.intro hb hc)) hS

private theorem planarTriangleHull_subset_linearLevel {ξ : Plane →L[ℝ] ℝ} {r : ℝ} {a b c : Plane}
    (ha : ξ a = r) (hb : ξ b = r) (hc : ξ c = r) : planarTriangleHull a b c ⊆ {x | ξ x = r} := by
  apply planarTriangleHull_subset_of_mem_convex _ ha hb hc
  exact (convex_singleton r).linear_preimage ξ.toLinearMap

/-- A triangle of determinant zero has zero planar area. -/
theorem volume_planarTriangleHull_eq_zero_of_det_eq_zero {a b c : Plane}
    (h : parallelogramDet (b - a) (c - b) = 0) : volume (planarTriangleHull a b c) = 0 := by
  by_cases hab : b = a
  · subst b
    by_cases hac : c = a
    · subst c
      simp [planarTriangleHull]
    · let ξ := planarDetLinear (c - a)
      have hξ : ξ ≠ 0 := planarDetLinear_ne_zero (sub_ne_zero.mpr hac)
      have hc : ξ c = ξ a := by
        rw [← sub_eq_zero, ← map_sub, planarDetLinear_apply]
        simp only [parallelogramDet]; ring
      exact measure_mono_null (planarTriangleHull_subset_linearLevel rfl rfl hc)
        (volume_planar_linearLevel_eq_zero ξ hξ _)
  · let ξ := planarDetLinear (b - a)
    have hξ : ξ ≠ 0 := planarDetLinear_ne_zero (sub_ne_zero.mpr hab)
    have hb : ξ b = ξ a := by
      rw [← sub_eq_zero, ← map_sub, planarDetLinear_apply]
      simp only [parallelogramDet]; ring
    have hc : ξ c = ξ b := by
      rw [← sub_eq_zero, ← map_sub, planarDetLinear_apply]
      exact h
    exact measure_mono_null (planarTriangleHull_subset_linearLevel rfl hb (hc.trans hb))
      (volume_planar_linearLevel_eq_zero ξ hξ _)

/-- The two triangles obtained by splitting an edge overlap in a set of area zero. -/
theorem volume_planarTriangleHull_split_inter_eq_zero {a b q : Plane} (c : Plane) (h : q ∈ segment ℝ a b) :
    volume (planarTriangleHull c a q ∩ planarTriangleHull c q b) = 0 := by
  let d := parallelogramDet (b - a) (c - b)
  by_cases hd : d = 0
  · have hc : parallelogramDet (a - c) (b - a) = 0 := by
      convert hd using 1
      simp only [d, parallelogramDet, PiLp.sub_apply]
      ring
    apply measure_mono_null _ (volume_planarTriangleHull_eq_zero_of_det_eq_zero hc)
    rw [planarTriangleHull_split c h]
    exact inter_subset_left.trans subset_union_left
  · rw [segment_eq_image'] at h
    obtain ⟨s, hs, rfl⟩ := h
    let q := a + s • (b - a)
    let ξ := planarDetLinear (q - c)
    have hq : ξ q = ξ c := by
      rw [← sub_eq_zero, ← map_sub, planarDetLinear_apply]
      simp only [parallelogramDet]; ring
    have ha : ξ a - ξ c = -s * d := by
      rw [← map_sub, planarDetLinear_apply]
      simp only [d, q, parallelogramDet, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
      ring
    have hb : ξ b - ξ c = (1 - s) * d := by
      rw [← map_sub, planarDetLinear_apply]
      simp only [d, q, parallelogramDet, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
      ring
    have hξ : ξ ≠ 0 := by
      intro hz
      simp only [hz, zero_apply, sub_zero] at ha hb
      apply hd
      linear_combination ha - hb
    have hLe := (convex_Iic (ξ c)).linear_preimage ξ.toLinearMap
    have hGe := (convex_Ici (ξ c)).linear_preimage ξ.toLinearMap
    have hCcLe : c ∈ ξ.toLinearMap ⁻¹' Iic (ξ c) := show ξ c ≤ ξ c from le_rfl
    have hCcGe : c ∈ ξ.toLinearMap ⁻¹' Ici (ξ c) := show ξ c ≤ ξ c from le_rfl
    change volume (planarTriangleHull c a q ∩ planarTriangleHull c q b) = 0
    apply measure_mono_null _ (volume_planar_linearLevel_eq_zero ξ hξ (ξ c))
    intro x hx
    change ξ x = ξ c
    by_cases hdSign : 0 ≤ d
    · have hA : ξ a ≤ ξ c := sub_nonpos.mp (ha.trans_le (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hs.1) hdSign))
      have hB : ξ c ≤ ξ b := sub_nonneg.mp (by rw [hb]; exact mul_nonneg (sub_nonneg.mpr hs.2) hdSign)
      exact le_antisymm (planarTriangleHull_subset_of_mem_convex hLe hCcLe hA hq.le hx.1)
        (planarTriangleHull_subset_of_mem_convex hGe hCcGe hq.ge hB hx.2)
    · have hdNeg := le_of_not_ge hdSign
      have hA : ξ c ≤ ξ a := sub_nonneg.mp (by rw [ha]; exact mul_nonneg_of_nonpos_of_nonpos (neg_nonpos.mpr hs.1) hdNeg)
      have hB : ξ b ≤ ξ c := sub_nonpos.mp (hb.trans_le (mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hs.2) hdNeg))
      exact le_antisymm (planarTriangleHull_subset_of_mem_convex hLe hCcLe hq.le hB hx.2)
        (planarTriangleHull_subset_of_mem_convex hGe hCcGe hA hq.ge hx.1)

/-- A level meeting two edges incident at a vertex cuts off one triangle
on that side and leaves a union of two triangles on the other side. -/
theorem planarTriangleHull_split_linearLevel (ξ : Plane →L[ℝ] ℝ) {r : ℝ} {a b c : Plane}
    (ha : ξ a ≤ r) (hb : r ≤ ξ b) (hc : r ≤ ξ c) :
    ∃ p ∈ segment ℝ a b, ∃ q ∈ segment ℝ a c,
      ξ p = r ∧ ξ q = r ∧
      planarTriangleHull a b c = (planarTriangleHull p a q ∪ planarTriangleHull p q c) ∪
        planarTriangleHull c p b ∧
      planarTriangleHull p a q ⊆ {x | ξ x ≤ r} ∧
      planarTriangleHull p q c ⊆ {x | r ≤ ξ x} ∧
      planarTriangleHull c p b ⊆ {x | r ≤ ξ x} := by
  obtain ⟨p, hp, hpξ⟩ := exists_mem_segment_linearLevel ξ ha hb
  obtain ⟨q, hq, hqξ⟩ := exists_mem_segment_linearLevel ξ ha hc
  refine ⟨p, hp, q, hq, hpξ, hqξ, ?_, ?_, ?_, ?_⟩
  · calc
      planarTriangleHull a b c = planarTriangleHull c a b :=
        (planarTriangleHull_right_comm a b c).trans (planarTriangleHull_left_comm a c b)
      _ = planarTriangleHull c a p ∪ planarTriangleHull c p b := planarTriangleHull_split c hp
      _ = planarTriangleHull p a c ∪ planarTriangleHull c p b := by
        rw [planarTriangleHull_left_comm c a p, planarTriangleHull_right_comm a c p,
          planarTriangleHull_left_comm a p c]
      _ = _ := by rw [planarTriangleHull_split p hq]
  · exact planarTriangleHull_subset_of_mem_convex (convex_Iic r |>.linear_preimage ξ.toLinearMap)
      hpξ.le ha hqξ.le
  · exact planarTriangleHull_subset_of_mem_convex (convex_Ici r |>.linear_preimage ξ.toLinearMap)
      hpξ.ge hqξ.ge hc
  · exact planarTriangleHull_subset_of_mem_convex (convex_Ici r |>.linear_preimage ξ.toLinearMap)
      hc hpξ.ge hb

end MinMax.FlatTorus
