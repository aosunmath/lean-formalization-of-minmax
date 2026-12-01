import MinMax.FlatTorus.PlanarTriangleSubdivision

/-! # Refinement of a planar triangle by finitely many lines -/

namespace MinMax.FlatTorus

open MeasureTheory Set

private abbrev Vertices := Plane × Plane × Plane

private def hull (t : Vertices) : Set Plane := planarTriangleHull t.1 t.2.1 t.2.2

private def liesToOneSide (ξ : Plane →L[ℝ] ℝ) (r : ℝ) (S : Set Plane) : Prop :=
  S ⊆ {x | ξ x ≤ r} ∨ S ⊆ {x | r ≤ ξ x}

private def refines (ts : List Vertices) (S : Set Plane) : Prop :=
  (∀ t ∈ ts, hull t ⊆ S) ∧
    S.indicator (1 : Plane → ℝ) =ᵐ[volume]
      fun x => (ts.map fun t => (hull t).indicator (1 : Plane → ℝ) x).sum

private theorem indicator_split {a b p : Plane} (c : Plane) (hp : p ∈ segment ℝ a b) :
    (planarTriangleHull c a b).indicator (1 : Plane → ℝ) =ᵐ[volume] fun x =>
      (planarTriangleHull c a p).indicator (1 : Plane → ℝ) x +
        (planarTriangleHull c p b).indicator (1 : Plane → ℝ) x := by
  classical
  let A := planarTriangleHull c a p
  let B := planarTriangleHull c p b
  have hNull : ∀ᵐ x ∂(volume : Measure Plane), x ∉ A ∩ B := by
    apply ae_iff.mpr
    rw [show {x | ¬ x ∉ A ∩ B} = A ∩ B by ext x; simp]
    exact volume_planarTriangleHull_split_inter_eq_zero c hp
  rw [planarTriangleHull_split c hp]
  filter_upwards [hNull] with x hx
  by_cases ha : x ∈ A <;> by_cases hb : x ∈ B
  · exact (hx ⟨ha, hb⟩).elim
  all_goals
    change (A ∪ B).indicator (1 : Plane → ℝ) x = A.indicator (1 : Plane → ℝ) x + B.indicator (1 : Plane → ℝ) x
    simp [ha, hb]

private theorem hull_left_comm (a b c : Plane) : hull (a, b, c) = hull (b, a, c) := by
  change convexHull ℝ ({a, b, c} : Set Plane) = convexHull ℝ ({b, a, c} : Set Plane)
  rw [insert_comm]

private theorem hull_right_comm (a b c : Plane) : hull (a, b, c) = hull (a, c, b) := by
  change convexHull ℝ ({a, b, c} : Set Plane) = convexHull ℝ ({a, c, b} : Set Plane)
  congr 1
  ext x
  simp only [mem_insert_iff, mem_singleton_iff]
  tauto

private theorem refines_singleton (t : Vertices) : refines [t] (hull t) := by
  refine ⟨?_, ?_⟩
  · simp
  · simp

private theorem refine_of_one_low_vertex (ξ : Plane →L[ℝ] ℝ) {r : ℝ} {a b c : Plane}
    (ha : ξ a ≤ r) (hb : r ≤ ξ b) (hc : r ≤ ξ c) :
    ∃ ts : List Vertices, refines ts (hull (a, b, c)) ∧ ∀ t ∈ ts, liesToOneSide ξ r (hull t) := by
  obtain ⟨p, hp, q, hq, _, _, hUnion, h₁, h₂, h₃⟩ := planarTriangleHull_split_linearLevel ξ ha hb hc
  refine ⟨[(p, a, q), (p, q, c), (c, p, b)], ⟨?_, ?_⟩, ?_⟩
  · intro t ht
    change hull t ⊆ planarTriangleHull a b c
    rw [hUnion]
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl | rfl
    · exact subset_union_left.trans subset_union_left
    · exact subset_union_right.trans subset_union_left
    · exact subset_union_right
  · have hA : hull (a, b, c) = planarTriangleHull c a b :=
      (hull_right_comm a b c).trans (hull_left_comm a c b)
    have hB : planarTriangleHull c a p = planarTriangleHull p a c :=
      ((hull_left_comm c a p).trans (hull_right_comm a c p)).trans (hull_left_comm a p c)
    rw [hA]
    have hFirst := indicator_split c hp
    rw [hB] at hFirst
    filter_upwards [hFirst, indicator_split p hq] with x hx hx'
    simpa only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, hull, add_assoc, hx'] using hx
  · intro t ht
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl | rfl
    · exact Or.inl h₁
    · exact Or.inr h₂
    · exact Or.inr h₃

private theorem refine_of_one_high_vertex (ξ : Plane →L[ℝ] ℝ) {r : ℝ} {a b c : Plane}
    (ha : r ≤ ξ a) (hb : ξ b ≤ r) (hc : ξ c ≤ r) :
    ∃ ts : List Vertices, refines ts (hull (a, b, c)) ∧ ∀ t ∈ ts, liesToOneSide ξ r (hull t) := by
  obtain ⟨ts, href, hts⟩ := refine_of_one_low_vertex (-ξ) (r := -r)
    (show (-ξ) a ≤ -r by simpa only [neg_apply, neg_le_neg_iff] using ha)
    (show -r ≤ (-ξ) b by simpa only [neg_apply, neg_le_neg_iff] using hb)
    (show -r ≤ (-ξ) c by simpa only [neg_apply, neg_le_neg_iff] using hc)
  refine ⟨ts, href, fun t ht => ?_⟩
  simpa only [liesToOneSide, neg_apply, neg_le_neg_iff, or_comm] using hts t ht

private theorem refine_of_linearLevel (ξ : Plane →L[ℝ] ℝ) (r : ℝ) (a b c : Plane) :
    ∃ ts : List Vertices, refines ts (hull (a, b, c)) ∧ ∀ t ∈ ts, liesToOneSide ξ r (hull t) := by
  by_cases ha : ξ a ≤ r <;> by_cases hb : ξ b ≤ r <;> by_cases hc : ξ c ≤ r
  · refine ⟨[(a, b, c)], refines_singleton _, fun t ht => ?_⟩
    obtain rfl := List.mem_singleton.mp ht
    refine Or.inl (convexHull_min ?_ ((convex_Iic r).linear_preimage ξ.toLinearMap))
    simpa only [insert_subset_iff, singleton_subset_iff, mem_ofPred_eq, mem_preimage, mem_Iic] using
      And.intro ha (And.intro hb hc)
  · rw [hull_right_comm a b c, hull_left_comm a c b]
    exact refine_of_one_high_vertex ξ (le_of_not_ge hc) ha hb
  · rw [hull_left_comm a b c]
    exact refine_of_one_high_vertex ξ (le_of_not_ge hb) ha hc
  · exact refine_of_one_low_vertex ξ ha (le_of_not_ge hb) (le_of_not_ge hc)
  · exact refine_of_one_high_vertex ξ (le_of_not_ge ha) hb hc
  · rw [hull_left_comm a b c]
    exact refine_of_one_low_vertex ξ hb (le_of_not_ge ha) (le_of_not_ge hc)
  · rw [hull_right_comm a b c, hull_left_comm a c b]
    exact refine_of_one_low_vertex ξ hc (le_of_not_ge ha) (le_of_not_ge hb)
  · refine ⟨[(a, b, c)], refines_singleton _, fun t ht => ?_⟩
    obtain rfl := List.mem_singleton.mp ht
    refine Or.inr (convexHull_min ?_ ((convex_Ici r).linear_preimage ξ.toLinearMap))
    simpa only [insert_subset_iff, singleton_subset_iff, mem_ofPred_eq, mem_preimage, mem_Ici] using
      And.intro (le_of_not_ge ha) (And.intro (le_of_not_ge hb) (le_of_not_ge hc))

private theorem exists_refines_lines (lines : List ((Plane →L[ℝ] ℝ) × ℝ)) (S : Vertices) :
    ∃ ts : List Vertices, refines ts (hull S) ∧
      ∀ t ∈ ts, ∀ l ∈ lines, liesToOneSide l.1 l.2 (hull t) := by
  induction lines with
  | nil => exact ⟨[S], refines_singleton S, by simp⟩
  | cons l ls ih =>
    obtain ⟨ts, hts, hSide⟩ := ih
    choose pieces hp hs using fun t : Vertices => refine_of_linearLevel l.1 l.2 t.1 t.2.1 t.2.2
    refine ⟨ts.flatMap pieces, ⟨?_, ?_⟩, ?_⟩
    · intro t ht
      obtain ⟨u, hu, hut⟩ := List.mem_flatMap.mp ht
      exact ((hp u).1 t hut).trans (hts.1 u hu)
    · let value (t : Vertices) (x : Plane) := (hull t).indicator (1 : Plane → ℝ) x
      have hComb (vs : List Vertices) : ∀ᵐ x ∂(volume : Measure Plane),
          (vs.map fun t => value t x).sum = ((vs.flatMap pieces).map fun t => value t x).sum := by
        induction vs with
        | nil => simp
        | cons v vs hvs =>
          filter_upwards [(hp v).2, hvs] with x hx hxs
          change value v x = ((pieces v).map fun t => value t x).sum at hx
          rw [List.flatMap_cons, List.map_append, List.sum_append, List.map_cons, List.sum_cons, hx, hxs]
      exact hts.2.trans (hComb ts)
    · intro t ht m hm
      obtain ⟨u, hu, hut⟩ := List.mem_flatMap.mp ht
      rcases List.mem_cons.mp hm with rfl | hm
      · exact hs u t hut
      · exact (hSide u hu m hm).imp (((hp u).1 t hut).trans ·) (((hp u).1 t hut).trans ·)

/-- A finite set of lines refines a triangle into finitely many triangles.
Each piece stays to one side of each line, and the indicator functions
sum to the original triangle indicator almost everywhere. -/
theorem exists_planarTriangle_refinement_by_lines (lines : List ((Plane →L[ℝ] ℝ) × ℝ)) (a b c : Plane) :
    ∃ ts : List (Plane × Plane × Plane),
      (∀ t ∈ ts, planarTriangleHull t.1 t.2.1 t.2.2 ⊆ planarTriangleHull a b c) ∧
      (∀ t ∈ ts, ∀ l ∈ lines,
        planarTriangleHull t.1 t.2.1 t.2.2 ⊆ {x | l.1 x ≤ l.2} ∨
          planarTriangleHull t.1 t.2.1 t.2.2 ⊆ {x | l.2 ≤ l.1 x}) ∧
      (planarTriangleHull a b c).indicator (1 : Plane → ℝ) =ᵐ[volume]
        fun x => (ts.map fun t => (planarTriangleHull t.1 t.2.1 t.2.2).indicator (1 : Plane → ℝ) x).sum := by
  obtain ⟨ts, hts, hs⟩ := exists_refines_lines lines (a, b, c)
  exact ⟨ts, hts.1, hs, hts.2⟩

end MinMax.FlatTorus
