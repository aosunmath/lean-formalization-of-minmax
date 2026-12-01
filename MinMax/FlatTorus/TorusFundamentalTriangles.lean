import MinMax.FlatTorus.PlanarTriangleSubdivision
import MinMax.FlatTorus.TorusDensityProjection

/-! # Triangles of the lattice fundamental domain -/

namespace MinMax.FlatTorus

open MeasureTheory Set

private theorem mem_planarTriangleHull_zero_iff (a b x : Plane) :
    x ∈ planarTriangleHull 0 a (a + b) ↔
      ∃ r u : ℝ, 0 ≤ u ∧ u ≤ r ∧ r ≤ 1 ∧ x = r • a + u • b := by
  have he := convexHull_triangle_eq_image (0 : Plane) a b
  simp only [zero_add] at he
  rw [planarTriangleHull, he]
  constructor
  · rintro ⟨⟨r, u⟩, hp, rfl⟩
    exact ⟨r, u, hp.1, hp.2.1, hp.2.2, rfl⟩
  · rintro ⟨r, u, h₀, h₁, h₂, rfl⟩
    exact ⟨(r, u), ⟨h₀, h₁, h₂⟩, rfl⟩

/-- The closed fundamental parallelogram is the union of its two diagonal triangles. -/
theorem parallelepiped_eq_fundamentalTriangles (basis : LatticeBasis) :
    parallelepiped basis = planarTriangleHull 0 (basis 0) (basis 0 + basis 1) ∪
      planarTriangleHull 0 (basis 1) (basis 1 + basis 0) := by
  ext x
  rw [mem_parallelepiped_iff, mem_union, mem_planarTriangleHull_zero_iff, mem_planarTriangleHull_zero_iff]
  constructor
  · rintro ⟨t, ht, h⟩
    rw [Fin.sum_univ_two] at h
    have h0 : t 0 ∈ Icc (0 : ℝ) 1 := ⟨ht.1 0, ht.2 0⟩
    have h1 : t 1 ∈ Icc (0 : ℝ) 1 := ⟨ht.1 1, ht.2 1⟩
    rcases le_total (t 1) (t 0) with hu | hu
    · exact Or.inl ⟨t 0, t 1, h1.1, hu, h0.2, h⟩
    · exact Or.inr ⟨t 1, t 0, h0.1, hu, h1.2, h.trans (add_comm _ _)⟩
  · rintro (⟨r, u, h₀, h₁, h₂, h⟩ | ⟨r, u, h₀, h₁, h₂, h⟩)
    · refine ⟨![r, u], ?_, ?_⟩
      · simpa [Set.mem_Icc, Pi.le_def, Fin.forall_fin_two] using
          And.intro (And.intro (h₀.trans h₁) h₀) (And.intro h₂ (h₁.trans h₂))
      · simpa [Fin.sum_univ_two] using h
    · refine ⟨![u, r], ?_, ?_⟩
      · simpa [Set.mem_Icc, Pi.le_def, Fin.forall_fin_two] using
          And.intro (And.intro h₀ (h₀.trans h₁)) (And.intro (h₁.trans h₂) h₂)
      · simpa [Fin.sum_univ_two] using h.trans (add_comm _ _)

/-- The two fundamental triangles have disjoint interiors up to planar area zero. -/
theorem volume_fundamentalTriangles_inter_eq_zero (basis : LatticeBasis) :
    volume (planarTriangleHull 0 (basis 0) (basis 0 + basis 1) ∩
      planarTriangleHull 0 (basis 1) (basis 1 + basis 0)) = 0 := by
  let a := basis 0
  let b := basis 1
  have hd : parallelogramDet a b ≠ 0 := signedLatticeArea_ne_zero basis
  let ξ := planarDetLinear (a + b)
  have hξa : ξ a = -parallelogramDet a b := by
    simp only [ξ, planarDetLinear_apply, parallelogramDet, PiLp.add_apply]
    ring
  have hξ : ξ ≠ 0 := by
    intro hh
    exact (neg_ne_zero.mpr hd) (hξa.symm.trans (by rw [hh, zero_apply]))
  apply measure_mono_null _ (volume_planar_linearLevel_eq_zero ξ hξ 0)
  intro x hx
  obtain ⟨r, u, _, h₁, _, h⟩ := (mem_planarTriangleHull_zero_iff a b x).mp hx.1
  obtain ⟨s, v, _, h₂, _, h'⟩ := (mem_planarTriangleHull_zero_iff b a x).mp hx.2
  have hCoord (r' u' : ℝ) : planarTriangleCoordinates 0 a b (r' • a + u' • b) = (r', u') := by
    simpa only [zero_add] using planarTriangleCoordinates_sweep 0 a b hd r' u'
  have he : (r, u) = (v, s) := by
    rw [← hCoord r u, ← hCoord v s, ← h, add_comm (v • a) (s • b), ← h']
  obtain ⟨e₁, e₂⟩ := Prod.mk.inj he
  have heu : r = u := le_antisymm (e₁.trans_le (h₂.trans_eq e₂.symm)) h₁
  change ξ x = 0
  rw [h, heu, ← smul_add, map_smul, planarDetLinear_apply]
  simp only [parallelogramDet, mul_comm, sub_self, smul_zero]

end MinMax.FlatTorus
