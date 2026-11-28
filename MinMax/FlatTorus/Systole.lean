import MinMax.FlatTorus.Spectrum

/-!
# The first two polygon values

The shortest nonzero lattice vector gives an admissible centered segment at
index one. Conversely, any admissible polygon contains a nonzero lattice point,
and the projection bound makes its half-perimeter at least twice the lattice
systole. The paired-index equality then gives the value at index two.
-/

namespace MinMax.FlatTorus

open scoped ENNReal

/-- The lattice systole, the infimum of the lengths of nonzero lattice vectors. -/
noncomputable def latticeSystole (basis : LatticeBasis) : ℝ≥0∞ :=
  ⨅ z : {z : lattice basis // z ≠ 0}, ENNReal.ofReal ‖(z.val : Plane)‖

theorem latticeSystole_le_norm {basis : LatticeBasis} {z : lattice basis} (hz : z ≠ 0) :
    latticeSystole basis ≤ ENNReal.ofReal ‖(z : Plane)‖ :=
  iInf_le (fun v : {v : lattice basis // v ≠ 0} => ENNReal.ofReal ‖(v.val : Plane)‖) ⟨z, hz⟩

/-- Discreteness and full rank give a shortest nonzero vector. -/
theorem exists_latticeSystole_eq (basis : LatticeBasis) :
    ∃ z : lattice basis, z ≠ 0 ∧ latticeSystole basis = ENNReal.ofReal ‖(z : Plane)‖ := by
  let v₀ : lattice basis := ⟨basis 0, Submodule.subset_span (Set.mem_range_self 0)⟩
  have hv₀ : v₀ ≠ 0 := fun h => basis.ne_zero 0 (congrArg Subtype.val h)
  let s : Set (lattice basis) := {z | z ≠ 0 ∧ ‖(z : Plane)‖ ≤ ‖(v₀ : Plane)‖}
  have hs : s.Finite := by
    apply (finite_lattice_inter basis (s := Metric.closedBall 0 ‖(v₀ : Plane)‖)
      Metric.isBounded_closedBall).subset
    intro z hz
    simpa [Metric.mem_closedBall, dist_zero_right] using hz.2
  have hs₀ : s.Nonempty := ⟨v₀, hv₀, le_rfl⟩
  obtain ⟨z, hz, hmin⟩ := s.exists_min_image (fun v => ‖(v : Plane)‖) hs hs₀
  refine ⟨z, hz.1, le_antisymm (latticeSystole_le_norm hz.1) ?_⟩
  apply le_iInf
  intro v
  apply ENNReal.ofReal_le_ofReal
  by_cases h : ‖(v.val : Plane)‖ ≤ ‖(v₀ : Plane)‖
  · exact hmin v.val ⟨v.property, h⟩
  · exact hz.2.trans (le_of_not_ge h)

namespace LatticePolygon

/-- The count reaches two exactly when the polygon contains a nonzero lattice point. -/
theorem two_le_latticePointCount_iff {basis : LatticeBasis} (P : LatticePolygon basis) :
    2 ≤ P.latticePointCount ↔ ∃ z ∈ P.latticePoints, z ≠ 0 := by
  classical
  constructor
  · intro hcount
    by_contra! h
    have hone : Fintype.card P.latticePoints ≤ 1 :=
      Fintype.card_le_one_iff.mpr fun x y => Subtype.ext ((h _ x.property).trans
        (h _ y.property).symm)
    change 2 ≤ Fintype.card P.latticePoints at hcount
    omega
  · rintro ⟨z, hz, hne⟩
    by_contra! hcount
    have hone : Fintype.card P.latticePoints ≤ 1 := by
      change Fintype.card P.latticePoints < 2 at hcount
      omega
    have he := Fintype.card_le_one_iff.mp hone ⟨z, hz⟩ ⟨0, P.zero_mem_carrier⟩
    exact hne (congrArg Subtype.val he)

end LatticePolygon

/-- The first polygon value equals twice the lattice systole. -/
theorem polygonWidth_one_eq_two_mul_latticeSystole (basis : LatticeBasis) :
    polygonWidth basis 1 = 2 * latticeSystole basis := by
  have hscale (z : Plane) : ENNReal.ofReal (2 * ‖z‖) = 2 * ENNReal.ofReal ‖z‖ := by
    rw [ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_ofNat]
  apply le_antisymm
  · obtain ⟨z, hz, hshort⟩ := exists_latticeSystole_eq basis
    let P := LatticePolygon.ofSegment z
    have hzP : z ∈ P.latticePoints :=
      P.mem_carrier_of_mem_generators (by classical simp [P, LatticePolygon.ofSegment])
    have hcount := P.two_le_latticePointCount_iff.mpr ⟨z, hzP, hz⟩
    calc
      polygonWidth basis 1 ≤ P.halfPerimeter :=
        iInf_le (fun Q : {Q : LatticePolygon basis // 1 + 1 ≤ Q.latticePointCount} =>
          Q.val.halfPerimeter) ⟨P, hcount⟩
      _ = 2 * latticeSystole basis := by
        rw [hshort, ← hscale, LatticePolygon.halfPerimeter_ofSegment]
  · apply le_iInf
    intro P
    obtain ⟨z, hzP, hne⟩ := P.val.two_le_latticePointCount_iff.mp P.property
    calc
      2 * latticeSystole basis ≤ 2 * ENNReal.ofReal ‖(z : Plane)‖ :=
        (ENNReal.mul_le_mul_iff_right (by norm_num) (by norm_num)).mpr
          (latticeSystole_le_norm hne)
      _ = ENNReal.ofReal (2 * ‖(z : Plane)‖) := (hscale z).symm
      _ ≤ P.val.halfPerimeter := P.val.ofReal_two_mul_norm_le_halfPerimeter hzP

/-- The second polygon value equals twice the lattice systole. -/
theorem polygonWidth_two_eq_two_mul_latticeSystole (basis : LatticeBasis) :
    polygonWidth basis 2 = 2 * latticeSystole basis :=
  (polygonWidth_pairs basis 0).symm.trans (polygonWidth_one_eq_two_mul_latticeSystole basis)

end MinMax.FlatTorus
