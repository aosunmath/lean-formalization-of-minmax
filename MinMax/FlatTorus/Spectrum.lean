import MinMax.FlatTorus.Perimeter
import MinMax.VolumeSpectrum.Width

/-!
# The polygon formula and the min-max comparison

This file defines the polygon side of the flat-torus width formula and proves
the paired-index corollary for it. The comparison with a sweepout system
takes the geometric upper bound, detection obstruction, and perimeter bound
as explicit hypotheses.
-/

namespace MinMax.FlatTorus

open scoped ENNReal

/-- The polygon variational problem at index `p`, using the threshold `p + 1`. -/
noncomputable def polygonWidth (basis : LatticeBasis) (p : ℕ) : ℝ≥0∞ :=
  ⨅ P : {P : LatticePolygon basis // p + 1 ≤ P.latticePointCount}, P.val.halfPerimeter

/-- The polygon value is attained at every index. -/
theorem exists_polygonWidth_minimizer (basis : LatticeBasis) (p : ℕ) :
    ∃ P : LatticePolygon basis, p + 1 ≤ P.latticePointCount ∧
      polygonWidth basis p = P.halfPerimeter := by
  obtain ⟨P, hP, hmin⟩ :=
    LatticePolygon.exists_min_halfPerimeter (LatticePolygon.exists_count_ge basis p)
  refine ⟨P, hP, le_antisymm ?_ ?_⟩
  · exact iInf_le
      (fun Q : {Q : LatticePolygon basis // p + 1 ≤ Q.latticePointCount} => Q.val.halfPerimeter)
      ⟨P, hP⟩
  · exact le_iInf fun Q => hmin Q.val Q.property

theorem polygonWidth_ne_top (basis : LatticeBasis) (p : ℕ) :
    polygonWidth basis p ≠ ⊤ := by
  obtain ⟨P, _, hP⟩ := exists_polygonWidth_minimizer basis p
  rw [hP]
  exact P.halfPerimeter_ne_top

/-- The polygon values occur in pairs at positive indices, beginning with 1 and 2. -/
theorem polygonWidth_pairs (basis : LatticeBasis) (k : ℕ) :
    polygonWidth basis (2 * k + 1) = polygonWidth basis (2 * k + 2) := by
  apply le_antisymm
  · apply le_iInf
    intro P
    exact iInf_le (fun Q : {Q : LatticePolygon basis // 2 * k + 2 ≤ Q.latticePointCount} =>
      Q.val.halfPerimeter) ⟨P.val, (P.val.paired_threshold k).mpr P.property⟩
  · apply le_iInf
    intro P
    exact iInf_le (fun Q : {Q : LatticePolygon basis // 2 * k + 3 ≤ Q.latticePointCount} =>
      Q.val.halfPerimeter) ⟨P.val, (P.val.paired_threshold k).mp P.property⟩

/-- The conditional min-max comparison for the torus formula. The obstruction
forces an associated polygon with at least `p + 1` lattice points on some slice. -/
theorem width_eq_polygonWidth {Cycle : Type*} (S : SweepoutSystem Cycle)
    {basis : LatticeBasis} {p : ℕ} (associated : Cycle → LatticePolygon basis)
    (upper : ∀ P : LatticePolygon basis, p + 1 ≤ P.latticePointCount →
      ∃ family, S.admissible p family ∧ S.maxMass family ≤ P.halfPerimeter)
    (obstruction : ∀ family, S.admissible p family →
      ∃ x, p + 1 ≤ (associated (S.slice family x)).latticePointCount)
    (perimeter_le_mass : ∀ c, (associated c).halfPerimeter ≤ S.mass c) :
    S.width p = polygonWidth basis p := by
  apply S.width_eq_iInf_of_competitors
    (fun P : {P : LatticePolygon basis // p + 1 ≤ P.latticePointCount} => P.val.halfPerimeter)
  · intro P
    exact upper P.val P.property
  · intro family hadm
    obtain ⟨x, hx⟩ := obstruction family hadm
    exact ⟨⟨associated (S.slice family x), hx⟩,
      (perimeter_le_mass _).trans (le_iSup (fun y => S.mass (S.slice family y)) x)⟩

end MinMax.FlatTorus
