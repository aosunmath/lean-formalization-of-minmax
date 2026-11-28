import MinMax.FlatTorus.FrequencyOrbits
import MinMax.FlatTorus.Perimeter
import MinMax.VolumeSpectrum.Width

/-!
# The polygon variational problem for finite quotients

For the geometric quotient, the action on lattice vectors is the determinant
twist of the linear part. Its phase cocycle comes from the translations
evaluated on the corresponding dual frequencies. This file works with the
given lattice action and cocycle.
-/

namespace MinMax.FlatTorus

open scoped ENNReal

/-- A lattice polygon whose lattice points are preserved by the action. Since
its generators are lattice points, this also implies invariance of its convex hull
when the action is induced by real linear maps. -/
structure InvariantPolygon (G : Type*) (basis : LatticeBasis)
    [Group G] [MulAction G (lattice basis)] where
  polygon : LatticePolygon basis
  smul_mem (g : G) {z : lattice basis} :
    z ∈ polygon.latticePoints → g • z ∈ polygon.latticePoints

variable {G B : Type*} {basis : LatticeBasis} [Group G] [MulAction G (lattice basis)] [AddGroup B]

namespace InvariantPolygon

/-- The full lattice intersection, viewed as a subaction. -/
def frequencies (P : InvariantPolygon G basis) : SubMulAction G (lattice basis) where
  carrier := P.polygon.latticePoints
  smul_mem' g _ hz := P.smul_mem g hz

instance (P : InvariantPolygon G basis) : Finite P.frequencies :=
  inferInstanceAs (Finite P.polygon.latticePoints)

/-- The count of compatible frequency orbits in the polygon. -/
noncomputable def orbitCount (P : InvariantPolygon G basis)
    (F : FrequencyPhase G (lattice basis) B) : ℕ :=
  F.orbitCount P.frequencies

/-- Half the perimeter upstairs divided by the degree of the given quotient. -/
noncomputable def quotientCost [Finite G] (P : InvariantPolygon G basis) : ℝ≥0∞ :=
  P.polygon.halfPerimeter / (Nat.card G : ℝ≥0∞)

end InvariantPolygon

/-- The polygon infimum in the quotient formula, with orbit threshold `p + 1`. -/
noncomputable def quotientPolygonWidth [Finite G]
    (F : FrequencyPhase G (lattice basis) B) (p : ℕ) : ℝ≥0∞ :=
  ⨅ P : {P : InvariantPolygon G basis // p + 1 ≤ P.orbitCount F}, P.val.quotientCost

/-- The conditional quotient comparison. Slice detection and the perimeter
bound are supplied for the invariant families lifted from the quotient. -/
theorem width_eq_quotientPolygonWidth [Finite G] {Cycle : Type*}
    (S : SweepoutSystem Cycle) (F : FrequencyPhase G (lattice basis) B)
    {p : ℕ} (associated : Cycle → InvariantPolygon G basis)
    (upper : ∀ P : InvariantPolygon G basis, p + 1 ≤ P.orbitCount F →
      ∃ family, S.admissible p family ∧ S.maxMass family ≤ P.quotientCost)
    (obstruction : ∀ family, S.admissible p family →
      ∃ x, p + 1 ≤ (associated (S.slice family x)).orbitCount F)
    (quotientCost_le_mass : ∀ c, (associated c).quotientCost ≤ S.mass c) :
    S.width p = quotientPolygonWidth F p := by
  apply S.width_eq_iInf_of_competitors
    (fun P : {P : InvariantPolygon G basis // p + 1 ≤ P.orbitCount F} => P.val.quotientCost)
  · intro P
    exact upper P.val P.property
  · intro family hadm
    obtain ⟨x, hx⟩ := obstruction family hadm
    exact ⟨⟨associated (S.slice family x), hx⟩,
      (quotientCost_le_mass _).trans (le_iSup (fun y => S.mass (S.slice family y)) x)⟩

end MinMax.FlatTorus
