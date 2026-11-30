import MinMax.FlatTorus.LocalOrbitGeometry
import MinMax.FlatTorus.PlanarDyadicSquares
import MinMax.FlatTorus.ArcInessentialProjection

/-!
# Disjoint affine translates of a regular square

At a point with trivial stabilizer the orbit centers are separated.
Small projected dyadic squares about that sheet stay disjoint under translation.
-/

namespace MinMax.FlatTorus.AffineTorusAction

open Metric Set
open scoped NNReal Pointwise

variable {G : Type*} [Group G] [Finite G] {basis : LatticeBasis} (A : AffineTorusAction G basis)

/-- Squares anchored at a lift of a regular point have pairwise disjoint
translates when their side length is sufficiently small. -/
theorem exists_pairwiseDisjoint_translates_of_small_regular_square (o : Plane) :
    letI := A.torusMulAction
    (∀ g : G, g • (o : Torus basis) = (o : Torus basis) → g = 1) →
    ∃ R > 0, ∀ r : ℝ, 2 * r < R →
      Pairwise (fun g h : G => Disjoint
        (g • ((fun p : Plane => (p : Torus basis)) '' planarDyadicSquare o r))
        (h • ((fun p : Plane => (p : Torus basis)) '' planarDyadicSquare o r))) := by
  let _ := A.torusMulAction
  intro hFree
  let x : Torus basis := o
  obtain ⟨R, hR, hSep⟩ := exists_radius_of_orbit_separation G (Torus basis) x
  refine ⟨R, hR, fun r hr g h hgh => ?_⟩
  let S := (fun p : Plane => (p : Torus basis)) '' planarDyadicSquare o r
  have hS : S ⊆ ball x R := by
    rintro _ ⟨p, hp, rfl⟩
    have hP := (lipschitzWith_torusProjection basis).dist_le_mul p o
    rw [NNReal.coe_one, one_mul] at hP
    exact (hP.trans (planarDyadicSquare_subset_closedBall o r hp)).trans_lt hr
  have hSmul (k : G) : k • S ⊆ ball (k • x) R := by
    rintro y ⟨z, hz, rfl⟩
    change dist (k • z) (k • x) < R
    rw [(A.isometry_smul k).dist_eq]
    exact hS hz
  have hNe : (h⁻¹ * g) • x ≠ x := by
    intro he
    have hh := congrArg (h * ·) (hFree (h⁻¹ * g) he)
    apply hgh
    simpa only [← mul_assoc, mul_inv_cancel, one_mul, mul_one] using hh
  have hDist := (A.isometry_smul h⁻¹).dist_eq (g • x) (h • x)
  rw [← mul_smul, inv_smul_smul] at hDist
  have hCenters : 2 * R ≤ dist (g • x) (h • x) := (hSep _ hNe).trans_eq hDist
  apply disjoint_left.mpr
  intro y hy hz
  have hy' := mem_ball.mp (hSmul g hy)
  have hz' := mem_ball.mp (hSmul h hz)
  have hTogether := dist_triangle (g • x) y (h • x)
  rw [dist_comm (g • x) y] at hTogether
  linarith

end MinMax.FlatTorus.AffineTorusAction
