import MinMax.FlatTorus.TorusFundamentalTriangles
import MinMax.FlatTorus.TorusPolyhedralCoordinates

/-! # Projecting triangles contained in a fundamental domain -/

namespace MinMax.FlatTorus

open MeasureTheory Set

variable {basis : LatticeBasis}

private theorem eq_zero_of_add_fractionalLift_mem_fundamentalDomain (q : Torus basis) (z : lattice basis)
    (hz : (z : Plane) + torusFractionalLift basis q ∈ ZSpan.fundamentalDomain basis) : z = 0 := by
  have hzZero : ((z : Plane) : Torus basis) = 0 :=
    (QuotientAddGroup.eq_zero_iff (N := (lattice basis).toAddSubgroup) _).mpr z.property
  have hProj : (((z : Plane) + torusFractionalLift basis q : Plane) : Torus basis) = q := by
    rw [QuotientAddGroup.mk_add, hzZero, zero_add, coe_torusFractionalLift]
  have hLift := torusFractionalLift_coe_of_mem_fundamentalDomain basis hz
  rw [hProj] at hLift
  apply Subtype.ext
  exact add_right_cancel (hLift.symm.trans (zero_add _).symm)

/-- When a triangle is contained in the closed fundamental parallelogram,
its projection is almost everywhere its signed indicator on the unique lift. -/
theorem ae_torusTriangleDensity_eq_indicator_fractionalLift (a b c : Plane)
    (hSub : planarTriangleHull a b c ⊆ parallelepiped basis) :
    ∀ᵐ q ∂latticeArea basis, torusTriangleDensity basis a b c q =
      (planarTriangleHull a b c).indicator (fun _ => (triangleOrientation a b c : ℝ))
        (torusFractionalLift basis q) := by
  classical
  let f := (planarTriangleHull a b c).indicator (fun _ => (triangleOrientation a b c : ℝ))
  let u := planarTriangleDensityL1 a (b - a) (c - b)
  have hEq : (u : Plane → ℝ) =ᵐ[volume] f :=
    (ae_planarTriangleDensityL1 a (b - a) (c - b)).trans (ae_planarTriangleDensity_eq_oriented_triangle a b c)
  have hProj : ∀ᵐ q ∂latticeArea basis, torusTriangleDensity basis a b c q = projectPlanarDensity basis f q :=
    (ae_projectPlanarDensityL1 basis u).trans (ae_projectPlanarDensity_congr basis hEq)
  have hD : ∀ᵐ x ∂(volume : Measure Plane), x ∈ parallelepiped basis → x ∈ ZSpan.fundamentalDomain basis :=
    (ZSpan.fundamentalDomain_ae_parallelepiped basis volume).mono fun _ hx => (Iff.of_eq hx).mpr
  filter_upwards [hProj, ae_torusFractionalLift_all_lattice_translates basis hD] with q hq hq'
  change torusTriangleDensity basis a b c q = f (torusFractionalLift basis q)
  rw [hq]
  conv_lhs => rw [← coe_torusFractionalLift basis q, projectPlanarDensity_coe basis]
  rw [tsum_eq_single (0 : lattice basis) (fun z hz => ?_), ZeroMemClass.coe_zero, zero_add]
  apply indicator_of_notMem
  intro hm
  exact hz (eq_zero_of_add_fractionalLift_mem_fundamentalDomain q z (hq' z (hSub hm)))

end MinMax.FlatTorus
