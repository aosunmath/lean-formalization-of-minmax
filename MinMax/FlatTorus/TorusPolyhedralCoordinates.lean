import MinMax.FlatTorus.PlanarTriangleCoordinates
import MinMax.FlatTorus.TorusPolyhedralBoundaryKernel

/-! # Planar representatives of projected polyhedral densities -/

namespace MinMax.FlatTorus

open MeasureTheory Set

variable {basis : LatticeBasis}

/-- The integer orientation of a triangle, zero for a degenerate triangle. -/
noncomputable def triangleOrientation (a b c : Plane) : ℤ :=
  if parallelogramDet (b - a) (c - b) = 0 then 0
  else if 0 < parallelogramDet (b - a) (c - b) then 1 else -1

theorem ae_planarTriangleDensity_eq_oriented_triangle (a b c : Plane) :
    planarTriangleDensity a (b - a) (c - b) =ᵐ[volume]
      (convexHull ℝ ({a, b, c} : Set Plane)).indicator (fun _ => (triangleOrientation a b c : ℝ)) := by
  by_cases h : parallelogramDet (b - a) (c - b) = 0
  · filter_upwards [] with x
    simp [triangleOrientation, h, planarTriangleDensity, planarAffineImageDensity]
  · have h₁ : a + (b - a) = b := by abel
    have h₂ : b + (c - b) = c := by abel
    rw [triangleOrientation, ite_eq_right h]
    push_cast
    simpa only [h₁, h₂] using ae_planarTriangleDensity_eq_indicator_convexHull a (b - a) (c - b) h

/-- Each projected signed triangle is almost everywhere a finite sum of
closed triangle indicators evaluated on translates of its fundamental lift. -/
theorem exists_finset_torusTriangleDensity_eq_convexHull_sum (a b c : Plane) :
    ∃ s : Finset (lattice basis), ∀ᵐ q ∂latticeArea basis,
      torusTriangleDensity basis a b c q = ∑ z ∈ s,
        (convexHull ℝ ({a, b, c} : Set Plane)).indicator
          (fun _ => (triangleOrientation a b c : ℝ)) ((z : Plane) + torusFractionalLift basis q) := by
  obtain ⟨s, hs⟩ := exists_finset_torusTriangleDensity_eq_sum (basis := basis) a b c
  have ht := ae_torusFractionalLift_all_lattice_translates basis
    (ae_planarTriangleDensity_eq_oriented_triangle a b c)
  refine ⟨s, ?_⟩
  filter_upwards [hs, ht] with q hq hq'
  rw [hq]
  exact Finset.sum_congr rfl fun z _ => hq' z

/-- A projected polyhedral density is almost everywhere a finite signed sum
of triangle indicators on lattice translates of the fundamental domain. -/
theorem exists_triangle_indicators_of_torusPolyhedralDensity (u : torusPolyhedralDensities basis) :
    ∃ (c : (Plane × Plane × Plane) →₀ ℤ) (s : (Plane × Plane × Plane) → Finset (lattice basis)),
      ∀ᵐ q ∂latticeArea basis, u.val q =
        ∑ t ∈ c.support, (c t : ℝ) * ∑ z ∈ s t,
          (convexHull ℝ ({t.1, t.2.1, t.2.2} : Set Plane)).indicator
            (fun _ => (triangleOrientation t.1 t.2.1 t.2.2 : ℝ)) ((z : Plane) + torusFractionalLift basis q) := by
  classical
  obtain ⟨c, hc⟩ := exists_integer_triangle_combination u
  choose s hs using fun t : Plane × Plane × Plane =>
    exists_finset_torusTriangleDensity_eq_convexHull_sum (basis := basis) t.1 t.2.1 t.2.2
  refine ⟨c, s, ?_⟩
  let v (t : Plane × Plane × Plane) := torusTriangleDensity basis t.1 t.2.1 t.2.2
  have hSum : u.val = ∑ t ∈ c.support, (c t : ℝ) • v t := by
    simpa only [Finsupp.sum, Int.cast_smul_eq_zsmul] using hc
  have hTerm := Filter.eventually_all_finset c.support |>.mpr fun t _ =>
    (Lp.coeFn_smul (c t : ℝ) (v t)).trans ((hs t).mono fun q hq => by rw [Pi.smul_apply, smul_eq_mul, hq])
  rw [hSum]
  filter_upwards [Lp.coeFn_finsetSum c.support (fun t => (c t : ℝ) • v t), hTerm] with q hq he
  change (∑ t ∈ c.support, (c t : ℝ) • v t) q = _ at hq
  rw [hq, Finset.sum_apply]
  exact Finset.sum_congr rfl fun t ht => he t ht

end MinMax.FlatTorus
