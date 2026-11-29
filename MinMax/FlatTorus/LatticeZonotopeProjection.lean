import MinMax.FlatTorus.LatticeZonotope
import MinMax.FlatTorus.Fourier
import Mathlib.Algebra.Order.Group.Pointwise.Interval
import Mathlib.Data.Int.Interval

/-!
# Integer projection levels of a lattice zonotope

An integer linear projection has an interval as its image. The endpoints
are the sums of the negative and positive projected generators. The
number of integer levels in that interval is one plus its length.
-/

namespace MinMax.FlatTorus

open Set
open scoped Pointwise

variable {basis : LatticeBasis}

theorem zonotopeCarrier_nil : zonotopeCarrier ([] : List (lattice basis)) = {0} := by
  simp [zonotopeCarrier, zonotopeEndpoints]

theorem isCompact_zonotopeCarrier (r : List (lattice basis)) : IsCompact (zonotopeCarrier r) :=
  ((Finset.finite_toSet _).image Subtype.val).isCompact_convexHull ℝ

theorem convex_zonotopeCarrier (r : List (lattice basis)) : Convex ℝ (zonotopeCarrier r) :=
  convex_convexHull ℝ _

private theorem sum_min_le_sum_max {R : Type*} [LinearOrder R] [AddCommMonoid R] [IsOrderedAddMonoid R]
    (r : List (lattice basis)) (g : lattice basis → R) :
    (r.map fun e => min 0 (g e)).sum ≤ (r.map fun e => max 0 (g e)).sum := by
  induction r with
  | nil => rfl
  | cons z r ih =>
    exact add_le_add ((min_le_left _ _).trans (le_max_left _ _)) ih

/-- Every linear projection of the zonotope is the interval between the endpoint sums. -/
theorem linearImage_zonotopeCarrier (F : Plane →ₗ[ℝ] ℝ) (r : List (lattice basis)) :
    F '' zonotopeCarrier r = Icc (r.map fun e : lattice basis => min 0 (F (e : Plane))).sum
      (r.map fun e : lattice basis => max 0 (F (e : Plane))).sum := by
  induction r with
  | nil => simp [zonotopeCarrier_nil]
  | cons e r ih =>
    rw [zonotopeCarrier_cons, show F '' (segment ℝ 0 (e : Plane) + zonotopeCarrier r) =
      F '' segment ℝ 0 (e : Plane) + F '' zonotopeCarrier r from Set.image_add F, ih]
    rw [show F '' segment ℝ 0 (e : Plane) = segment ℝ (F 0) (F (e : Plane)) from image_segment ℝ F.toAffineMap _ _,
      map_zero, segment_eq_Icc', Icc_add_Icc ((min_le_left _ _).trans (le_max_left _ _))
        (sum_min_le_sum_max r fun z => F (z : Plane))]
    rfl

private theorem encard_int_Icc (a b : ℤ) : (Icc a b).encard = ((b + 1 - a).toNat : ℕ∞) := by
  rw [← Finset.coe_Icc, Set.encard_coe_eq_coe_finsetCard, Int.card_Icc]

private theorem int_sum_max_sub_sum_min (r : List (lattice basis)) (g : lattice basis → ℤ) :
    (r.map fun e => max 0 (g e)).sum - (r.map fun e => min 0 (g e)).sum =
      ((r.map fun e => (g e).natAbs).sum : ℤ) := by
  induction r with
  | nil => simp
  | cons e r ih =>
    have h (k : ℤ) : max 0 k - min 0 k = k.natAbs := by
      rcases le_total 0 k with hk | hk
      · rw [max_eq_right hk, min_eq_left hk, sub_zero, Int.natAbs_of_nonneg hk]
      · rw [max_eq_left hk, min_eq_right hk, zero_sub, ← Int.natAbs_neg k,
          Int.natAbs_of_nonneg (neg_nonneg.mpr hk)]
    simp only [List.map_cons, List.sum_cons, Int.natCast_add]
    linarith only [ih, h (g e)]

/-- In determinant coordinates, the number of integer projection levels is
one plus the sum of the absolute determinants of the generators. -/
theorem encard_integer_determinant_levels (z : lattice basis) (r : List (lattice basis)) :
    {m : ℤ | (m : ℝ) ∈ detInBasis basis (z : Plane) '' zonotopeCarrier r}.encard =
      ((1 + (r.map fun e => (latticeFrequency basis z e).natAbs).sum : ℕ) : ℕ∞) := by
  let g := latticeFrequency basis z
  let lo := (r.map fun e => min 0 (g e)).sum
  let hi := (r.map fun e => max 0 (g e)).sum
  have hLo : (lo : ℝ) = (r.map fun e : lattice basis => min 0 (detInBasis basis (z : Plane) (e : Plane))).sum := by
    simp [lo, g, Int.cast_list_sum, latticeFrequency_cast]
  have hHi : (hi : ℝ) = (r.map fun e : lattice basis => max 0 (detInBasis basis (z : Plane) (e : Plane))).sum := by
    simp [hi, g, Int.cast_list_sum, latticeFrequency_cast]
  rw [linearImage_zonotopeCarrier, ← hLo, ← hHi]
  have hSet : {m : ℤ | (m : ℝ) ∈ Icc (lo : ℝ) (hi : ℝ)} = Icc lo hi := by
    ext m
    simp
  rw [hSet, encard_int_Icc]
  have hDif := int_sum_max_sub_sum_min r g
  change hi - lo = ((r.map fun e => (g e).natAbs).sum : ℤ) at hDif
  have hNat : (hi + 1 - lo).toNat = 1 + (r.map fun e => (g e).natAbs).sum := by omega
  rw [hNat]

end MinMax.FlatTorus
