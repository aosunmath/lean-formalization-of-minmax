import MinMax.FlatTorus.Perimeter
import Mathlib.Algebra.BigOperators.Group.List.Lemmas
import Mathlib.Analysis.Convex.Combination

/-!
# Centered lattice zonotopes

The convex hull of the endpoint sums is the Minkowski sum of the
generating segments. If the sum of the generators is twice a lattice
point, translating by that center produces a centered lattice polygon.
-/

namespace MinMax.FlatTorus

open Set
open scoped Pointwise InnerProductSpace

variable {basis : LatticeBasis}

/-- All endpoint sums obtained by selecting occurrences from the list. -/
noncomputable def zonotopeEndpoints : List (lattice basis) → Finset (lattice basis)
  | [] => {0}
  | e :: r => by
    classical
    exact zonotopeEndpoints r ∪ (zonotopeEndpoints r).image (fun v => e + v)

theorem mem_zonotopeEndpoints_cons {e v : lattice basis} {r : List (lattice basis)} :
    v ∈ zonotopeEndpoints (e :: r) ↔ v ∈ zonotopeEndpoints r ∨
      ∃ w ∈ zonotopeEndpoints r, e + w = v := by
  classical
  simp only [zonotopeEndpoints, Finset.mem_union, Finset.mem_image]

theorem zero_mem_zonotopeEndpoints (r : List (lattice basis)) : 0 ∈ zonotopeEndpoints r := by
  induction r with
  | nil => simp [zonotopeEndpoints]
  | cons e r ih => exact mem_zonotopeEndpoints_cons.mpr (Or.inl ih)

theorem sum_sub_mem_zonotopeEndpoints {r : List (lattice basis)} {v : lattice basis}
    (hv : v ∈ zonotopeEndpoints r) : r.sum - v ∈ zonotopeEndpoints r := by
  induction r generalizing v with
  | nil => simpa [zonotopeEndpoints] using hv
  | cons e r ih =>
    rcases mem_zonotopeEndpoints_cons.mp hv with hv' | ⟨w, hw, rfl⟩
    · exact mem_zonotopeEndpoints_cons.mpr (Or.inr ⟨r.sum - v, ih hv', by simp [add_sub_assoc]⟩)
    · exact mem_zonotopeEndpoints_cons.mpr (Or.inl (by simpa [add_sub_add_left_eq_sub] using ih hw))

/-- The actual centered lattice polygon of the zonotope. -/
noncomputable def centeredZonotope (r : List (lattice basis)) (c : lattice basis)
    (hc : c + c = r.sum) : LatticePolygon basis := by
  classical
  refine { generators := (zonotopeEndpoints r).image (fun v => v - c)
           nonempty_generators := ⟨-c, Finset.mem_image.mpr ⟨0, zero_mem_zonotopeEndpoints r, by simp⟩⟩
           neg_mem_generators := ?_ }
  intro z hz
  obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hz
  apply Finset.mem_image.mpr
  refine ⟨r.sum - v, sum_sub_mem_zonotopeEndpoints hv, ?_⟩
  rw [← hc]
  abel

/-- The original endpoint hull before centering. -/
def zonotopeCarrier (r : List (lattice basis)) : Set Plane :=
  convexHull ℝ (Subtype.val '' (zonotopeEndpoints r : Set (lattice basis)))

theorem zonotopeCarrier_cons (e : lattice basis) (r : List (lattice basis)) :
    zonotopeCarrier (e :: r) = segment ℝ 0 (e : Plane) + zonotopeCarrier r := by
  have h : Subtype.val '' (zonotopeEndpoints (e :: r) : Set (lattice basis)) =
      ({0, (e : Plane)} : Set Plane) + (Subtype.val '' (zonotopeEndpoints r : Set (lattice basis))) := by
    ext p
    constructor
    · rintro ⟨v, hv, rfl⟩
      rcases mem_zonotopeEndpoints_cons.mp hv with hv' | ⟨w, hw, rfl⟩
      · exact mem_add.mpr ⟨0, by simp, (v : Plane), ⟨v, hv', rfl⟩, zero_add _⟩
      · exact mem_add.mpr ⟨(e : Plane), by simp, (w : Plane), ⟨w, hw, rfl⟩, rfl⟩
    · intro hp
      obtain ⟨y, hy, z, ⟨v, hv, rfl⟩, rfl⟩ := mem_add.mp hp
      simp only [mem_insert_iff, mem_singleton_iff] at hy
      rcases hy with rfl | rfl
      · exact ⟨v, mem_zonotopeEndpoints_cons.mpr (Or.inl hv), (zero_add _).symm⟩
      · exact ⟨e + v, mem_zonotopeEndpoints_cons.mpr (Or.inr ⟨v, hv, rfl⟩), rfl⟩
  simp only [zonotopeCarrier, h, convexHull_add, convexHull_pair]

private noncomputable def positiveProjectionSum (u : Plane) (r : List (lattice basis)) : ℝ :=
  (r.map fun e => max 0 ⟪u, (e : Plane)⟫_ℝ).sum

private theorem inner_le_positiveProjectionSum (u : Plane) {r : List (lattice basis)} {v : lattice basis}
    (hv : v ∈ zonotopeEndpoints r) : ⟪u, (v : Plane)⟫_ℝ ≤ positiveProjectionSum u r := by
  induction r generalizing v with
  | nil =>
    have : v = 0 := by simpa [zonotopeEndpoints] using hv
    simp [this, positiveProjectionSum]
  | cons e r ih =>
    change _ ≤ max 0 ⟪u, (e : Plane)⟫_ℝ + positiveProjectionSum u r
    rcases mem_zonotopeEndpoints_cons.mp hv with hv' | ⟨w, hw, rfl⟩
    · exact (ih hv').trans (le_add_of_nonneg_left (le_max_left _ _))
    · rw [Submodule.coe_add, inner_add_right]
      exact add_le_add (le_max_right _ _) (ih hw)

private theorem exists_inner_eq_positiveProjectionSum (u : Plane) (r : List (lattice basis)) :
    ∃ v ∈ zonotopeEndpoints r, ⟪u, (v : Plane)⟫_ℝ = positiveProjectionSum u r := by
  induction r with
  | nil => exact ⟨0, by simp [zonotopeEndpoints], by simp [positiveProjectionSum]⟩
  | cons e r ih =>
    obtain ⟨v, hv, hEq⟩ := ih
    by_cases he : 0 ≤ ⟪u, (e : Plane)⟫_ℝ
    · refine ⟨e + v, mem_zonotopeEndpoints_cons.mpr (Or.inr ⟨v, hv, rfl⟩), ?_⟩
      change _ = max 0 ⟪u, (e : Plane)⟫_ℝ + positiveProjectionSum u r
      rw [Submodule.coe_add, inner_add_right, max_eq_right he, hEq]
    · refine ⟨v, mem_zonotopeEndpoints_cons.mpr (Or.inl hv), ?_⟩
      change _ = max 0 ⟪u, (e : Plane)⟫_ℝ + positiveProjectionSum u r
      rw [max_eq_left (le_of_not_ge he), zero_add, hEq]

private theorem two_mul_positiveProjectionSum (u : Plane) (r : List (lattice basis)) :
    2 * positiveProjectionSum u r =
      ⟪u, (r.sum : Plane)⟫_ℝ + (r.map fun e => |⟪u, (e : Plane)⟫_ℝ|).sum := by
  induction r with
  | nil => simp [positiveProjectionSum]
  | cons e r ih =>
    have h (s : ℝ) : 2 * max 0 s = s + |s| := by
      rcases le_total 0 s with hs | hs
      · rw [max_eq_right hs, abs_of_nonneg hs, two_mul]
      · rw [max_eq_left hs, abs_of_nonpos hs, mul_zero, add_neg_cancel]
    change 2 * (max 0 ⟪u, (e : Plane)⟫_ℝ + positiveProjectionSum u r) =
      ⟪u, ((e + r.sum : lattice basis) : Plane)⟫_ℝ +
        (|⟪u, (e : Plane)⟫_ℝ| + (r.map fun v => |⟪u, (v : Plane)⟫_ℝ|).sum)
    rw [mul_add, h, ih, Submodule.coe_add, inner_add_right]
    abel

/-- The support function is half the sum of the absolute projected generators. -/
theorem support_centeredZonotope (r : List (lattice basis)) (c : lattice basis) (hc : c + c = r.sum) (u : Plane) :
    (centeredZonotope r c hc).support u = (r.map fun e => |⟪u, (e : Plane)⟫_ℝ|).sum / 2 := by
  classical
  let P := centeredZonotope r c hc
  have hP : P.support u = positiveProjectionSum u r - ⟪u, (c : Plane)⟫_ℝ := by
    apply le_antisymm
    · apply Finset.sup'_le
      intro v hv
      change v ∈ (zonotopeEndpoints r).image (fun w => w - c) at hv
      obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hv
      rw [Submodule.coe_sub, inner_sub_right]
      exact sub_le_sub_right (inner_le_positiveProjectionSum u hw) _
    · obtain ⟨v, hv, he⟩ := exists_inner_eq_positiveProjectionSum u r
      have hv' : v - c ∈ P.generators := by
        apply Finset.mem_image.mpr
        exact ⟨v, hv, rfl⟩
      have h := P.inner_le_support (P.mem_carrier_of_mem_generators hv') u
      rw [Submodule.coe_sub, inner_sub_right, he] at h
      exact h
  rw [show (centeredZonotope r c hc).support u = P.support u from rfl, hP]
  have h := two_mul_positiveProjectionSum u r
  rw [← hc, Submodule.coe_add, inner_add_right] at h
  linarith only [h]

/-- The centered zonotope has half-perimeter equal to the sum of the generator lengths. -/
theorem halfPerimeter_centeredZonotope (r : List (lattice basis)) (c : lattice basis) (hc : c + c = r.sum) :
    (centeredZonotope r c hc).halfPerimeter = ENNReal.ofReal (r.map fun e : lattice basis => ‖(e : Plane)‖).sum := by
  have hInt (s : List (lattice basis)) : IntervalIntegrable
      (fun θ : ℝ => (s.map fun e => |⟪LatticePolygon.direction θ, (e : Plane)⟫_ℝ|).sum)
      MeasureTheory.volume 0 Real.pi := by
    induction s with
    | nil => simp
    | cons e r ih =>
      exact ((LatticePolygon.continuous_direction.inner continuous_const).abs.intervalIntegrable _ _).add ih
  have hSum (s : List (lattice basis)) :
      (∫ θ in (0 : ℝ)..Real.pi, (s.map fun e => |⟪LatticePolygon.direction θ, (e : Plane)⟫_ℝ|).sum) =
        2 * (s.map fun e : lattice basis => ‖(e : Plane)‖).sum := by
    induction s with
    | nil => simp
    | cons e r ih =>
      change (∫ θ in (0 : ℝ)..Real.pi, |⟪LatticePolygon.direction θ, (e : Plane)⟫_ℝ| +
        (r.map fun w => |⟪LatticePolygon.direction θ, (w : Plane)⟫_ℝ|).sum) =
        2 * (‖(e : Plane)‖ + (r.map fun w : lattice basis => ‖(w : Plane)‖).sum)
      rw [intervalIntegral.integral_add
          ((LatticePolygon.continuous_direction.inner continuous_const).abs.intervalIntegrable _ _) (hInt r),
        LatticePolygon.integral_abs_inner_direction, ih, mul_add]
  rw [LatticePolygon.halfPerimeter]
  simp only [support_centeredZonotope]
  rw [intervalIntegral.integral_div, hSum, mul_div_cancel_left₀ _ (by norm_num)]

end MinMax.FlatTorus
