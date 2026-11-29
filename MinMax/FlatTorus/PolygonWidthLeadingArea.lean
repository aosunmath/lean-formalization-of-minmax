import MinMax.FlatTorus.PlanarPolygonIsoperimetry
import MinMax.FlatTorus.PolygonWidthDiskUpper
import MinMax.FlatTorus.PrimitiveDirectionOrder
import MinMax.FlatTorus.RigidityZonotopeComparison

/-!
# The leading area term for the reduced polygon spectrum

Order the primitive directions so that all ordered determinants are
nonnegative. The isoperimetric bound controls their determinant sum,
and the systolic bound controls their number. Disk competitors supply
the matching leading upper bound.
-/

namespace MinMax.FlatTorus

open Filter Set
open scoped ENNReal

namespace DirectionFamily

private theorem det_directionVector {basis : LatticeBasis} {x A : ℝ}
    (hu : basis 0 = WithLp.toLp 2 ![1, 0]) (hv : basis 1 = WithLp.toLp 2 ![x, A])
    {e f : PrimitiveDirection}
    (h : 0 ≤ e.horizontal * (f.vertical : ℤ) - f.horizontal * (e.vertical : ℤ)) :
    parallelogramDet (directionVector basis e : Plane) (directionVector basis f : Plane) = A * e.detAbs f := by
  have hCoord (g : PrimitiveDirection) :
      (directionVector basis g : Plane) = (g.horizontal : ℝ) • basis 0 + (g.vertical : ℝ) • basis 1 := by
    change g.horizontal • basis 0 + (g.vertical : ℤ) • basis 1 = _
    rw [← Int.cast_smul_eq_zsmul ℝ, ← Int.cast_smul_eq_zsmul ℝ, Int.cast_natCast]
  have hDet : (e.detAbs f : ℝ) = (e.horizontal : ℝ) * (f.vertical : ℝ) - (f.horizontal : ℝ) * (e.vertical : ℝ) := by
    unfold PrimitiveDirection.detAbs
    simpa only [Int.cast_natCast, Int.cast_sub, Int.cast_mul] using
      congrArg (fun k : ℤ => (k : ℝ)) (Int.natAbs_of_nonneg h)
  rw [hCoord e, hCoord f, hu, hv, parallelogramDet, hDet]
  change ((e.horizontal : ℝ) * 1 + (e.vertical : ℝ) * x) *
      ((f.horizontal : ℝ) * 0 + (f.vertical : ℝ) * A) -
      ((e.horizontal : ℝ) * 0 + (e.vertical : ℝ) * A) *
        ((f.horizontal : ℝ) * 1 + (f.vertical : ℝ) * x) = _
  ring

private theorem orderedDetSum_directionVector {basis : LatticeBasis} {x A : ℝ}
    (hu : basis 0 = WithLp.toLp 2 ![1, 0]) (hv : basis 1 = WithLp.toLp 2 ![x, A])
    {r : List PrimitiveDirection}
    (hr : r.Pairwise (fun e f => 0 ≤ e.horizontal * (f.vertical : ℤ) - f.horizontal * (e.vertical : ℤ))) :
    orderedDetSum (r.map (fun e => (directionVector basis e : Plane))) = A * (determinantSum r : ℝ) := by
  induction r with
  | nil => simp [orderedDetSum, determinantSum]
  | cons e r ih =>
    obtain ⟨he, hr⟩ := List.pairwise_cons.mp hr
    have hTerms :
        (r.map (fun f => parallelogramDet (directionVector basis e : Plane) (directionVector basis f : Plane))) =
          r.map (fun f => A * (e.detAbs f : ℝ)) :=
      List.map_congr_left fun f hf => det_directionVector hu hv (he f hf)
    have hSum : (r.map fun f => (e.detAbs f : ℝ)).sum = ((r.map e.detAbs).sum : ℝ) := by
      simpa only [List.map_map, Function.comp_def] using (Nat.cast_list_sum (R := ℝ) (r.map e.detAbs)).symm
    simp only [List.map_cons, orderedDetSum, List.map_map, Function.comp_def, hTerms, List.sum_map_mul_left,
      hSum, ih hr, determinantSum, Nat.cast_add, mul_add]

private theorem length_le_cost {A x : ℝ} (hA : 0 < A) (hx : x ∈ Icc 0 (1 / 2))
    (hShortest : 1 ≤ x ^ 2 + A ^ 2) (r : List PrimitiveDirection) : (r.length : ℝ) ≤ cost A x r := by
  induction r with
  | nil => simp [cost]
  | cons e r ih =>
    have he : e.horizontal ≠ 0 ∨ (e.vertical : ℤ) ≠ 0 := by
      by_cases hv : e.vertical = 0
      · left
        rw [e.horizontal_unit hv]
        norm_num
      · exact Or.inr (by exact_mod_cast hv)
    have hLen := one_le_reducedLatticeVectorLength_of_ne_zero hA hx hShortest he
    change ((r.length + 1 : ℕ) : ℝ) ≤ reducedLatticeVectorLength A x e.horizontal e.vertical + cost A x r
    rw [Nat.cast_add, Nat.cast_one, add_comm (r.length : ℝ)]
    exact add_le_add hLen ih

/-- The determinant part of the lattice count is bounded by the squared
half-perimeter divided by `π` times the area of a lattice cell. -/
theorem determinantSum_le_sq_cost {basis : LatticeBasis} {x A : ℝ} (hA : 0 < A)
    (hu : basis 0 = WithLp.toLp 2 ![1, 0]) (hv : basis 1 = WithLp.toLp 2 ![x, A])
    (r : List PrimitiveDirection) : (determinantSum r : ℝ) ≤ cost A x r ^ 2 / (Real.pi * A) := by
  obtain ⟨s, hrs, hOrder⟩ := PrimitiveDirection.exists_perm_pairwise_det_nonneg r
  rw [determinantSum_perm hrs, cost_perm A x hrs]
  have h := abs_orderedDetSum_le_sq_length (s.map fun e => (directionVector basis e : Plane))
  rw [orderedDetSum_directionVector hu hv hOrder, abs_of_nonneg (by positivity)] at h
  simp only [List.map_map, Function.comp_def, norm_directionVector hu hv] at h
  rw [div_mul_eq_div_div]
  exact (le_div_iff₀ hA).mpr (by simpa only [cost, mul_comm (determinantSum s : ℝ) A] using h)

/-- Isoperimetry and the systole give the polygon lower bound with the
leading area constant in reduced coordinates. -/
theorem sqrt_area_index_le_polygonWidth_add {basis : LatticeBasis} {x A : ℝ} (hA : 0 < A)
    (hx : x ∈ Icc 0 (1 / 2)) (hShortest : 1 ≤ x ^ 2 + A ^ 2)
    (hu : basis 0 = WithLp.toLp 2 ![1, 0]) (hv : basis 1 = WithLp.toLp 2 ![x, A]) (p : ℕ) :
    Real.sqrt (Real.pi * A * p) ≤ (polygonWidth basis p).toReal + Real.pi * A / 2 := by
  obtain ⟨P, hP, hp⟩ := exists_polygonWidth_minimizer basis p
  obtain ⟨r, _, hCount, hCost⟩ := exists_admissible_of_polygon hu hv P
  have hIndex : p ≤ pointIndex r := by omega
  have hIndexReal : (p : ℝ) ≤ (r.length : ℝ) + (determinantSum r : ℝ) := by
    exact_mod_cast hIndex
  have hBound := hIndexReal.trans (add_le_add (length_le_cost hA hx hShortest r)
    (determinantSum_le_sq_cost hA hu hv r))
  let B := Real.pi * A
  have hB : 0 < B := by dsimp [B]; positivity
  have hBnd : (p : ℝ) ≤ cost A x r + cost A x r ^ 2 / B := hBound
  have hSq := mul_le_mul_of_nonneg_right hBnd hB.le
  rw [add_mul, div_mul_cancel₀ _ hB.ne'] at hSq
  rw [hp, hCost, ENNReal.toReal_ofReal (cost_nonneg A x r)]
  change Real.sqrt (B * p) ≤ cost A x r + B / 2
  apply (Real.sqrt_le_iff).2
  constructor
  · exact add_nonneg (cost_nonneg A x r) (by positivity)
  · nlinarith [sq_nonneg (B / 2)]

end DirectionFamily

private theorem signedLatticeArea_eq_reduced {basis : LatticeBasis} {x A : ℝ}
    (hu : basis 0 = WithLp.toLp 2 ![1, 0]) (hv : basis 1 = WithLp.toLp 2 ![x, A]) :
    signedLatticeArea basis = A := by
  rw [signedLatticeArea, hu, hv]
  change 1 * A - 0 * x = A
  ring

/-- The polygon widths divided by `√p` converge to the leading constant
`√(π A)` in systolic reduced coordinates. -/
theorem tendsto_polygonWidth_div_sqrt {basis : LatticeBasis} {x A : ℝ} (hA : 0 < A)
    (hx : x ∈ Icc 0 (1 / 2)) (hShortest : 1 ≤ x ^ 2 + A ^ 2)
    (hu : basis 0 = WithLp.toLp 2 ![1, 0]) (hv : basis 1 = WithLp.toLp 2 ![x, A]) :
    Tendsto (fun p : ℕ => (polygonWidth basis p).toReal / Real.sqrt (p : ℝ)) atTop
      (nhds (Real.sqrt (Real.pi * A))) := by
  obtain ⟨M, hM, hDisk⟩ := exists_polygonWidth_le_diskRadius basis
  rw [signedLatticeArea_eq_reduced hu hv, abs_of_nonneg hA.le] at hDisk
  let B := Real.pi * A
  let C := max (B / 2) (Real.sqrt B + Real.pi * M)
  have hB : 0 ≤ B := mul_nonneg Real.pi_nonneg hA.le
  have hUpper (p : ℕ) : (polygonWidth basis p).toReal ≤ Real.sqrt B * Real.sqrt (p : ℝ) + C := by
    have hp : 0 ≤ (p : ℝ) := Nat.cast_nonneg _
    have hArg : 0 ≤ ((p : ℝ) + 1) * A / Real.pi := by positivity
    have hScale : Real.pi * Real.sqrt (((p : ℝ) + 1) * A / Real.pi) =
        Real.sqrt B * Real.sqrt ((p : ℝ) + 1) := by
      apply (sq_eq_sq₀ (by positivity) (by positivity)).mp
      rw [mul_pow, mul_pow, Real.sq_sqrt hArg, Real.sq_sqrt hB, Real.sq_sqrt (by positivity : 0 ≤ (p : ℝ) + 1)]
      dsimp only [B]
      field_simp
    have hStep : Real.sqrt ((p : ℝ) + 1) ≤ Real.sqrt (p : ℝ) + 1 := by
      apply (Real.sqrt_le_iff).mpr
      exact ⟨by positivity, by nlinarith [Real.sqrt_nonneg (p : ℝ), Real.sq_sqrt hp]⟩
    have h := ENNReal.toReal_mono ENNReal.ofReal_ne_top (hDisk p)
    rw [ENNReal.toReal_ofReal (by positivity), mul_add, hScale] at h
    calc
      _ ≤ Real.sqrt B * Real.sqrt ((p : ℝ) + 1) + Real.pi * M := h
      _ ≤ Real.sqrt B * (Real.sqrt (p : ℝ) + 1) + Real.pi * M :=
        add_le_add (mul_le_mul_of_nonneg_left hStep (Real.sqrt_nonneg _)) le_rfl
      _ ≤ _ := by
        rw [mul_add, mul_one, add_assoc]
        exact add_le_add le_rfl (le_max_right _ _)
  have hLower (p : ℕ) : Real.sqrt B * Real.sqrt (p : ℝ) ≤ (polygonWidth basis p).toReal + C := by
    rw [← Real.sqrt_mul hB]
    exact (DirectionFamily.sqrt_area_index_le_polygonWidth_add hA hx hShortest hu hv p).trans
      (add_le_add le_rfl (le_max_left _ _))
  have hSmall : Tendsto (fun p : ℕ => C / Real.sqrt (p : ℝ)) atTop (nhds 0) := by
    have hSqrt : Tendsto (fun p : ℕ => Real.sqrt (p : ℝ)) atTop atTop :=
      Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
    simpa only [Function.comp_apply, div_eq_mul_inv, mul_zero] using
      (tendsto_inv_atTop_zero.comp hSqrt).const_mul C
  have hError : Tendsto (fun p : ℕ => (polygonWidth basis p).toReal / Real.sqrt (p : ℝ) - Real.sqrt B)
      atTop (nhds 0) := by
    apply squeeze_zero_norm' ?_ hSmall
    filter_upwards [eventually_gt_atTop (0 : ℕ)] with p hp
    have hPos : 0 < Real.sqrt (p : ℝ) := Real.sqrt_pos_of_pos (Nat.cast_pos.mpr hp)
    rw [Real.norm_eq_abs, abs_le]
    constructor
    · rw [← neg_div, le_sub_iff_add_le, ← mul_div_cancel_right₀ (Real.sqrt B) hPos.ne', ← add_div]
      exact (div_le_div_iff_of_pos_right hPos).mpr (by linarith [hLower p])
    · rw [sub_le_iff_le_add, ← mul_div_cancel_right₀ (Real.sqrt B) hPos.ne', ← add_div]
      exact (div_le_div_iff_of_pos_right hPos).mpr (by simpa only [add_comm C] using hUpper p)
  simpa only [sub_add_cancel, zero_add, B] using hError.add (tendsto_const_nhds (x := Real.sqrt B))

/-- The leading polygon spectrum recovers the normalized area. -/
theorem tendsto_polygonWidth_sq_div_pi_index {basis : LatticeBasis} {x A : ℝ} (hA : 0 < A)
    (hx : x ∈ Icc 0 (1 / 2)) (hShortest : 1 ≤ x ^ 2 + A ^ 2)
    (hu : basis 0 = WithLp.toLp 2 ![1, 0]) (hv : basis 1 = WithLp.toLp 2 ![x, A]) :
    Tendsto (fun p : ℕ => (polygonWidth basis p).toReal ^ 2 / (Real.pi * (p : ℝ))) atTop (nhds A) := by
  have h := ((tendsto_polygonWidth_div_sqrt hA hx hShortest hu hv).pow 2).div_const Real.pi
  have hLimit : Real.pi * A / Real.pi = A := by field_simp
  simp only [div_pow, Real.sq_sqrt (Nat.cast_nonneg _), Real.sq_sqrt (mul_nonneg Real.pi_nonneg hA.le),
    div_div, mul_comm _ Real.pi, hLimit] at h
  exact h

end MinMax.FlatTorus
