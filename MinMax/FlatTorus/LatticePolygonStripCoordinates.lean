import MinMax.FlatTorus.ConvexHullRemoveUnitSegment
import MinMax.FlatTorus.LatticePolygonSupportingEdge
import MinMax.FlatTorus.PrimitiveLatticeCoordinates

/-!
# Strip coordinates for a centrally symmetric lattice hull

A pair of lattice generators on a supporting line determines a
primitive direction. In its integral coordinates the supporting line
and its opposite each contain a unit interval. Convexity gives such
an interval at every intermediate height.
-/

namespace MinMax.FlatTorus

open Set
open scoped InnerProductSpace

variable {basis : LatticeBasis}

/-- The convex hull of a finite collection of lattice points. -/
def latticeGeneratorHull (points : Finset (lattice basis)) : Set Plane :=
  convexHull ℝ (Subtype.val '' (points : Set (lattice basis)))

theorem convex_latticeGeneratorHull (points : Finset (lattice basis)) : Convex ℝ (latticeGeneratorHull points) :=
  convex_convexHull ℝ _

theorem isCompact_latticeGeneratorHull (points : Finset (lattice basis)) : IsCompact (latticeGeneratorHull points) :=
  ((Finset.finite_toSet _).image Subtype.val).isCompact_convexHull ℝ

theorem mem_latticeGeneratorHull {points : Finset (lattice basis)} {z : lattice basis} (hz : z ∈ points) :
    (z : Plane) ∈ latticeGeneratorHull points := subset_convexHull ℝ _ ⟨z, hz, rfl⟩

set_option maxHeartbeats 900000 in
/-- A nonsingleton centrally symmetric lattice hull admits primitive strip
coordinates in which a horizontal unit segment fits at every height. -/
theorem exists_primitiveStripCoordinates (points : Finset (lattice basis)) (d : lattice basis)
    (hSym : ∀ p ∈ latticeGeneratorHull points, (d : Plane) - p ∈ latticeGeneratorHull points)
    (hPoints : ∃ a ∈ points, ∃ b ∈ points, a ≠ b) :
    ∃ (e : lattice basis) (L : Plane ≃ₗ[ℝ] (ℝ × ℝ)), IsPrimitiveLatticeVector e ∧ L (e : Plane) = (1, 0) ∧
      (∀ p : Plane, p ∈ lattice basis ↔ ∃ i j : ℤ, L p = ((i : ℝ), (j : ℝ))) ∧
      ∀ y : ℝ, (horizontalSlice (L '' latticeGeneratorHull points) y).Nonempty →
        ∃ t, t ∈ horizontalSlice (L '' latticeGeneratorHull points) y ∧
          t + 1 ∈ horizontalSlice (L '' latticeGeneratorHull points) y := by
  obtain ⟨θ, a, b, ha, hb, hab, hSame, hMax⟩ := LatticePolygon.exists_distinct_generators_on_support points hPoints
  obtain ⟨n, e, hn, he, hne⟩ := exists_pos_integer_smul_primitive (sub_ne_zero.mpr hab.symm : b - a ≠ 0)
  obtain ⟨L, hLe, _, hGrid⟩ := exists_primitive_latticeCoordinates e he
  refine ⟨e, L, he, hLe, hGrid, ?_⟩
  let K := latticeGeneratorHull points
  let C := L '' K
  let N := LatticePolygon.direction θ
  let F : Plane →ₗ[ℝ] ℝ := (innerSL ℝ N).toLinearMap
  have hConv : Convex ℝ C := (convex_latticeGeneratorHull points).linear_image L.toLinearMap
  have hN : 0 < (n : ℝ) := by exact_mod_cast hn
  have hneR : (n : ℝ) • (e : Plane) = (b : Plane) - (a : Plane) := by
    rw [← Int.cast_natCast, Int.cast_smul_eq_zsmul]
    exact congrArg Subtype.val hne
  have hFe : F (e : Plane) = 0 := by
    have hh := congrArg F hneR
    rw [map_smul, smul_eq_mul, map_sub] at hh
    change (n : ℝ) * F (e : Plane) = ⟪N, (b : Plane)⟫_ℝ - ⟪N, (a : Plane)⟫_ℝ at hh
    rw [hSame, sub_self] at hh
    exact (mul_eq_zero.mp hh).resolve_left hN.ne'
  have hBound : ∀ p ∈ K, F p ≤ F (a : Plane) :=
    convexHull_min (fun p ⟨z, hz, he⟩ => he ▸ hMax z hz) ((convex_Iic _).linear_preimage F)
  let G := F.comp L.symm.toLinearMap
  let c := G (0, 1)
  have hG₀ : G (1, 0) = 0 := by
    change F (L.symm (1, 0)) = 0
    rw [← hLe, LinearEquiv.symm_apply_apply, hFe]
  have hG (p : ℝ × ℝ) : G p = p.2 * c := by
    have hP : p.1 • ((1, 0) : ℝ × ℝ) + p.2 • ((0, 1) : ℝ × ℝ) = p := by
      ext <;> simp
    nth_rw 1 [← hP]
    rw [map_add, map_smul, map_smul, hG₀, smul_zero, zero_add, smul_eq_mul]
  have hC : c ≠ 0 := by
    intro hZero
    have hZeroF := hG (L N)
    change F (L.symm (L N)) = _ at hZeroF
    rw [LinearEquiv.symm_apply_apply, hZero, mul_zero] at hZeroF
    change ⟪N, N⟫_ℝ = 0 at hZeroF
    rw [real_inner_self_eq_norm_sq, LatticePolygon.norm_direction_eq_one, one_pow] at hZeroF
    exact one_ne_zero hZeroF
  let p := L (a : Plane)
  let D := L (d : Plane)
  have hp : p ∈ C := ⟨(a : Plane), mem_latticeGeneratorHull ha, rfl⟩
  have hStep : (p.1 + 1, p.2) ∈ C := by
    have hB : L (b : Plane) = p + ((n : ℝ), 0) := by
      have h := congrArg L hneR
      rw [map_smul, map_sub, hLe] at h
      rw [show L (b : Plane) = p + (n : ℝ) • ((1, 0) : ℝ × ℝ) from by
        change L (b : Plane) = L (a : Plane) + _
        rw [h, add_sub_cancel]]
      simp
    have hbC : (p.1 + (n : ℝ), p.2) ∈ C := by
      have hbC : L (b : Plane) ∈ C := ⟨(b : Plane), mem_latticeGeneratorHull hb, rfl⟩
      rwa [hB, ← show (p.1 + (n : ℝ), p.2) = p + ((n : ℝ), 0) from Prod.ext rfl (add_zero _).symm] at hbC
    have hOne : (1 : ℝ) ≤ n := by exact_mod_cast hn
    have hInv : 0 ≤ (n : ℝ)⁻¹ := (inv_pos.mpr hN).le
    have hInv' : (n : ℝ)⁻¹ ≤ 1 := by rw [inv_le_one₀ hN]; exact hOne
    have H := hConv hp hbC (a := 1 - (n : ℝ)⁻¹) (b := (n : ℝ)⁻¹)
      (sub_nonneg.mpr hInv') hInv (sub_add_cancel _ _)
    have heq : (1 - (n : ℝ)⁻¹) • p + (n : ℝ)⁻¹ • (p.1 + (n : ℝ), p.2) = (p.1 + 1, p.2) := by
      apply Prod.ext
      · change (1 - (n : ℝ)⁻¹) * p.1 + (n : ℝ)⁻¹ * (p.1 + n) = p.1 + 1
        rw [mul_add, inv_mul_cancel₀ hN.ne']
        ring
      · change (1 - (n : ℝ)⁻¹) * p.2 + (n : ℝ)⁻¹ * p.2 = p.2
        ring
    rwa [heq] at H
  have hSymC (q : ℝ × ℝ) (hq : q ∈ C) : D - q ∈ C := by
    obtain ⟨v, hv, rfl⟩ := hq
    refine ⟨(d : Plane) - v, hSym v hv, ?_⟩
    rw [map_sub]
  have hOther₀ : (D.1 - p.1 - 1, D.2 - p.2) ∈ C := by
    have h := hSymC (p.1 + 1, p.2) hStep
    convert h using 1
    exact Prod.ext (by change D.1 - p.1 - 1 = D.1 - (p.1 + 1); ring) rfl
  have hOther₁ : (D.1 - p.1 - 1 + 1, D.2 - p.2) ∈ C := by
    convert hSymC p hp using 1
    exact Prod.ext (sub_add_cancel _ _) rfl
  have hBoundC (q : ℝ × ℝ) (hq : q ∈ C) : q.2 * c ≤ p.2 * c := by
    obtain ⟨v, hv, rfl⟩ := hq
    rw [← hG, ← hG]
    change F (L.symm (L v)) ≤ F (L.symm (L (a : Plane)))
    simpa only [LinearEquiv.symm_apply_apply] using hBound v hv
  rcases lt_or_gt_of_ne hC with hNeg | hPos
  · apply horizontalSlice_has_unit_of_extremal_units hConv (lo := p.2) (hi := D.2 - p.2)
      (lowStart := p.1) (highStart := D.1 - p.1 - 1) ?_ hp hStep hOther₀ hOther₁
    intro q hq
    have hLower (r : ℝ × ℝ) (hr : r ∈ C) : p.2 ≤ r.2 := by
      apply (mul_le_mul_iff_left₀ (neg_pos.mpr hNeg)).mp
      simpa only [mul_neg] using neg_le_neg (hBoundC r hr)
    have h₁ := hLower q hq
    have h₂ := hLower (D - q) (hSymC q hq)
    exact ⟨h₁, by change p.2 ≤ D.2 - q.2 at h₂; linarith⟩
  · apply horizontalSlice_has_unit_of_extremal_units hConv (lo := D.2 - p.2) (hi := p.2)
      (lowStart := D.1 - p.1 - 1) (highStart := p.1) ?_ hOther₀ hOther₁ hp hStep
    intro q hq
    have h₁ := (mul_le_mul_iff_left₀ hPos).mp (hBoundC q hq)
    have h₂ := (mul_le_mul_iff_left₀ hPos).mp (hBoundC (D - q) (hSymC q hq))
    exact ⟨by change D.2 - q.2 ≤ p.2 at h₂; linarith, h₁⟩

end MinMax.FlatTorus
