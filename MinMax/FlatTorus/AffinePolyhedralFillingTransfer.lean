import MinMax.FlatTorus.AffineQuotientSegmentTransfer

/-! # Transfer of polyhedral fillings and relative mirror triangles -/

namespace MinMax.FlatTorus.AffineTorusAction

open MeasureTheory Set
open scoped ENNReal

variable {G : Type*} [Group G] [Fintype G] {basis : LatticeBasis} (A : AffineTorusAction G basis)

/-- Transfer an oriented filling by summing its transported densities, with
the determinant sign included in each transport. -/
noncomputable def orbitPolyhedralFillingLift (v : torusPolyhedralDensities basis) : torusPolyhedralDensities basis :=
  ∑ g : G, A.pushPolyhedralFilling g v

/-- Taking the oriented boundary commutes with transfer of a filling. -/
theorem boundary_orbitPolyhedralFillingLift (v : torusPolyhedralDensities basis) :
    torusPolyhedralBoundary basis (A.orbitPolyhedralFillingLift v) =
      A.orbitPolyhedralLift (torusPolyhedralBoundary basis v) := by
  simp only [orbitPolyhedralFillingLift, orbitPolyhedralLift, map_sum, A.pushPolyhedralOneChain_boundary]

/-- The norm of a transferred filling is bounded by the original area
times the group order. -/
theorem norm_orbitPolyhedralFillingLift_le (v : torusPolyhedralDensities basis) :
    ‖(A.orbitPolyhedralFillingLift v).val‖ ≤ (Nat.card G : ℝ) * ‖v.val‖ := by
  change ‖(↑(∑ g : G, A.pushPolyhedralFilling g v) : Lp ℝ 1 (latticeArea basis))‖ ≤ _
  rw [show (↑(∑ g : G, A.pushPolyhedralFilling g v) : Lp ℝ 1 (latticeArea basis)) =
    ∑ g : G, (A.pushPolyhedralFilling g v).val from map_sum (torusPolyhedralDensities basis).subtype _ _]
  refine (norm_sum_le _ _).trans_eq ?_
  simp only [A.norm_pushPolyhedralFilling, Finset.sum_const, Finset.card_univ, Nat.card_eq_fintype_card, nsmul_eq_mul]

/-- A two-edge path with its endpoints on one mirror has a relative
triangular filling after transfer. The mirror chord cancels modulo two. -/
theorem exists_polyhedralFilling_transfer_two_edges_on_mirror (h : G) (hne : h ≠ 1) (h₂ : h * h = 1)
    (a b c : Plane) (ha : A.smulHomeomorph h (a : Torus basis) = (a : Torus basis))
    (hc : A.smulHomeomorph h (c : Torus basis) = (c : Torus basis))
    (hshort : ENNReal.ofReal (2 * ‖c - a‖) < latticeSystole basis) :
    ∃ v : torusPolyhedralDensities basis,
      torusPolyhedralOneChainModTwo basis (torusPolyhedralBoundary basis v) =
        A.orbitPolyhedralTransfer (torusPolyhedralOneChainModTwo basis (torusPolyhedralSegment basis a b)) +
        A.orbitPolyhedralTransfer (torusPolyhedralOneChainModTwo basis (torusPolyhedralSegment basis b c)) ∧
      ‖v.val‖ ≤ (Nat.card G : ℝ) * (|parallelogramDet (b - a) (c - b)| / 2) := by
  let v : torusPolyhedralDensities basis := ⟨torusTriangleDensity basis a b c, torusTriangleDensity_mem_polyhedral a b c⟩
  let S := torusPolyhedralSegment basis
  let M := torusPolyhedralOneChainModTwo basis
  let T : TorusPolyhedralOneChainsModTwo basis →+ TorusPolyhedralOneChainsModTwo basis :=
    ∑ g : G, A.pushPolyhedralOneChainModTwo g
  have hT (x : TorusPolyhedralOneChainsModTwo basis) : T x = A.orbitPolyhedralTransfer x := by
    simp only [T, orbitPolyhedralTransfer, AddMonoidHom.finsetSum_apply]
  have hB : torusPolyhedralBoundary basis v = S a b + S b c - S a c :=
    Subtype.ext (boundary_triangle_eq_segment_sum a b c)
  refine ⟨A.orbitPolyhedralFillingLift v, ?_, (A.norm_orbitPolyhedralFillingLift_le v).trans ?_⟩
  · rw [A.boundary_orbitPolyhedralFillingLift, ← A.orbitPolyhedralTransfer_mk, hB]
    change A.orbitPolyhedralTransfer (M (S a b + S b c - S a c)) =
      A.orbitPolyhedralTransfer (M (S a b)) + A.orbitPolyhedralTransfer (M (S b c))
    rw [← hT, M.map_sub, M.map_add, map_sub, map_add, hT, hT, hT]
    rw [A.orbitPolyhedralTransfer_eq_zero_of_mirror_segment h hne h₂ a c ha hc hshort, sub_zero]
  · exact mul_le_mul_of_nonneg_left (norm_torusTriangleDensity_le a b c) (Nat.cast_nonneg _)

end MinMax.FlatTorus.AffineTorusAction
