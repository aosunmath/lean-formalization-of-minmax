import MinMax.FlatTorus.HalfTurnPointGroupTopology
import MinMax.FlatTorus.RectangularHalfTurnStabilizers

/-!
# Affine normal forms for compact flat orbifolds

This module names the seventeen compact flat-orbifold affine types and proves
the exact normal-form classification of the rotation-card-two branch.  The
result is stated after translation reduction and carries explicit equivariant
coordinates, rather than only the topology of the orbit surface.
-/

namespace MinMax.FlatTorus

open Function
open scoped ComplexConjugate

noncomputable section

/-- The seventeen affine crystallographic types of compact flat 2-orbifolds. -/
inductive FlatOrbifoldType where
  | p1 | p2 | p3 | p4 | p6
  | pm | cm | pg
  | pmm | cmm | pmg | pgg
  | p3m1 | p31m | p4m | p4g | p6m
  deriving DecidableEq

instance : Fintype FlatOrbifoldType where
  elems := {.p1, .p2, .p3, .p4, .p6, .pm, .cm, .pg, .pmm, .cmm, .pmg, .pgg,
    .p3m1, .p31m, .p4m, .p4g, .p6m}
  complete k := by cases k <;> decide

theorem FlatOrbifoldType.card : Fintype.card FlatOrbifoldType = 17 := by
  decide

/-- The order of the orientation-preserving point group for each affine type. -/
def FlatOrbifoldType.rotationOrder : FlatOrbifoldType → ℕ
  | .p1 | .pm | .cm | .pg => 1
  | .p2 | .pmm | .cmm | .pmg | .pgg => 2
  | .p3 | .p3m1 | .p31m => 3
  | .p4 | .p4m | .p4g => 4
  | .p6 | .p6m => 6

namespace AffineTorusAction

variable {G : Type*} [Group G] {basis : LatticeBasis}
  (A : AffineTorusAction G basis)

/-- An exact equivariant witness for one of the four affine types whose
orientation-preserving subgroup has order two.  The `pmg` witness permits the
standard replacement of a reversing generator `s` by `r * s`. -/
def IsRotationTwoAffineNormalForm (r s : G) : FlatOrbifoldType → Prop
  | .pmm =>
      let _ := A.torusMulAction
      ∃ E : (UnitAddCircle × UnitAddCircle) ≃ₜ Torus basis,
        (∀ p, r • E p = E (-p)) ∧
        ∀ p, s • E p = E (p.1, -p.2)
  | .cmm =>
      let _ := A.torusMulAction
      ∃ E : CenteredCirclePair ≃ₜ Torus basis,
        (∀ p, r • E p = E (doubleReflectionHalfTurn • p)) ∧
        ∀ p, s • E p = E (secondReflection • p)
  | .pmg =>
      let _ := A.torusMulAction
      ∃ u : G, (u = s ∨ u = r * s) ∧
        ∃ E : (UnitAddCircle × UnitAddCircle) ≃ₜ Torus basis,
          (∀ p, r • E p = E (-p.1 + unitCircleHalf, -p.2)) ∧
          ∀ p, u • E p = E (p.1 + unitCircleHalf, -p.2)
  | .pgg =>
      let _ := A.torusMulAction
      ∃ E : (UnitAddCircle × UnitAddCircle) ≃ₜ Torus basis,
        (∀ p, r • E p = E (-p)) ∧
        ∀ p, s • E p = E
          (p.1 + unitCircleHalf, -p.2 + unitCircleHalf)
  | _ => False

private theorem exists_pmgCoordinates_of_firstShift (r u : G)
    (E : (UnitAddCircle × UnitAddCircle) ≃ₜ Torus basis) :
    letI := A.torusMulAction
    (∀ p, r • E p = E (-p)) →
    (∀ p, u • E p = E (p.1 + unitCircleHalf, -p.2)) →
    ∃ E' : (UnitAddCircle × UnitAddCircle) ≃ₜ Torus basis,
      (∀ p, r • E' p = E' (-p.1 + unitCircleHalf, -p.2)) ∧
      ∀ p, u • E' p = E' (p.1 + unitCircleHalf, -p.2) := by
  let _ := A.torusMulAction
  intro hR hU
  let q : UnitAddCircle := ((1 / 4 : ℝ) : UnitAddCircle)
  let Q : UnitAddCircle × UnitAddCircle := (q, 0)
  have hQQ : q + q = unitCircleHalf := by
    dsimp [q, unitCircleHalf]
    rw [← AddCircle.coe_add]
    norm_num
  have hHalfHalf : unitCircleHalf + unitCircleHalf = 0 :=
    unitAddCircle_half_add_half
  have hHalfQuarter : unitCircleHalf + q = -q := by
    apply eq_neg_iff_add_eq_zero.mpr
    rw [add_assoc, hQQ, hHalfHalf]
  have hNegQuarter : -q = q + unitCircleHalf := by
    rw [← hHalfQuarter, add_comm]
  let E' : (UnitAddCircle × UnitAddCircle) ≃ₜ Torus basis :=
    (Homeomorph.addLeft Q).trans E
  have hE' (p : UnitAddCircle × UnitAddCircle) : E' p = E (Q + p) := rfl
  have hU' (p : UnitAddCircle × UnitAddCircle) :
      u • E' p = E' (p.1 + unitCircleHalf, -p.2) := by
    rw [hE', hE', hU]
    apply congrArg E
    apply Prod.ext
    · change (q + p.1) + unitCircleHalf = q + (p.1 + unitCircleHalf)
      abel
    · simp [Q]
  have hR' (p : UnitAddCircle × UnitAddCircle) :
      r • E' p = E' (-p.1 + unitCircleHalf, -p.2) := by
    rw [hE', hE', hR]
    apply congrArg E
    apply Prod.ext
    · change -(q + p.1) = q + (-p.1 + unitCircleHalf)
      rw [neg_add, hNegQuarter]
      abel
    · simp [Q]
  exact ⟨E', hR', hU'⟩

/-- The first single half-shift is exactly the standard `pmg` affine action
after recentering the first circle by a quarter period. -/
theorem isRotationTwoAffineNormalForm_pmg_of_firstShift (r s : G)
    (E : (UnitAddCircle × UnitAddCircle) ≃ₜ Torus basis) :
    letI := A.torusMulAction
    (∀ p, r • E p = E (-p)) →
    (∀ p, s • E p = E (p.1 + unitCircleHalf, -p.2)) →
    A.IsRotationTwoAffineNormalForm r s .pmg := by
  let _ := A.torusMulAction
  intro hR hS
  obtain ⟨E', hR', hS'⟩ := A.exists_pmgCoordinates_of_firstShift r s E hR hS
  exact ⟨s, Or.inl rfl, E', hR', hS'⟩

/-- The second single half-shift is the same `pmg` affine action after
swapping the circle coordinates and replacing `s` by `r * s`. -/
theorem isRotationTwoAffineNormalForm_pmg_of_secondShift (r s : G)
    (E : (UnitAddCircle × UnitAddCircle) ≃ₜ Torus basis) :
    letI := A.torusMulAction
    (∀ p, r • E p = E (-p)) →
    (∀ p, s • E p = E (p.1, -p.2 + unitCircleHalf)) →
    A.IsRotationTwoAffineNormalForm r s .pmg := by
  let _ := A.torusMulAction
  intro hR hS
  let E₀ : (UnitAddCircle × UnitAddCircle) ≃ₜ Torus basis :=
    (Homeomorph.prodComm UnitAddCircle UnitAddCircle).trans E
  have hE₀ (p : UnitAddCircle × UnitAddCircle) : E₀ p = E (p.2, p.1) := rfl
  have hR₀ (p : UnitAddCircle × UnitAddCircle) : r • E₀ p = E₀ (-p) := by
    rw [hE₀, hE₀, hR]
    apply congrArg E
    apply Prod.ext <;> simp
  have hNegHalf : -unitCircleHalf = unitCircleHalf :=
    neg_eq_iff_add_eq_zero.mpr unitAddCircle_half_add_half
  have hRS₀ (p : UnitAddCircle × UnitAddCircle) :
      (r * s) • E₀ p = E₀ (p.1 + unitCircleHalf, -p.2) := by
    rw [mul_smul, hE₀, hS, hR, hE₀]
    apply congrArg E
    apply Prod.ext
    · rfl
    · change -(-p.1 + unitCircleHalf) = p.1 + unitCircleHalf
      rw [neg_add, neg_neg, hNegHalf]
  obtain ⟨E', hR', hRS'⟩ :=
    A.exists_pmgCoordinates_of_firstShift r (r * s) E₀ hR₀ hRS₀
  exact ⟨r * s, Or.inr rfl, E', hR', hRS'⟩

/-- A centered rectangular lattice gives the exact `cmm` affine model in the
order-two rotation branch. -/
theorem isRotationTwoAffineNormalForm_cmm_of_centeredLattice
    (hLin : Injective A.linear) (r s : G)
    (hr : 0 < LinearMap.det (A.linear r).toLinearMap)
    (hOrder : orderOf (A.linear r) = 2)
    (hs : LinearMap.det (A.linear s).toLinearMap < 0)
    (c : Plane ≃ₗᵢ[ℝ] ℂ) (hc : ∀ p, c (A.linear s p) = conj (c p))
    {a b : ℝ} (ha : a ≠ 0) (hb : b ≠ 0)
    (hLat : IsCenteredRectangularLattice basis c a b) :
    A.IsRotationTwoAffineNormalForm r s .cmm := by
  let _ := A.torusMulAction
  have hrNe : A.linear r ≠ 1 := by
    intro h
    rw [h, orderOf_one] at hOrder
    omega
  have hrOrder : orderOf r = 2 :=
    (orderOf_injective A.linear hLin r).symm.trans hOrder
  have hsOrder : orderOf s = 2 :=
    (orderOf_injective A.linear hLin s).symm.trans
      (orderOf_isometry_of_det_neg (A.linear s) hs)
  have hrr : r * r = 1 := by
    simpa only [pow_two, hrOrder] using pow_orderOf_eq_one r
  have hss : s * s = 1 := by
    simpa only [pow_two, hsOrder] using pow_orderOf_eq_one s
  have hInv : r⁻¹ = r := inv_eq_of_mul_eq_one_left hrr
  have hConj : s * r * s⁻¹ = r⁻¹ := hLin (by
    simpa only [map_mul, map_inv] using
      conjugate_rotation_of_det_neg (A.linear s) (A.linear r) hs hr)
  rw [hInv] at hConj
  have hComm : r * s = s * r := (eq_mul_of_mul_inv_eq hConj).symm
  have hNeg (p : Plane) : A.linear r p = -p := by
    have hSq : A.linear r (A.linear r p) = p := by
      change (A.linear r * A.linear r) p = p
      rw [← map_mul, hrr, map_one]
      rfl
    let D : Plane →ₗ[ℝ] Plane := LinearMap.id - (A.linear r).toLinearMap
    have he : D (p + A.linear r p) = D 0 := by
      rw [map_zero]
      change p + A.linear r p - A.linear r (p + A.linear r p) = 0
      rw [map_add, hSq]
      abel
    have hZero := injective_id_sub_of_isometry_det_pos (A.linear r) hrNe hr he
    calc
      A.linear r p = (p + A.linear r p) - p := by abel
      _ = -p := by rw [hZero, zero_sub]
  obtain ⟨E, hR, hS⟩ :=
    A.exists_centeredHalfTurnTorusCoordinates r s hr hrNe hNeg hComm hss
      c hc ha hb hLat
  exact ⟨E, hR, hS⟩

/-- A reduced reversing action with a half-turn as rotation generator has
one of the four order-two normal forms. -/
theorem exists_rotationTwoAffineNormalForm (hLin : Injective A.linear) (r s : G)
    (hrOrder : orderOf r = 2) (hr : 0 < LinearMap.det (A.linear r).toLinearMap)
    (hs : LinearMap.det (A.linear s).toLinearMap < 0) :
    ∃ kind : FlatOrbifoldType, A.IsRotationTwoAffineNormalForm r s kind := by
  let _ := A.torusMulAction
  obtain ⟨c, a, b, hc, ha, hb, hLat | hLat⟩ := A.exists_rectangular_or_centered_reflection_periods s hs
  · obtain ⟨E, hR, t, hS, ht⟩ := A.exists_rectangularHalfTurnNormalForm
      r s hLin hrOrder hr hs c hc ha hb hLat
    rcases ht with rfl | rfl | rfl | rfl
    · refine ⟨.pmm, E, hR, ?_⟩
      intro p
      simpa only [rectangularReversingMap, add_zero, neg_zero] using hS p
    · refine ⟨.pmg, A.isRotationTwoAffineNormalForm_pmg_of_firstShift r s E hR ?_⟩
      intro p
      simpa only [rectangularReversingMap, add_zero, neg_zero] using hS p
    · refine ⟨.pmg, A.isRotationTwoAffineNormalForm_pmg_of_secondShift r s E hR ?_⟩
      intro p
      simpa only [rectangularReversingMap, add_zero, neg_zero] using hS p
    · refine ⟨.pgg, E, hR, ?_⟩
      intro p
      simpa only [rectangularReversingMap] using hS p
  · exact ⟨.cmm, A.isRotationTwoAffineNormalForm_cmm_of_centeredLattice hLin r s hr
      ((orderOf_injective A.linear hLin r).trans hrOrder) hs c hc ha hb hLat⟩

/-- Every translation-reduced reversing affine action whose rotation subgroup
has order two has one of the `pmm`, `cmm`, `pmg`, or `pgg` models.
The result includes a generator of the rotation subgroup and a four-element
exhaustion of the reduced point group. -/
theorem exists_rotationCardTwoAffineNormalForm [Finite G] {b : LatticeBasis}
    (hb : lattice b = translationPreimage basis A.translationSubgroup)
    (s : A.linear.range) (hs : LinearMap.det s.val.toLinearMap < 0)
    (hCard : Nat.card (rotationSubgroup A.linear.range) = 2) :
    ∃ r : A.linear.range,
      0 < LinearMap.det r.val.toLinearMap ∧ orderOf r.val = 2 ∧
      (∀ k : A.linear.range, k = 1 ∨ k = r ∨ k = s ∨ k = r * s) ∧
      ∃ kind : FlatOrbifoldType,
        (A.pointGroupAction hb).IsRotationTwoAffineNormalForm r s kind := by
  let B := A.pointGroupAction hb
  let _ := B.torusMulAction
  obtain ⟨r, hr, hOrder, hGen⟩ := A.exists_pointGroup_rotation_generator
  have hrOrder : orderOf r = 2 :=
    (orderOf_injective B.linear Subtype.val_injective r).symm.trans
      (hOrder.trans hCard)
  have hGroup := B.affineHalfTurnGroup_cases r s hrOrder hs hGen
  exact ⟨r, hr, hOrder.trans hCard, hGroup,
    B.exists_rotationTwoAffineNormalForm Subtype.val_injective r s hrOrder hr hs⟩

end AffineTorusAction

end

end MinMax.FlatTorus
