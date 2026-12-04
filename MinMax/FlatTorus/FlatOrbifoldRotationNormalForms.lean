import MinMax.FlatTorus.FlatOrbifoldNormalForms
import MinMax.FlatTorus.RotationPointGroupTopology
import MinMax.FlatTorus.SquareRotationLattice

/-!
# Rotation-only affine normal forms for compact flat orbifolds

After translation reduction, every finite orientation-preserving affine torus
action is conjugate to exactly one of the conventional `p1`, `p2`, `p3`, `p4`,
or `p6` period-coordinate actions.
-/

namespace MinMax.FlatTorus

open Function

noncomputable section

/-- The conventional sixth turn in triangular period coordinates.  Its square
is `thirdTurnCirclePair` and its cube is simultaneous inversion. -/
def sixthTurnCirclePair (p : UnitAddCircle × UnitAddCircle) :
    UnitAddCircle × UnitAddCircle :=
  (p.1 - p.2, p.1)

namespace AffineTorusAction

variable {G : Type*} [Group G] {basis : LatticeBasis}
  (A : AffineTorusAction G basis)

/-- An exact equivariant witness for one of the five orientation-preserving
affine crystallographic types. -/
def IsRotationAffineNormalForm (g : G) : FlatOrbifoldType → Prop
  | .p1 =>
      let _ := A.torusMulAction
      (∀ k : G, k = 1) ∧
        ∃ E : UnitAddCircle × UnitAddCircle ≃ₜ Torus basis,
          ∀ p, g • E p = E p
  | .p2 =>
      let _ := A.torusMulAction
      orderOf (A.linear g) = 2 ∧
        (∀ k : G, k ∈ Subgroup.zpowers g) ∧
        ∃ E : UnitAddCircle × UnitAddCircle ≃ₜ Torus basis,
          ∀ p, g • E p = E (-p)
  | .p3 =>
      let _ := A.torusMulAction
      orderOf (A.linear g) = 3 ∧
        (∀ k : G, k ∈ Subgroup.zpowers g) ∧
        ∃ E : UnitAddCircle × UnitAddCircle ≃ₜ Torus basis,
          ∀ p, g • E p = E (thirdTurnCirclePair p)
  | .p4 =>
      let _ := A.torusMulAction
      orderOf (A.linear g) = 4 ∧
        (∀ k : G, k ∈ Subgroup.zpowers g) ∧
        ∃ r : G, (r = g ∨ r = g⁻¹) ∧
          ∃ E : UnitAddCircle × UnitAddCircle ≃ₜ Torus basis,
            ∀ p, r • E p = E (quarterTurnCirclePair p)
  | .p6 =>
      let _ := A.torusMulAction
      orderOf (A.linear g) = 6 ∧
        (∀ k : G, k ∈ Subgroup.zpowers g) ∧
        ∃ E : UnitAddCircle × UnitAddCircle ≃ₜ Torus basis,
          ∀ p, g • E p = E (sixthTurnCirclePair p)
  | _ => False

private theorem exists_halfTurnRotationTorusCoordinates (g : G) (x : Torus basis)
    (hx : letI := A.torusMulAction; g • x = x)
    (hDet : 0 < LinearMap.det (A.linear g).toLinearMap)
    (hOrder : orderOf (A.linear g) = 2) :
    letI := A.torusMulAction
    ∃ E : UnitAddCircle × UnitAddCircle ≃ₜ Torus basis,
      ∀ p, g • E p = E (-p) := by
  let _ := A.torusMulAction
  let E := latticeCoordinateHomeomorphAt (b := basis) (basis := basis) rfl x
  have hE (s t : ℝ) : E ((s : UnitAddCircle), (t : UnitAddCircle)) =
      x + ((s • basis 0 + t • basis 1 : Plane) : Torus basis) :=
    latticeCoordinateHomeomorphAt_coe rfl x s t
  have hNeg (p : Plane) : A.linear g p = -p :=
    linearRotation_order_two (A.linear g) hDet hOrder p
  refine ⟨E, ?_⟩
  rintro ⟨a, b⟩
  obtain ⟨s, rfl⟩ := QuotientAddGroup.mk_surjective a
  obtain ⟨t, rfl⟩ := QuotientAddGroup.mk_surjective b
  change g • E ((s : UnitAddCircle), (t : UnitAddCircle)) =
    E (-(s : UnitAddCircle), -(t : UnitAddCircle))
  rw [hE, ← AddCircle.coe_neg, ← AddCircle.coe_neg, hE,
    A.smul_add_plane_of_fixed g x hx, hNeg]
  rw [neg_smul, neg_smul, neg_add]

set_option maxHeartbeats 1100000 in
/-- A fixed affine quarter turn admits square period coordinates in which a
choice of the generator or its inverse is the conventional quarter turn. -/
theorem exists_quarterTurnRotationTorusCoordinates (g : G) (x : Torus basis)
    (hx : letI := A.torusMulAction; g • x = x)
    (hDet : 0 < LinearMap.det (A.linear g).toLinearMap)
    (hOrder : orderOf (A.linear g) = 4) :
    letI := A.torusMulAction
    ∃ (r : G) (E : UnitAddCircle × UnitAddCircle ≃ₜ Torus basis),
      (r = g ∨ r = g⁻¹) ∧ ∀ p, r • E p = E (quarterTurnCirclePair p) := by
  let _ := A.torusMulAction
  obtain ⟨c, a, ha, hRotation, hLat⟩ :=
    exists_squareRotationLatticeCoordinates basis (A.linear g) (A.lattice_mem g) hDet hOrder
  obtain ⟨r, hr, hR⟩ : ∃ r : G, (r = g ∨ r = g⁻¹) ∧
      ∀ p, c (A.linear r p) = Complex.I * c p := by
    rcases hRotation with h | h
    · exact ⟨g, Or.inl rfl, h⟩
    · refine ⟨g⁻¹, Or.inr rfl, fun p => ?_⟩
      have hInv : A.linear g (A.linear g⁻¹ p) = p := by
        have hProd : A.linear g * A.linear g⁻¹ = 1 := by rw [map_inv, mul_inv_cancel]
        exact congrArg (fun D : Plane ≃ₗᵢ[ℝ] Plane => D p) hProd
      have hEval := h (A.linear g⁻¹ p)
      rw [hInv] at hEval
      calc
        c (A.linear g⁻¹ p) = Complex.I * (-Complex.I * c (A.linear g⁻¹ p)) := by
          rw [← mul_assoc, mul_neg, ← pow_two, Complex.I_sq, neg_neg, one_mul]
        _ = Complex.I * c p := by rw [← hEval]
  have hxr : r • x = x := by
    rcases hr with h | h
    · exact h ▸ hx
    · rw [h]
      exact inv_smul_eq_iff.mpr hx.symm
  obtain ⟨e, he⟩ := exists_rectangularTorusCoordinates c ha.ne' ha.ne' hLat
  let E := e.trans (Homeomorph.addLeft x)
  let W (u v : ℝ) := complexAxis c 1 (u * a) + complexAxis c Complex.I (v * a)
  have hW (u v : ℝ) : c (W u v) = (↑(u * a) : ℂ) + ↑(v * a) * Complex.I := by
    change c (complexAxis c 1 (u * a) + complexAxis c Complex.I (v * a)) = _
    rw [map_add, complexAxis_coordinates, complexAxis_coordinates]
    simp only [Complex.real_smul, mul_one]
  have hE (u v : ℝ) : E ((u : UnitAddCircle), (v : UnitAddCircle)) =
      x + (W u v : Torus basis) := by
    change x + e ((u : UnitAddCircle), (v : UnitAddCircle)) = _
    rw [he]
  have hWR (u v : ℝ) : A.linear r (W u v) = W (-v) u := by
    apply c.injective
    rw [hR, hW, hW]
    simp only [neg_mul, Complex.ofReal_neg, Complex.ofReal_mul]
    calc
      _ = (u : ℂ) * (a : ℂ) * Complex.I +
          (v : ℂ) * (a : ℂ) * Complex.I ^ 2 := by ring
      _ = _ := by rw [Complex.I_sq]; ring
  refine ⟨r, E, hr, ?_⟩
  rintro ⟨u, v⟩
  obtain ⟨u, rfl⟩ := QuotientAddGroup.mk_surjective u
  obtain ⟨v, rfl⟩ := QuotientAddGroup.mk_surjective v
  rw [hE, A.smul_add_plane_of_fixed r x hxr, hWR]
  change x + (W (-v) u : Torus basis) = E (-(v : UnitAddCircle), (u : UnitAddCircle))
  rw [← AddCircle.coe_neg, hE]

/-- Every orientation-preserving finite affine torus quotient has one of the
five exact rotation-only normal forms after translation reduction. -/
theorem exists_rotationAffineNormalForm [Finite G] {b : LatticeBasis}
    (hb : lattice b = translationPreimage basis A.translationSubgroup)
    (hpos : ∀ g, 0 < LinearMap.det (A.linear g).toLinearMap) :
    ∃ (g : A.linear.range) (kind : FlatOrbifoldType),
      (A.pointGroupAction hb).IsRotationAffineNormalForm g kind := by
  let B := A.pointGroupAction hb
  let _ := B.torusMulAction
  let _ : Finite A.linear.range := Finite.of_surjective _ A.linear.rangeRestrict_surjective
  have hPos (L : A.linear.range) : 0 < LinearMap.det L.val.toLinearMap := by
    obtain ⟨g, rfl⟩ := A.linear.rangeRestrict_surjective L
    exact hpos g
  let _ := isCyclic_of_finite_rotation_subgroup A.linear.range hPos
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := A.linear.range)
  have hCard : orderOf g = Nat.card A.linear.range :=
    orderOf_eq_card_of_forall_mem_zpowers hg
  have hOrd : orderOf (B.linear g) = Nat.card A.linear.range :=
    (orderOf_injective B.linear Subtype.val_injective g).trans hCard
  have hSize := card_finite_lattice_rotation_subgroup b A.linear.range hPos B.lattice_mem
  change Nat.card A.linear.range ∈ ({1, 2, 3, 4, 6} : Finset ℕ) at hSize
  simp only [Finset.mem_insert, Finset.mem_singleton] at hSize
  obtain ⟨x, hx⟩ := A.exists_pointGroup_fixedPoint_of_det_pos hb hpos
  rcases hSize with (h | h | h | h | h)
  · have hUnique := (Nat.card_eq_one_iff_unique.mp h).1
    refine ⟨g, .p1, fun k => hUnique.elim k 1, latticeCoordinateHomeomorph b, ?_⟩
    intro p
    rw [hUnique.elim g 1, one_smul]
  · obtain ⟨E, hE⟩ := B.exists_halfTurnRotationTorusCoordinates
      g x (hx g) (hPos g) (hOrd.trans h)
    exact ⟨g, .p2, hOrd.trans h, hg, E, hE⟩
  · obtain ⟨E, hE, -⟩ := B.exists_thirdTurnTorusCoordinates
      g x (hx g) (hPos g) (hOrd.trans h)
    exact ⟨g, .p3, hOrd.trans h, hg, E, hE⟩
  · obtain ⟨r, E, hr, hE⟩ := B.exists_quarterTurnRotationTorusCoordinates
      g x (hx g) (hPos g) (hOrd.trans h)
    exact ⟨g, .p4, hOrd.trans h, hg, r, hr, E, hE⟩
  · let r := g ^ 2
    let n := g ^ 3
    have hgOrder : orderOf g = 6 := hCard.trans h
    have hrOrder : orderOf (B.linear r) = 3 := by
      change orderOf (B.linear (g ^ 2)) = 3
      rw [map_pow, orderOf_pow_of_dvd (by decide : 2 ≠ 0)
        (by rw [hOrd.trans h]; decide), hOrd.trans h]
    have hnOrder : orderOf (B.linear n) = 2 := by
      change orderOf (B.linear (g ^ 3)) = 2
      rw [map_pow, orderOf_pow_of_dvd (by decide : 3 ≠ 0)
        (by rw [hOrd.trans h]; decide), hOrd.trans h]
    have hnInv (p : Plane) : B.linear n p = -p :=
      linearRotation_order_two (B.linear n) (hPos n) hnOrder p
    obtain ⟨E, hR, hInv⟩ := B.exists_thirdTurnTorusCoordinates
      r x (hx r) (hPos r) hrOrder
    have hN (p : UnitAddCircle × UnitAddCircle) : n • E p = E (-p) :=
      hInv n (hx n) hnInv p
    have hSix : g ^ 6 = 1 := hgOrder ▸ pow_orderOf_eq_one g
    have hgn : g = r ^ 2 * n := by
      change g = (g ^ 2) ^ 2 * g ^ 3
      rw [← pow_mul, ← pow_add, show 2 * 2 + 3 = 1 + 6 by norm_num,
        pow_add, pow_one, hSix, mul_one]
    refine ⟨g, .p6, hOrd.trans h, hg, E, fun p => ?_⟩
    rw [hgn, mul_smul, hN, pow_two, mul_smul, hR, hR]
    apply congrArg E
    rcases p with ⟨p, q⟩
    apply Prod.ext
    · simp [sixthTurnCirclePair, thirdTurnCirclePair]
      abel
    · simp [sixthTurnCirclePair, thirdTurnCirclePair]

/-- The type of a rotation-only normal form determines the cardinality of the
linear image. -/
theorem rotationAffineNormalForm_card [Finite G] (hLin : Injective A.linear)
    {g : G} {kind : FlatOrbifoldType} (h : A.IsRotationAffineNormalForm g kind) :
    (kind = .p1 ∧ Nat.card G = 1) ∨
    (kind = .p2 ∧ Nat.card G = 2) ∨
    (kind = .p3 ∧ Nat.card G = 3) ∨
    (kind = .p4 ∧ Nat.card G = 4) ∨
    (kind = .p6 ∧ Nat.card G = 6) := by
  let _ := A.torusMulAction
  cases kind <;> simp only [IsRotationAffineNormalForm] at h
  · left
    refine ⟨rfl, Nat.card_eq_one_iff_unique.mpr ?_⟩
    exact ⟨⟨fun a b => (h.1 a).trans (h.1 b).symm⟩, ⟨1⟩⟩
  · right; left
    exact ⟨rfl, (orderOf_eq_card_of_forall_mem_zpowers h.2.1).symm.trans
      ((orderOf_injective A.linear hLin g).symm.trans h.1)⟩
  · right; right; left
    exact ⟨rfl, (orderOf_eq_card_of_forall_mem_zpowers h.2.1).symm.trans
      ((orderOf_injective A.linear hLin g).symm.trans h.1)⟩
  · right; right; right; left
    exact ⟨rfl, (orderOf_eq_card_of_forall_mem_zpowers h.2.1).symm.trans
      ((orderOf_injective A.linear hLin g).symm.trans h.1)⟩
  · right; right; right; right
    exact ⟨rfl, (orderOf_eq_card_of_forall_mem_zpowers h.2.1).symm.trans
      ((orderOf_injective A.linear hLin g).symm.trans h.1)⟩

/-- The five rotation-only affine normal forms are pairwise distinct, detected
by the order of the linear image. -/
theorem rotationAffineNormalForm_unique [Finite G] (hLin : Injective A.linear)
    {g g' : G} {kind kind' : FlatOrbifoldType}
    (h : A.IsRotationAffineNormalForm g kind)
    (h' : A.IsRotationAffineNormalForm g' kind') : kind = kind' := by
  have hc := A.rotationAffineNormalForm_card hLin h
  have hc' := A.rotationAffineNormalForm_card hLin h'
  rcases hc with hc | hc | hc | hc | hc <;>
    rcases hc' with hc' | hc' | hc' | hc' | hc' <;>
    rcases hc with ⟨rfl, hcard⟩ <;>
    rcases hc' with ⟨rfl, hcard'⟩ <;>
    simp_all

end AffineTorusAction

end

end MinMax.FlatTorus
