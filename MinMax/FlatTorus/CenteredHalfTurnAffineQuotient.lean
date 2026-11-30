import MinMax.FlatTorus.CenteredDoubleReflectionQuotient
import MinMax.FlatTorus.CenteredHalfTurnShift
import MinMax.FlatTorus.DihedralFixedOrigin

/-!
# Centered affine half-turn and mirror actions

The centered period coordinates and the removal of the mirror translation
put the affine action into the explicit centered double-reflection model.
-/

namespace MinMax.FlatTorus.AffineTorusAction

open Function Metric Set
open scoped ComplexConjugate

variable {G : Type*} [Group G] {basis : LatticeBasis} (A : AffineTorusAction G basis)

set_option maxHeartbeats 1100000 in
/-- The four-element affine action on a centered rectangular lattice is
conjugate to the coordinate sign changes after rebasing the half-turn center. -/
theorem exists_centeredHalfTurnTorusCoordinates (r s : G)
    (hr : 0 < LinearMap.det (A.linear r).toLinearMap) (hrNe : A.linear r ≠ 1)
    (hrNeg : ∀ p : Plane, A.linear r p = -p) (hComm : r * s = s * r) (hsSq : s * s = 1)
    (c : Plane ≃ₗᵢ[ℝ] ℂ) (hc : ∀ p, c (A.linear s p) = conj (c p)) {a b : ℝ}
    (ha : a ≠ 0) (hb : b ≠ 0) (hLat : IsCenteredRectangularLattice basis c a b) :
    letI := A.torusMulAction
    ∃ E : CenteredCirclePair ≃ₜ Torus basis,
      (∀ p, r • E p = E (doubleReflectionHalfTurn • p)) ∧
      (∀ p, s • E p = E (secondReflection • p)) := by
  let _ := A.torusMulAction
  obtain ⟨x, hx⟩ := A.exists_fixedOrigin r hrNe hr
  obtain ⟨F, hF, hSurj, hCoord, hKer⟩ := exists_centeredTorusCoordinates c ha hb hLat
  let M (p : UnitAddCircle × UnitAddCircle) : UnitAddCircle × UnitAddCircle := (p.1, -p.2)
  let W (u v : ℝ) := complexAxis c 1 (u * a) + complexAxis c Complex.I (v * b)
  have hW (u v : ℝ) : c (W u v) = (↑(u * a) : ℂ) + ↑(v * b) * Complex.I := by
    change c (complexAxis c 1 (u * a) + complexAxis c Complex.I (v * b)) = _
    rw [map_add, complexAxis_coordinates, complexAxis_coordinates]
    simp only [Complex.real_smul, mul_one]
  have hLinearS (p : UnitAddCircle × UnitAddCircle) : A.linearTorus s (F p) = F (M p) := by
    rcases p with ⟨u, v⟩
    obtain ⟨u, rfl⟩ := QuotientAddGroup.mk_surjective u
    obtain ⟨v, rfl⟩ := QuotientAddGroup.mk_surjective v
    have he : A.linear s (W u v) = W u (-v) := by
      apply c.injective
      rw [hc, hW, hW]
      simp [Complex.conj_I, neg_mul, Complex.ofReal_neg]
    change A.linearTorus s (F ((u : UnitAddCircle), (v : UnitAddCircle))) = F (↑u, -(↑v))
    rw [← AddCircle.coe_neg, hCoord, hCoord]
    change ((A.linear s (W u v) : Plane) : Torus basis) = (W u (-v) : Torus basis)
    rw [he]
  have hLinearR (p : Torus basis) : A.linearTorus r p = -p := by
    obtain ⟨p, rfl⟩ := QuotientAddGroup.mk_surjective p
    change ((A.linear r p : Plane) : Torus basis) = -(p : Torus basis)
    rw [hrNeg, QuotientAddGroup.mk_neg]
  obtain ⟨t, ht⟩ := hSurj (s • x - x)
  have hSx : s • x = x + F t := by rw [ht, add_sub_cancel]
  have hS (p : UnitAddCircle × UnitAddCircle) : s • (x + F p) = x + F (t + M p) := by
    change A.linearTorus s (x + F p) + A.translation s = _
    rw [map_add, hLinearS, map_add, ← add_assoc x, ← hSx]
    change A.linearTorus s x + F (M p) + A.translation s =
      (A.linearTorus s x + A.translation s) + F (M p)
    abel
  have hR (p : UnitAddCircle × UnitAddCircle) : r • (x + F p) = x + F (-p) := by
    have hx' : A.linearTorus r x + A.translation r = x := hx
    change A.linearTorus r (x + F p) + A.translation r = _
    rw [map_add, hLinearR (F p), map_neg]
    calc
      _ = (A.linearTorus r x + A.translation r) + -F p := by abel
      _ = _ := by rw [hx']
  have htInv : F (-t) = F t := by
    have hrS : r • (s • x) = s • x := by rw [← mul_smul, hComm, mul_smul, hx]
    rw [hSx, hR] at hrS
    exact add_left_cancel hrS
  have htSq : F (t + M t) = 0 := by
    have hSq : s • (s • x) = x := by rw [← mul_smul, hsSq, one_smul]
    rw [hSx, hS] at hSq
    exact add_left_cancel (hSq.trans (add_zero _).symm)
  obtain ⟨z, hzInv, hzShift⟩ := centeredHalfTurn_reflection_has_rebased_origin F hKer t htInv htSq
  let y := x + F z
  have hRy : r • y = y := by dsimp [y]; rw [hR, hzInv]
  have hSy : s • y = y := by
    have hSum : F (t + M z) = F z := by
      rw [map_add, ← hzShift, map_sub, sub_add_cancel]
    dsimp [y]
    rw [hS, hSum]
  let D (p : UnitAddCircle × UnitAddCircle) := y + F p
  have hDR (p : UnitAddCircle × UnitAddCircle) : r • D p = D (-p) := by
    have hy' : A.linearTorus r y + A.translation r = y := hRy
    change A.linearTorus r (y + F p) + A.translation r = y + F (-p)
    rw [map_add, hLinearR (F p), map_neg]
    calc
      _ = (A.linearTorus r y + A.translation r) + -F p := by abel
      _ = _ := by rw [hy']
  have hDS (p : UnitAddCircle × UnitAddCircle) : s • D p = D (M p) := by
    have hy' : A.linearTorus s y + A.translation s = y := hSy
    change A.linearTorus s (y + F p) + A.translation s = y + F (M p)
    rw [map_add, hLinearS]
    calc
      _ = (A.linearTorus s y + A.translation s) + F (M p) := by abel
      _ = _ := by rw [hy']
  have hDSurj : Surjective D := fun w => by
    obtain ⟨p, hp⟩ := hSurj (w - y)
    exact ⟨p, by simp [D, hp]⟩
  have hDFiber (p q : UnitAddCircle × UnitAddCircle) : D p = D q ↔
      p = q ∨ p = centeredDiagonalShift q := by
    change y + F p = y + F q ↔ _
    rw [add_right_inj]
    have he : F p = F q ↔ F (p - q) = 0 := by rw [map_sub, sub_eq_zero]
    rw [he, hKer, sub_eq_zero, sub_eq_iff_eq_add, centeredDiagonalShift, add_comm centeredDiagonalHalfPeriod]
  let E : CenteredCirclePair ≃ₜ Torus basis := involutionOrbitHomeomorph
    centeredDiagonalShift involutive_centeredDiagonalShift D (continuous_const.add hF) hDSurj hDFiber
  refine ⟨E, ?_, ?_⟩
  · apply Quotient.ind
    intro p
    change r • D p = D (-p)
    exact hDR p
  · apply Quotient.ind
    intro p
    change s • D p = D (M p)
    exact hDS p

/-- The centered affine half-turn and mirror quotient is a closed disk. -/
theorem centeredHalfTurnDihedralQuotient_topology (r s : G)
    (hr : 0 < LinearMap.det (A.linear r).toLinearMap) (hrNe : A.linear r ≠ 1)
    (hrNeg : ∀ p : Plane, A.linear r p = -p) (hComm : r * s = s * r) (hsSq : s * s = 1)
    (hGroup : ∀ g : G, g = 1 ∨ g = r ∨ g = s ∨ g = r * s)
    (c : Plane ≃ₗᵢ[ℝ] ℂ) (hc : ∀ p, c (A.linear s p) = conj (c p)) {a b : ℝ}
    (ha : a ≠ 0) (hb : b ≠ 0) (hLat : IsCenteredRectangularLattice basis c a b) :
    letI := A.torusMulAction
    Nonempty (TorusOrbit G basis ≃ₜ closedBall (0 : ℂ) 1) := by
  let _ := A.torusMulAction
  obtain ⟨E, hR, hS⟩ := A.exists_centeredHalfTurnTorusCoordinates r s hr hrNe hrNeg hComm hsSq c hc ha hb hLat
  have hRS (p : CenteredCirclePair) : (r * s) • E p = E (firstReflection • p) := by
    rw [mul_smul, hS, hR, ← mul_smul]
    rfl
  refine ⟨quotientHomeomorphOfFibers (MulAction.orbitRel G (Torus basis))
    (centeredDoubleReflectionFold ∘ E.symm) (continuous_centeredDoubleReflectionFold.comp E.symm.continuous)
    (centeredDoubleReflectionFold_surjective.comp E.symm.surjective) ?_⟩
  intro x y
  obtain ⟨p, rfl⟩ := E.surjective x
  obtain ⟨q, rfl⟩ := E.surjective y
  change centeredDoubleReflectionFold (E.symm (E p)) = centeredDoubleReflectionFold (E.symm (E q)) ↔ _
  rw [E.symm_apply_apply, E.symm_apply_apply, centeredDoubleReflectionFold_eq_iff,
    MulAction.orbitRel_apply, MulAction.mem_orbit_iff, MulAction.orbitRel_apply, MulAction.mem_orbit_iff]
  constructor
  · rintro ⟨⟨i, j⟩, h⟩
    cases i <;> cases j
    · have h' : (1 : RectangularReflectionGroup) • q = p := h
      rw [one_smul] at h'
      exact ⟨1, (one_smul G (E q)).trans (congrArg E h')⟩
    · exact ⟨s, (hS q).trans (congrArg E h)⟩
    · exact ⟨r * s, (hRS q).trans (congrArg E h)⟩
    · exact ⟨r, (hR q).trans (congrArg E h)⟩
  · rintro ⟨k, hk⟩
    rcases hGroup k with rfl | rfl | rfl | rfl
    · exact ⟨1, by rw [one_smul]; exact E.injective ((one_smul _ _).symm.trans hk)⟩
    · exact ⟨doubleReflectionHalfTurn, E.injective ((hR q).symm.trans hk)⟩
    · exact ⟨secondReflection, E.injective ((hS q).symm.trans hk)⟩
    · exact ⟨firstReflection, E.injective ((hRS q).symm.trans hk)⟩

/-- In centered coordinates, the actual affine stabilizers have exactly the
same cardinalities as the stabilizers of the explicit mirror model. -/
theorem centeredHalfTurn_stabilizer_card_of_coordinates (r s : G)
    (hr : 0 < LinearMap.det (A.linear r).toLinearMap) (hrNe : A.linear r ≠ 1)
    (hs : LinearMap.det (A.linear s).toLinearMap < 0)
    (hGroup : ∀ g : G, g = 1 ∨ g = r ∨ g = s ∨ g = r * s)
    (E : CenteredCirclePair ≃ₜ Torus basis) :
    letI := A.torusMulAction
    (∀ p, r • E p = E (doubleReflectionHalfTurn • p)) →
    (∀ p, s • E p = E (secondReflection • p)) →
    ∀ p, Nat.card (MulAction.stabilizer G (E p)) =
      Nat.card (MulAction.stabilizer RectangularReflectionGroup p) := by
  let _ := A.torusMulAction
  intro hR hS p
  let d := determinantHom.comp A.linear
  have hdR : d r = 1 := (det_isometry_eq_one_or_neg_one (A.linear r)).resolve_right (by linarith)
  have hdS : d s = -1 := (det_isometry_eq_one_or_neg_one (A.linear s)).resolve_left (by linarith)
  have hR1 : r ≠ 1 := fun h => hrNe (h ▸ map_one A.linear)
  have hS1 : s ≠ 1 := by
    intro h
    have he := congrArg d h
    rw [hdS, map_one] at he
    norm_num at he
  have hRS1 : r * s ≠ 1 := by
    intro h
    have he := congrArg d h
    rw [map_mul, hdR, hdS, map_one] at he
    norm_num at he
  have hRS : r ≠ s := by
    intro h
    have he := congrArg d h
    rw [hdR, hdS] at he
    norm_num at he
  have hRrs : r ≠ r * s := fun h => hS1 (mul_left_cancel ((mul_one r).trans h)).symm
  have hSrs : s ≠ r * s := fun h => hR1 (mul_right_cancel ((one_mul s).trans h)).symm
  let rep (i : RectangularReflectionGroup) :=
    if i.first then (if i.second then r else r * s) else (if i.second then s else 1)
  have hInj : Injective rep := by
    rintro ⟨a, b⟩ ⟨c, e⟩ h
    cases a <;> cases b <;> cases c <;> cases e <;>
      simp [rep, hR1, hS1, hRS1, hRS, hRrs, hSrs, Ne.symm hR1, Ne.symm hS1,
        Ne.symm hRS1, Ne.symm hRS, Ne.symm hRrs, Ne.symm hSrs] at h ⊢
  have hSurj : Surjective rep := by
    intro k
    rcases hGroup k with rfl | rfl | rfl | rfl
    · exact ⟨1, rfl⟩
    · exact ⟨doubleReflectionHalfTurn, rfl⟩
    · exact ⟨secondReflection, rfl⟩
    · exact ⟨firstReflection, rfl⟩
  let e := Equiv.ofBijective rep ⟨hInj, hSurj⟩
  have hEval (i : RectangularReflectionGroup) : e i • E p = E (i • p) := by
    rcases i with ⟨a, b⟩
    cases a <;> cases b
    · change (1 : G) • E p = E ((1 : RectangularReflectionGroup) • p)
      rw [one_smul, one_smul]
    · exact hS p
    · change (r * s) • E p = E (firstReflection • p)
      rw [mul_smul, hS, hR, ← mul_smul]
      rfl
    · exact hR p
  let iso : MulAction.stabilizer RectangularReflectionGroup p ≃ MulAction.stabilizer G (E p) :=
    e.subtypeEquiv (fun i => by
      rw [MulAction.mem_stabilizer_iff, MulAction.mem_stabilizer_iff, hEval i, E.injective.eq_iff])
  exact (Nat.card_congr iso).symm

/-- The order-two centered case is a disk for every translation-reduced affine
action whose reversing generator preserves the centered rectangular lattice. -/
theorem centeredHalfTurnDihedralQuotient_topology_of_rotation_order_two
    (hLin : Injective A.linear) (r s : G)
    (hr : 0 < LinearMap.det (A.linear r).toLinearMap) (hOrder : orderOf (A.linear r) = 2)
    (hs : LinearMap.det (A.linear s).toLinearMap < 0)
    (hGroup : ∀ k : G, k = 1 ∨ k = r ∨ k = s ∨ k = r * s)
    (c : Plane ≃ₗᵢ[ℝ] ℂ) (hc : ∀ p, c (A.linear s p) = conj (c p)) {a b : ℝ}
    (ha : a ≠ 0) (hb : b ≠ 0) (hLat : IsCenteredRectangularLattice basis c a b) :
    letI := A.torusMulAction
    Nonempty (TorusOrbit G basis ≃ₜ closedBall (0 : ℂ) 1) := by
  let _ := A.torusMulAction
  have hrNe : A.linear r ≠ 1 := by
    intro h
    rw [h, orderOf_one] at hOrder
    omega
  have hrOrder : orderOf r = 2 := (orderOf_injective A.linear hLin r).symm.trans hOrder
  have hsOrder : orderOf s = 2 := (orderOf_injective A.linear hLin s).symm.trans
    (orderOf_isometry_of_det_neg (A.linear s) hs)
  have hrr : r * r = 1 := by simpa only [pow_two, hrOrder] using pow_orderOf_eq_one r
  have hss : s * s = 1 := by simpa only [pow_two, hsOrder] using pow_orderOf_eq_one s
  have hInv : r⁻¹ = r := inv_eq_of_mul_eq_one_left hrr
  have hConj : s * r * s⁻¹ = r⁻¹ := hLin (by
    simpa only [map_mul, map_inv] using conjugate_rotation_of_det_neg (A.linear s) (A.linear r) hs hr)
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
  exact A.centeredHalfTurnDihedralQuotient_topology r s hr hrNe hNeg hComm hss hGroup c hc ha hb hLat

end MinMax.FlatTorus.AffineTorusAction
