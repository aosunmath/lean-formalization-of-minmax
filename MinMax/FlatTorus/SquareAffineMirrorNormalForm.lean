import MinMax.FlatTorus.SphereRotationQuotient
import MinMax.FlatTorus.SquareMirrorLinearNormalForm

/-!
# Affine mirror and glide normal forms at rotation order four

After choosing a quarter-turn center and normalizing the reversing
linear part, that reversing element either fixes the center or moves
it to the other quarter-turn center.
-/

namespace MinMax.FlatTorus

open Function
open scoped ComplexConjugate

private instance : Fact (0 < (1 : ℝ)) := ⟨one_pos⟩

/-- The quarter turn on the square period torus has exactly two fixed points. -/
theorem quarterTurnCirclePair_fixed_iff (p : UnitAddCircle × UnitAddCircle) :
    quarterTurnCirclePair p = p ↔ p = (0, 0) ∨
      p = (((1 / 2 : ℝ) : UnitAddCircle), ((1 / 2 : ℝ) : UnitAddCircle)) := by
  constructor
  · intro h
    have h₁ : -p.2 = p.1 := congrArg Prod.fst h
    have h₂ : p.1 = p.2 := congrArg Prod.snd h
    have hTwo : (2 : ℕ) • p.1 = 0 := by
      rw [two_nsmul]
      exact neg_eq_iff_add_eq_zero.mp (h₂ ▸ h₁)
    obtain ⟨m, hm, he⟩ := (AddCircle.nsmul_eq_zero_iff (n := 2) (by decide)).mp hTwo
    interval_cases m
    · exact Or.inl (Prod.ext (by simpa using he.symm) (by simpa using h₂.symm.trans he.symm))
    · exact Or.inr (Prod.ext (by simpa using he.symm) (by simpa using h₂.symm.trans he.symm))
  · rintro (rfl | rfl)
    · simp [quarterTurnCirclePair]
    · have hHalf : -((1 / 2 : ℝ) : UnitAddCircle) = ((1 / 2 : ℝ) : UnitAddCircle) := by
        apply neg_eq_iff_add_eq_zero.mpr
        rw [← AddCircle.coe_add, show (1 / 2 : ℝ) + 1 / 2 = 1 by norm_num, AddCircle.coe_period]
      exact Prod.ext hHalf rfl

namespace AffineTorusAction

variable {G : Type*} [Group G] {basis : LatticeBasis} (A : AffineTorusAction G basis)

private theorem smul_add_lift (g : G) (x : Torus basis) (p : Plane) :
    letI := A.torusMulAction
    g • (x + (p : Torus basis)) = g • x + ((A.linear g p : Plane) : Torus basis) := by
  let _ := A.torusMulAction
  change A.linearTorus g (x + (p : Torus basis)) + A.translation g =
    (A.linearTorus g x + A.translation g) + A.linearTorus g (p : Torus basis)
  rw [map_add, add_right_comm]

set_option maxHeartbeats 1100000 in
/-- A square reversing action at rotation order four has either the
untranslated mirror or the half-period glide in period coordinates. -/
theorem exists_quarterTurnAndMirrorTorusCoordinates
    (hLin : Injective A.linear) (g s : G)
    (hg : 0 < LinearMap.det (A.linear g).toLinearMap) (hOrder : orderOf (A.linear g) = 4)
    (hs : LinearMap.det (A.linear s).toLinearMap < 0) :
    letI := A.torusMulAction
    ∃ (r : G) (j : Fin 4) (E : UnitAddCircle × UnitAddCircle ≃ₜ Torus basis),
      (r = g ∨ r = g⁻¹) ∧ (∀ p, r • E p = E (quarterTurnCirclePair p)) ∧
      ((∀ p, (r ^ (j : ℕ) * s) • E p = E (p.1, -p.2)) ∨
       (∀ p, (r ^ (j : ℕ) * s) • E p = E (doubleGlideCirclePair p))) := by
  let _ := A.torusMulAction
  have hgNe : A.linear g ≠ 1 := by
    intro h
    rw [h, orderOf_one] at hOrder
    omega
  obtain ⟨x, hx⟩ := A.exists_fixedOrigin g hgNe hg
  obtain ⟨c, a, ha, hRotation, hLat⟩ :=
    exists_squareRotationLatticeCoordinates basis (A.linear g) (A.lattice_mem g) hg hOrder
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
  let δ := determinantHom.comp A.linear
  have hδg : 0 < δ g := hg
  have hδs : δ s < 0 := hs
  have hδr : 0 < δ r := by
    rcases hr with h | h
    · exact h ▸ hδg
    · rw [h, map_inv]
      exact inv_pos.mpr hδg
  obtain ⟨j, hJ⟩ := exists_quarterTurn_pow_mul_eq_conj_in_squareCoordinates
    basis c ha hLat (A.linear r) (A.linear s) hR hs (A.lattice_mem s)
  let m := r ^ (j : ℕ) * s
  have hM (p : Plane) : c (A.linear m p) = conj (c p) := by
    change c (A.linear (r ^ (j : ℕ) * s) p) = _
    rw [map_mul, map_pow]
    exact hJ p
  have hδm : δ m < 0 := by
    change δ (r ^ (j : ℕ) * s) < 0
    rw [map_mul, map_pow]
    exact mul_neg_of_pos_of_neg (pow_pos hδr _) hδs
  obtain ⟨e, he⟩ := exists_rectangularTorusCoordinates c ha.ne' ha.ne' hLat
  let E := e.trans (Homeomorph.addLeft x)
  let W (u v : ℝ) := complexAxis c 1 (u * a) + complexAxis c Complex.I (v * a)
  have hW (u v : ℝ) : c (W u v) = (↑(u * a) : ℂ) + ↑(v * a) * Complex.I := by
    change c (complexAxis c 1 (u * a) + complexAxis c Complex.I (v * a)) = _
    rw [map_add, complexAxis_coordinates, complexAxis_coordinates]
    simp only [Complex.real_smul, mul_one]
  have hE (u v : ℝ) : E ((u : UnitAddCircle), (v : UnitAddCircle)) = x + (W u v : Torus basis) := by
    change x + e ((u : UnitAddCircle), (v : UnitAddCircle)) = _
    rw [he]
  have hWR (u v : ℝ) : A.linear r (W u v) = W (-v) u := by
    apply c.injective
    rw [hR, hW, hW]
    simp only [neg_mul, Complex.ofReal_neg, Complex.ofReal_mul]
    calc
      _ = (u : ℂ) * (a : ℂ) * Complex.I + (v : ℂ) * (a : ℂ) * Complex.I ^ 2 := by ring
      _ = _ := by rw [Complex.I_sq]; ring
  have hWM (u v : ℝ) : A.linear m (W u v) = W u (-v) := by
    apply c.injective
    rw [hM, hW, hW]
    simp [Complex.conj_I, neg_mul, Complex.ofReal_neg]
  have hAdd (u v u' v' : ℝ) : W u v + W u' v' = W (u + u') (v + v') := by
    apply c.injective
    rw [map_add, hW, hW, hW]
    push_cast
    ring
  have hRAction (p : UnitAddCircle × UnitAddCircle) : r • E p = E (quarterTurnCirclePair p) := by
    rcases p with ⟨u, v⟩
    obtain ⟨u, rfl⟩ := QuotientAddGroup.mk_surjective u
    obtain ⟨v, rfl⟩ := QuotientAddGroup.mk_surjective v
    rw [hE, A.smul_add_lift r x, hxr, hWR]
    change x + (W (-v) u : Torus basis) = E (-(v : UnitAddCircle), (u : UnitAddCircle))
    rw [← AddCircle.coe_neg, hE]
  have hConj : m * r * m⁻¹ = r⁻¹ := by
    apply hLin
    simpa only [map_mul, map_inv] using conjugate_rotation_of_det_neg (A.linear m) (A.linear r) hδm hδr
  have hConjInv : m * r⁻¹ * m⁻¹ = r := by
    simpa only [mul_inv_rev, inv_inv, mul_assoc] using congrArg Inv.inv hConj
  have hComm : r * m = m * r⁻¹ := (eq_mul_of_mul_inv_eq hConjInv).symm
  have hFixM : r • (m • x) = m • x := by
    rw [← mul_smul, hComm, mul_smul, inv_smul_eq_iff.mpr hxr.symm]
  obtain ⟨q, hq⟩ := E.surjective (m • x)
  have hqFix : quarterTurnCirclePair q = q := E.injective (by rw [←hRAction, hq, hFixM])
  obtain ⟨t, ht, hMx⟩ : ∃ t : ℝ, (t = 0 ∨ t = 1 / 2) ∧ m • x = x + (W t t : Torus basis) := by
    rcases (quarterTurnCirclePair_fixed_iff q).mp hqFix with h | h
    · refine ⟨0, Or.inl rfl, ?_⟩
      rw [← hq, h]
      exact hE 0 0
    · refine ⟨1 / 2, Or.inr rfl, ?_⟩
      rw [← hq, h, hE]
  have hMAction (p : UnitAddCircle × UnitAddCircle) :
      m • E p = E ((t : UnitAddCircle) + p.1, (t : UnitAddCircle) - p.2) := by
    rcases p with ⟨u, v⟩
    obtain ⟨u, rfl⟩ := QuotientAddGroup.mk_surjective u
    obtain ⟨v, rfl⟩ := QuotientAddGroup.mk_surjective v
    rw [hE, A.smul_add_lift m x, hMx, hWM, add_assoc, ← QuotientAddGroup.mk_add, hAdd]
    change x + (W (t + u) (t + -v) : Torus basis) =
      E ((t : UnitAddCircle) + (u : UnitAddCircle), (t : UnitAddCircle) - (v : UnitAddCircle))
    rw [← AddCircle.coe_add, ← AddCircle.coe_sub, hE, sub_eq_add_neg]
  refine ⟨r, j, E, hr, hRAction, ?_⟩
  rcases ht with rfl | rfl
  · exact Or.inl (fun p => by simpa only [AddCircle.coe_zero, zero_add, zero_sub] using hMAction p)
  · exact Or.inr (fun p => by
      rw [hMAction]
      congr 1
      exact Prod.ext (add_comm _ _) ((sub_eq_add_neg _ _).trans (add_comm _ _)))

end AffineTorusAction
end MinMax.FlatTorus
