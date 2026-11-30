import MinMax.FlatTorus.DihedralFixedOrigin
import MinMax.FlatTorus.HexagonalDihedralMirrorQuotient
import MinMax.FlatTorus.TriangularMirrorNormalForm

/-!
# The reduced affine quotient with sixth turns and mirrors

A common fixed origin turns the affine action into a linear action.
The order-three subgroup fixes triangular period coordinates, and the
inversion already in the group normalizes the sign of the reflection.
-/

namespace MinMax.FlatTorus.AffineTorusAction

open Function Metric

private instance : Fact (0 < (1 : ℝ)) := ⟨one_pos⟩

variable {G : Type*} [Group G] {basis : LatticeBasis} (A : AffineTorusAction G basis)

/-- Every reduced affine action with an order-six rotation subgroup and
a reversing element has twelve distinct normal forms in period coordinates. -/
theorem exists_sixRotationDihedral_normalForms
    (hLin : Injective A.linear) (g s : G)
    (hg : 0 < LinearMap.det (A.linear g).toLinearMap)
    (hOrder : orderOf (A.linear g) = 6)
    (hs : LinearMap.det (A.linear s).toLinearMap < 0)
    (hGen : ∀ k : G, 0 < LinearMap.det (A.linear k).toLinearMap → k ∈ Subgroup.zpowers g) :
    letI := A.torusMulAction
    ∃ E : UnitAddCircle × UnitAddCircle ≃ₜ Torus basis,
      ∃ e : HexagonalDihedralIndex ≃ G,
        ∀ i p, e i • E p = E (hexagonalDihedralMap i p) := by
  let _ := A.torusMulAction
  let d := determinantHom.comp A.linear
  have hg' : 0 < d g := hg
  have hs' : d s < 0 := hs
  let r := g ^ 2
  let n := g ^ 3
  have hr : 0 < d r := by change 0 < d (g ^ 2); rw [map_pow]; exact pow_pos hg' _
  have hn : 0 < d n := by change 0 < d (g ^ 3); rw [map_pow]; exact pow_pos hg' _
  have hgOrder : orderOf g = 6 := (orderOf_injective A.linear hLin g).symm.trans hOrder
  have hrOrder : orderOf (A.linear r) = 3 := by
    change orderOf (A.linear (g ^ 2)) = 3
    rw [map_pow, orderOf_pow_of_dvd (by decide : 2 ≠ 0) (by rw [hOrder]; decide), hOrder]
  have hnOrder : orderOf (A.linear n) = 2 := by
    change orderOf (A.linear (g ^ 3)) = 2
    rw [map_pow, orderOf_pow_of_dvd (by decide : 3 ≠ 0) (by rw [hOrder]; decide), hOrder]
  have hnInv : ∀ p : Plane, A.linear n p = -p := linearRotation_order_two _ hn hnOrder
  obtain ⟨x, hFix⟩ := A.exists_fixedOrigin_of_rotationOrder_three_or_six hLin g hg (Or.inr hOrder) hGen
  obtain ⟨E, hR, ⟨i, hI⟩, hN⟩ := A.exists_thirdTurnAndMirrorTorusCoordinates r s x hFix hr hrOrder hs
  have hN' : ∀ p, n • E p = E (-p) := hN n hnInv
  let s₀ := r ^ (i : ℕ) * s
  have hs₀ : d s₀ < 0 := by
    change d (r ^ (i : ℕ) * s) < 0
    rw [map_mul, map_pow]
    exact mul_neg_of_pos_of_neg (pow_pos hr _) hs'
  obtain ⟨m, hm, hM⟩ : ∃ m : G, d m < 0 ∧ ∀ p, m • E p = E (hexagonalSwap p) := by
    rcases hI with h | h
    · exact ⟨s₀, hs₀, h⟩
    · refine ⟨n * s₀, by rw [map_mul]; exact mul_neg_of_pos_of_neg hn hs₀, fun p => ?_⟩
      rw [mul_smul, show s₀ • E p = E (-p.2, -p.1) from h p, hN']
      exact congrArg E (Prod.ext (neg_neg _) (neg_neg _))
  let R (i : Fin 3) := r ^ (i : ℕ)
  let rep (a : HexagonalDihedralIndex) :=
    R a.1 * (if a.2.1 then n else 1) * (if a.2.2 then m else 1)
  have hTurn {a : G} (ha : a = 1 ∨ a = r ∨ a = r ^ 2) : ∃ i : Fin 3, a = R i := by
    rcases ha with rfl | rfl | rfl
    · exact ⟨0, (pow_zero r).symm⟩
    · exact ⟨1, (pow_one r).symm⟩
    · exact ⟨2, rfl⟩
  have hRot (k : G) (hk : 0 < d k) :
      ∃ (i : Fin 3) (j : Bool), k = R i * (if j then n else 1) := by
    rcases sixthTurn_group_cosets g hgOrder k (hGen k hk) with he | ⟨a, ha, he⟩
    · obtain ⟨i, hi⟩ := hTurn he
      exact ⟨i, false, by simpa using hi⟩
    · obtain ⟨i, hi⟩ := hTurn ha
      exact ⟨i, true, by simpa [hi] using he⟩
  have hRep : Surjective rep := by
    intro k
    rcases det_isometry_eq_one_or_neg_one (A.linear k) with hk | hk
    · have hk' : d k = 1 := hk
      obtain ⟨i, j, he⟩ := hRot k (hk'.symm ▸ one_pos)
      exact ⟨(i, j, false), by simpa [rep] using he.symm⟩
    · have hk' : d k = -1 := hk
      have hkm : 0 < d (k * m⁻¹) := by
        rw [map_mul, map_inv, hk']
        exact mul_pos_of_neg_of_neg neg_one_lt_zero (inv_lt_zero.mpr hm)
      obtain ⟨i, j, he⟩ := hRot (k * m⁻¹) hkm
      exact ⟨(i, j, true), by simpa [rep] using (eq_mul_of_mul_inv_eq he).symm⟩
  have hEval (a : HexagonalDihedralIndex) (p : UnitAddCircle × UnitAddCircle) :
      rep a • E p = E (hexagonalDihedralMap a p) := by
    rcases a with ⟨i, j, k⟩
    fin_cases i <;> cases j <;> cases k <;>
      simp [rep, R, pow_two, mul_smul, hR, hN', hM, hexagonalDihedralMap, thirdTurnNormalForm]
  have hgDet : d g = 1 :=
    (det_isometry_eq_one_or_neg_one (A.linear g)).resolve_right (by linarith only [hg])
  have hRepDet (i : Fin 3) (j k : Bool) : d (rep (i, j, k)) = if k then d m else 1 := by
    cases j <;> cases k <;> simp [rep, R, r, n, hgDet]
  have hPow (i : Fin 3) (j : Bool) : R i * (if j then n else 1) =
      g ^ (2 * (i : ℕ) + if j then 3 else 0) := by
    cases j <;> simp [R, r, n, pow_mul, pow_add]
  have hRepInj : Injective rep := by
    rintro ⟨i, j, k⟩ ⟨i', j', k'⟩ h
    have hK : k = k' := by
      have hd := congrArg d h
      rw [hRepDet i j k, hRepDet i' j' k'] at hd
      cases k <;> cases k' <;> simp at hd ⊢ <;> linarith only [hm, hd]
    subst k'
    have hRotEq : R i * (if j then n else 1) = R i' * (if j' then n else 1) :=
      mul_right_cancel h
    rw [hPow, hPow] at hRotEq
    have hMod := (pow_inj_mod.mp hRotEq)
    rw [hgOrder] at hMod
    have hIJ : (i, j) = (i', j') := by
      fin_cases i <;> fin_cases i' <;> cases j <;> cases j' <;> norm_num at *
    injection hIJ with hi hj
    rw [hi, hj]
  exact ⟨E, Equiv.ofBijective rep ⟨hRepInj, hRep⟩, hEval⟩

/-- The stabilizer of a period-coordinate representative has the cardinality
of its fixing normal forms. -/
theorem natCard_stabilizer_eq_card_hexagonalStabilizerIndices :
    letI := A.torusMulAction
    ∀ (E : UnitAddCircle × UnitAddCircle ≃ₜ Torus basis)
      (e : HexagonalDihedralIndex ≃ G)
      (_ : ∀ i p, e i • E p = E (hexagonalDihedralMap i p))
      (p : UnitAddCircle × UnitAddCircle),
    Nat.card (MulAction.stabilizer G (E p)) = (hexagonalStabilizerIndices p).card := by
  let _ := A.torusMulAction
  intro E e hEval p
  classical
  let eS : (hexagonalStabilizerIndices p : Type) ≃ MulAction.stabilizer G (E p) :=
    e.subtypeEquiv (fun i => by
      simp only [hexagonalStabilizerIndices, Finset.mem_filter, Finset.mem_univ, true_and,
        MulAction.mem_stabilizer_iff, hEval i p, E.injective.eq_iff])
  exact (Nat.card_congr eS).symm.trans (Nat.card_eq_finsetCard _)

/-- The quotient of a reduced affine action with six rotations and
mirrors is a closed disk. -/
theorem sixRotationDihedralQuotient_topology
    (hLin : Injective A.linear) (g s : G)
    (hg : 0 < LinearMap.det (A.linear g).toLinearMap)
    (hOrder : orderOf (A.linear g) = 6)
    (hs : LinearMap.det (A.linear s).toLinearMap < 0)
    (hGen : ∀ k : G, 0 < LinearMap.det (A.linear k).toLinearMap → k ∈ Subgroup.zpowers g) :
    letI := A.torusMulAction
    Nonempty (TorusOrbit G basis ≃ₜ closedBall (0 : ℂ) 1) := by
  let _ := A.torusMulAction
  obtain ⟨E, e, hEval⟩ := A.exists_sixRotationDihedral_normalForms hLin g s hg hOrder hs hGen
  let F := hexagonalDihedralFold ∘ E.symm
  refine ⟨quotientHomeomorphOfFibers (MulAction.orbitRel G (Torus basis)) F
    (continuous_hexagonalDihedralFold.comp E.symm.continuous)
    (hexagonalDihedralFold_surjective.comp E.symm.surjective) ?_⟩
  intro x y
  obtain ⟨p, rfl⟩ := E.surjective x
  obtain ⟨q, rfl⟩ := E.surjective y
  change hexagonalDihedralFold (E.symm (E p)) = hexagonalDihedralFold (E.symm (E q)) ↔ _
  rw [E.symm_apply_apply, E.symm_apply_apply, hexagonalDihedralFold_eq_iff,
    hexagonalDihedralRel_iff_exists_normalForm, MulAction.orbitRel_apply, MulAction.mem_orbit_iff]
  constructor
  · rintro ⟨a, ha⟩
    exact ⟨e a, (hEval a q).trans (congrArg E ha)⟩
  · rintro ⟨a, ha⟩
    obtain ⟨i, rfl⟩ := e.surjective a
    exact ⟨i, E.injective ((hEval i q).symm.trans ha)⟩

/-- The disk classification also applies before removing the translation
subgroup, using the period lattice of the translation quotient. -/
theorem sixRotationPointGroupDihedralQuotient_topology [Finite G] {b : LatticeBasis}
    (hb : lattice b = translationPreimage basis A.translationSubgroup)
    (g s : A.linear.range)
    (hg : 0 < LinearMap.det g.val.toLinearMap) (hOrder : orderOf g.val = 6)
    (hs : LinearMap.det s.val.toLinearMap < 0)
    (hGen : ∀ k : A.linear.range,
      0 < LinearMap.det k.val.toLinearMap → k ∈ Subgroup.zpowers g) :
    letI := A.torusMulAction
    Nonempty (TorusOrbit G basis ≃ₜ closedBall (0 : ℂ) 1) := by
  let _ := A.torusMulAction
  let B := A.pointGroupAction hb
  obtain ⟨D⟩ := B.sixRotationDihedralQuotient_topology
    Subtype.val_injective g s hg hOrder hs hGen
  exact ⟨(A.translationReducedOrbitHomeomorph hb).trans D⟩

end MinMax.FlatTorus.AffineTorusAction
