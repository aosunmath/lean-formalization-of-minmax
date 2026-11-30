import MinMax.FlatTorus.DihedralFixedOrigin
import MinMax.FlatTorus.TriangularDihedralMirrorQuotient
import MinMax.FlatTorus.TriangularMirrorNormalForm

/-!
# The reduced affine quotient with third turns and mirrors

The common fixed origin and triangular period coordinates put the
reversing coset into one of the two triangular dihedral normal forms.
-/

namespace MinMax.FlatTorus.AffineTorusAction

open Function Metric

private instance : Fact (0 < (1 : ℝ)) := ⟨one_pos⟩

variable {G : Type*} [Group G] {basis : LatticeBasis} (A : AffineTorusAction G basis)

/-- The reduced affine action has the six normal forms of one of the
two triangular dihedral models. -/
theorem exists_threeRotationDihedral_normalForms
    (hLin : Injective A.linear) (r s : G)
    (hr : 0 < LinearMap.det (A.linear r).toLinearMap)
    (hOrder : orderOf (A.linear r) = 3)
    (hs : LinearMap.det (A.linear s).toLinearMap < 0)
    (hGen : ∀ k : G, 0 < LinearMap.det (A.linear k).toLinearMap → k ∈ Subgroup.zpowers r) :
    letI := A.torusMulAction
    ∃ (E : UnitAddCircle × UnitAddCircle ≃ₜ Torus basis) (e : TriangularDihedralIndex ≃ G)
      (negativeSwap : Bool),
      ∀ i p, e i • E p = E (if negativeSwap then triangularNegativeSwapDihedralMap i p
        else triangularSwapDihedralMap i p) := by
  classical
  let _ := A.torusMulAction
  let d := determinantHom.comp A.linear
  have hr' : 0 < d r := hr
  have hs' : d s < 0 := hs
  have hrOrder : orderOf r = 3 := (orderOf_injective A.linear hLin r).symm.trans hOrder
  obtain ⟨x, hFix⟩ := A.exists_fixedOrigin_of_rotationOrder_three_or_six hLin r hr (Or.inl hOrder) hGen
  obtain ⟨E, hR, ⟨j, hj⟩, _⟩ := A.exists_thirdTurnAndMirrorTorusCoordinates r s x hFix hr hOrder hs
  let m := r ^ (j : ℕ) * s
  have hm : d m < 0 := by
    change d (r ^ (j : ℕ) * s) < 0
    rw [map_mul, map_pow]
    exact mul_neg_of_pos_of_neg (pow_pos hr' _) hs'
  let rep (i : TriangularDihedralIndex) := r ^ (i.1 : ℕ) * if i.2 then m else 1
  have hPowers (k : G) (hk : 0 < d k) : ∃ i : Fin 3, k = r ^ (i : ℕ) := by
    obtain ⟨n, hn, he⟩ := Finset.mem_image.mp ((orderOf_pos_iff.mp (by rw [hrOrder]; decide) :
      IsOfFinOrder r).mem_zpowers_iff_mem_range_orderOf.mp (hGen k hk))
    exact ⟨⟨n, by simpa only [Finset.mem_range, hrOrder] using hn⟩, he.symm⟩
  have hSurj : Surjective rep := by
    intro k
    have hk : d k = 1 ∨ d k = -1 := det_isometry_eq_one_or_neg_one (A.linear k)
    rcases hk with hk | hk
    · obtain ⟨i, hi⟩ := hPowers k (hk.symm ▸ one_pos)
      exact ⟨(i, false), by simpa [rep] using hi.symm⟩
    · have hkm : 0 < d (k * m⁻¹) := by
        rw [map_mul, map_inv, hk]
        exact mul_pos_of_neg_of_neg neg_one_lt_zero (inv_lt_zero.mpr hm)
      obtain ⟨i, hi⟩ := hPowers (k * m⁻¹) hkm
      exact ⟨(i, true), by simpa [rep] using (eq_mul_of_mul_inv_eq hi).symm⟩
  have hD : d r = 1 := by
    have h : d r = 1 ∨ d r = -1 := det_isometry_eq_one_or_neg_one (A.linear r)
    exact h.resolve_right (by linarith)
  have hRepDet (i : Fin 3) (a : Bool) : d (rep (i, a)) = if a then d m else 1 := by
    cases a <;> simp [rep, hD]
  have hInj : Injective rep := by
    rintro ⟨i, a⟩ ⟨i', a'⟩ h
    have ha : a = a' := by
      have hd := congrArg d h
      rw [hRepDet i a, hRepDet i' a'] at hd
      cases a <;> cases a' <;> simp at hd ⊢ <;> linarith only [hm, hd]
    subst a'
    have hPow : r ^ (i : ℕ) = r ^ (i' : ℕ) := mul_right_cancel h
    have hMod := pow_inj_mod.mp hPow
    rw [hrOrder, Nat.mod_eq_of_lt i.isLt, Nat.mod_eq_of_lt i'.isLt] at hMod
    rw [Fin.ext hMod]
  let e := Equiv.ofBijective rep ⟨hInj, hSurj⟩
  rcases hj with hM | hM
  · refine ⟨E, e, false, ?_⟩
    rintro ⟨i, a⟩ p
    change rep (i, a) • E p = E (triangularSwapDihedralMap (i, a) p)
    fin_cases i <;> cases a <;>
      (simp [rep, pow_two, mul_smul, hR, m, hM, triangularSwapDihedralMap, triangularSwap]; rfl)
  · refine ⟨E, e, true, ?_⟩
    rintro ⟨i, a⟩ p
    change rep (i, a) • E p = E (triangularNegativeSwapDihedralMap (i, a) p)
    fin_cases i <;> cases a <;>
      (simp [rep, pow_two, mul_smul, hR, m, hM, triangularNegativeSwapDihedralMap, triangularNegativeSwap]; rfl)

/-- Both triangular dihedral normal forms give a disk quotient. -/
theorem threeRotationDihedralQuotient_topology
    (hLin : Injective A.linear) (r s : G)
    (hr : 0 < LinearMap.det (A.linear r).toLinearMap)
    (hOrder : orderOf (A.linear r) = 3)
    (hs : LinearMap.det (A.linear s).toLinearMap < 0)
    (hGen : ∀ k : G, 0 < LinearMap.det (A.linear k).toLinearMap → k ∈ Subgroup.zpowers r) :
    letI := A.torusMulAction
    Nonempty (TorusOrbit G basis ≃ₜ closedBall (0 : ℂ) 1) := by
  let _ := A.torusMulAction
  obtain ⟨E, e, negativeSwap, hEval⟩ := A.exists_threeRotationDihedral_normalForms hLin r s hr hOrder hs hGen
  let P := UnitAddCircle × UnitAddCircle
  have hF (F : P → closedBall (0 : ℂ) 1) (hCont : Continuous F) (hSurj : Surjective F)
      (hFib : ∀ p q : P, F p = F q ↔ ∃ i : TriangularDihedralIndex,
        (if negativeSwap then triangularNegativeSwapDihedralMap i q else triangularSwapDihedralMap i q) = p) :
      Nonempty (TorusOrbit G basis ≃ₜ closedBall (0 : ℂ) 1) := by
    refine ⟨quotientHomeomorphOfFibers (MulAction.orbitRel G (Torus basis)) (F ∘ E.symm)
      (hCont.comp E.symm.continuous) (hSurj.comp E.symm.surjective) ?_⟩
    intro x y
    obtain ⟨p, rfl⟩ := E.surjective x
    obtain ⟨q, rfl⟩ := E.surjective y
    change F (E.symm (E p)) = F (E.symm (E q)) ↔ _
    rw [E.symm_apply_apply, E.symm_apply_apply, hFib, MulAction.orbitRel_apply, MulAction.mem_orbit_iff]
    constructor
    · rintro ⟨i, hi⟩
      exact ⟨e i, (hEval i q).trans (congrArg E hi)⟩
    · rintro ⟨g, hg⟩
      obtain ⟨i, rfl⟩ := e.surjective g
      exact ⟨i, E.injective ((hEval i q).symm.trans hg)⟩
  cases negativeSwap
  · exact hF triangularSwapDihedralFold continuous_triangularSwapDihedralFold
      triangularSwapDihedralFold_surjective fun p q =>
        (triangularSwapDihedralFold_eq_iff p q).trans (triangularSwapDihedralRel_iff_exists_normalForm p q)
  · exact hF triangularNegativeSwapDihedralFold continuous_triangularNegativeSwapDihedralFold
      triangularNegativeSwapDihedralFold_surjective fun p q =>
        (triangularNegativeSwapDihedralFold_eq_iff p q).trans
          (triangularNegativeSwapDihedralRel_iff_exists_normalForm p q)

/-- The six-map normal forms determine the stabilizer sizes at the three
third-turn fixed points. -/
theorem threeRotationDihedral_stabilizer_cards :
    letI := A.torusMulAction
    ∀ (E : UnitAddCircle × UnitAddCircle ≃ₜ Torus basis)
      (e : TriangularDihedralIndex ≃ G) (negativeSwap : Bool)
      (_ : ∀ i p, e i • E p = E (if negativeSwap then triangularNegativeSwapDihedralMap i p
        else triangularSwapDihedralMap i p)),
    Nat.card (MulAction.stabilizer G (E triangularZeroThird)) = 6 ∧
      Nat.card (MulAction.stabilizer G (E triangularFirstThird)) = (if negativeSwap then 6 else 3) ∧
      Nat.card (MulAction.stabilizer G (E triangularSecondThird)) = (if negativeSwap then 6 else 3) := by
  let _ := A.torusMulAction
  intro E e negativeSwap hEval
  let P := UnitAddCircle × UnitAddCircle
  let Rel (q p : P) := if negativeSwap then TriangularNegativeSwapDihedralRel q p
    else TriangularSwapDihedralRel q p
  have hMem (q p : P) : Rel q p ↔ E q ∈ MulAction.orbit G (E p) := by
    have hRel : Rel q p ↔ ∃ i : TriangularDihedralIndex,
        (if negativeSwap then triangularNegativeSwapDihedralMap i p else triangularSwapDihedralMap i p) = q := by
      cases negativeSwap
      · exact triangularSwapDihedralRel_iff_exists_normalForm q p
      · exact triangularNegativeSwapDihedralRel_iff_exists_normalForm q p
    rw [hRel, MulAction.mem_orbit_iff]
    constructor
    · rintro ⟨i, hi⟩
      exact ⟨e i, (hEval i p).trans (congrArg E hi)⟩
    · rintro ⟨g, hg⟩
      obtain ⟨i, rfl⟩ := e.surjective g
      exact ⟨i, E.injective ((hEval i p).symm.trans hg)⟩
  have hGroup : Nat.card G = 6 := by
    rw [← Nat.card_congr e, Nat.card_eq_fintype_card]
    decide
  have hStab (p : P) (S : Set P) (hSet : ∀ q, q ∈ S ↔ Rel q p) :
      S.ncard * Nat.card (MulAction.stabilizer G (E p)) = 6 := by
    let E' : S ≃ MulAction.orbit G (E p) := E.toEquiv.subtypeEquiv fun q => (hSet q).trans (hMem q p)
    have h := Nat.card_congr (MulAction.orbitProdStabilizerEquivGroup G (E p))
    rw [Nat.card_prod, ← Nat.card_congr E', hGroup] at h
    exact h
  have hDistinct : triangularFirstThird ≠ triangularSecondThird := by
    intro h
    exact triangularNegativeSwap_third_order_orbits.2.2.2.2.2 (Or.inl (Or.inl h))
  cases negativeSwap
  · have h₀ := hStab triangularZeroThird {triangularZeroThird}
      (fun q => (triangularSwap_orbitRel_zero_iff q).symm)
    have h₁ := hStab triangularFirstThird {triangularFirstThird, triangularSecondThird}
      (fun q => (triangularSwap_orbitRel_nonzeroThird_iff q).symm)
    have hOrbitEq : MulAction.orbit G (E triangularSecondThird) = MulAction.orbit G (E triangularFirstThird) :=
      MulAction.orbit_eq_iff.mpr ((hMem triangularSecondThird triangularFirstThird).mp
        triangularSwap_third_order_orbits.2.2)
    have h₂ := Nat.card_congr (MulAction.orbitProdStabilizerEquivGroup G (E triangularSecondThird))
    rw [Nat.card_prod, hOrbitEq, hGroup] at h₂
    have hCard : Nat.card (MulAction.orbit G (E triangularFirstThird)) = 2 := by
      let E' : ({triangularFirstThird, triangularSecondThird} : Set P) ≃
          MulAction.orbit G (E triangularFirstThird) :=
        E.toEquiv.subtypeEquiv fun q =>
          (triangularSwap_orbitRel_nonzeroThird_iff q).symm.trans (hMem q triangularFirstThird)
      rw [← Nat.card_congr E']
      exact Set.ncard_pair hDistinct
    rw [hCard] at h₂
    rw [Set.ncard_singleton, one_mul] at h₀
    rw [Set.ncard_pair hDistinct] at h₁
    refine ⟨h₀, ?_, ?_⟩
    · change Nat.card (MulAction.stabilizer G (E triangularFirstThird)) = 3
      omega
    · change Nat.card (MulAction.stabilizer G (E triangularSecondThird)) = 3
      omega
  · have h₀ := hStab triangularZeroThird {triangularZeroThird}
      (fun q => (triangularNegativeSwap_orbitRel_zero_iff q).symm)
    have h₁ := hStab triangularFirstThird {triangularFirstThird}
      (fun q => (triangularNegativeSwap_orbitRel_firstThird_iff q).symm)
    have h₂ := hStab triangularSecondThird {triangularSecondThird}
      (fun q => (triangularNegativeSwap_orbitRel_secondThird_iff q).symm)
    simpa only [Bool.true_eq, ↓reduceIte, Set.ncard_singleton, one_mul] using And.intro h₀ (And.intro h₁ h₂)

/-- The triangular disk conclusion is unchanged by the translation quotient. -/
theorem threeRotationPointGroupDihedralQuotient_topology [Finite G] {b : LatticeBasis}
    (hb : lattice b = translationPreimage basis A.translationSubgroup)
    (r s : A.linear.range)
    (hr : 0 < LinearMap.det r.val.toLinearMap) (hOrder : orderOf r.val = 3)
    (hs : LinearMap.det s.val.toLinearMap < 0)
    (hGen : ∀ k : A.linear.range,
      0 < LinearMap.det k.val.toLinearMap → k ∈ Subgroup.zpowers r) :
    letI := A.torusMulAction
    Nonempty (TorusOrbit G basis ≃ₜ closedBall (0 : ℂ) 1) := by
  let _ := A.torusMulAction
  let B := A.pointGroupAction hb
  obtain ⟨D⟩ := B.threeRotationDihedralQuotient_topology Subtype.val_injective r s hr hOrder hs hGen
  exact ⟨(A.translationReducedOrbitHomeomorph hb).trans D⟩

end MinMax.FlatTorus.AffineTorusAction
