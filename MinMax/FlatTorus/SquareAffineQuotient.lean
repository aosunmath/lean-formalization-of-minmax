import MinMax.FlatTorus.SquareAffineMirrorNormalForm
import MinMax.FlatTorus.SquareDihedralDisk
import MinMax.FlatTorus.SquareGlideMirrorQuotient

/-!
# The reduced affine quotient with quarter turns and mirrors

The square coordinate normal form identifies the quotient with one of
the two square disks and carries its stabilizers to the explicit model.
-/

namespace MinMax.FlatTorus

open Function Metric

private instance : Fact (0 < (1 : ℝ)) := ⟨one_pos⟩

private def squareMirrorIndex (i : SquareGlideIndex) : SquareDihedralGroup :=
  if i.1 = 0 then ⟨false, i.2, false⟩
  else if i.1 = 1 then ⟨!i.2, false, true⟩
  else if i.1 = 2 then ⟨true, !i.2, false⟩
  else ⟨i.2, true, true⟩

/-- Both square models use quarter-turn powers and a single reversing generator. -/
noncomputable def squareDihedralMap (glide : Bool) (i : SquareGlideIndex)
    (p : UnitAddCircle × UnitAddCircle) : UnitAddCircle × UnitAddCircle :=
  if glide then squareGlideMap i p else squareMirrorIndex i • p

private theorem squareMirrorIndex_apply (i : SquareGlideIndex) (p : UnitAddCircle × UnitAddCircle) :
    squareMirrorIndex i • p = squareQuarterTurnNormalForm i.1 (if i.2 then (p.1, -p.2) else p) := by
  obtain ⟨i, b⟩ := i
  fin_cases i <;> cases b <;>
    (simp [squareMirrorIndex, squareQuarterTurnNormalForm, quarterTurnCirclePair]; rfl)

private theorem squareMirrorIndex_bijective : Bijective squareMirrorIndex := by decide

namespace AffineTorusAction

variable {G : Type*} [Group G] {basis : LatticeBasis} (A : AffineTorusAction G basis)

/-- The reduced affine action has the eight normal forms of one of the two square models. -/
theorem exists_fourRotationDihedral_normalForms
    (hLin : Injective A.linear) (g s : G)
    (hg : 0 < LinearMap.det (A.linear g).toLinearMap)
    (hOrder : orderOf (A.linear g) = 4)
    (hs : LinearMap.det (A.linear s).toLinearMap < 0)
    (hGen : ∀ k : G, 0 < LinearMap.det (A.linear k).toLinearMap → k ∈ Subgroup.zpowers g) :
    letI := A.torusMulAction
    ∃ (E : UnitAddCircle × UnitAddCircle ≃ₜ Torus basis) (e : SquareGlideIndex ≃ G) (glide : Bool),
      ∀ i p, e i • E p = E (squareDihedralMap glide i p) := by
  classical
  let _ := A.torusMulAction
  let d := determinantHom.comp A.linear
  obtain ⟨r, j, E, hr, hR, hModel⟩ := A.exists_quarterTurnAndMirrorTorusCoordinates hLin g s hg hOrder hs
  have hgOrder : orderOf g = 4 := (orderOf_injective A.linear hLin g).symm.trans hOrder
  have hrOrder : orderOf r = 4 := by
    rcases hr with rfl | h
    · exact hgOrder
    · rwa [h, orderOf_inv]
  have hZ : Subgroup.zpowers r = Subgroup.zpowers g := by
    rcases hr with rfl | h
    · rfl
    · rw [h, Subgroup.zpowers_inv]
  have hDg : d g = 1 :=
    (det_isometry_eq_one_or_neg_one (A.linear g)).resolve_right (by linarith)
  have hDr : d r = 1 := by
    rcases hr with rfl | h
    · exact hDg
    · rw [h, map_inv, hDg, inv_one]
  let m := r ^ (j : ℕ) * s
  have hm : d m < 0 := by
    change d (r ^ (j : ℕ) * s) < 0
    rw [map_mul, map_pow, hDr, one_pow, one_mul]
    exact hs
  let rep (i : SquareGlideIndex) := r ^ (i.1 : ℕ) * if i.2 then m else 1
  have hPowers (k : G) (hk : 0 < d k) : ∃ i : Fin 4, k = r ^ (i : ℕ) := by
    have hk' : k ∈ Subgroup.zpowers r := hZ ▸ hGen k hk
    obtain ⟨n, hn, he⟩ := Finset.mem_image.mp ((orderOf_pos_iff.mp (by rw [hrOrder]; decide) :
      IsOfFinOrder r).mem_zpowers_iff_mem_range_orderOf.mp hk')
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
  have hRepDet (i : Fin 4) (b : Bool) : d (rep (i, b)) = if b then d m else 1 := by
    cases b <;> simp [rep, hDr]
  have hInj : Injective rep := by
    rintro ⟨i, b⟩ ⟨i', b'⟩ h
    have hb : b = b' := by
      have hd := congrArg d h
      rw [hRepDet i b, hRepDet i' b'] at hd
      cases b <;> cases b' <;> simp at hd ⊢ <;> linarith only [hm, hd]
    subst b'
    have hPow : r ^ (i : ℕ) = r ^ (i' : ℕ) := mul_right_cancel h
    have hMod := pow_inj_mod.mp hPow
    rw [hrOrder, Nat.mod_eq_of_lt i.isLt, Nat.mod_eq_of_lt i'.isLt] at hMod
    rw [Fin.ext hMod]
  let e := Equiv.ofBijective rep ⟨hInj, hSurj⟩
  have hPowerAction (i : Fin 4) (p : UnitAddCircle × UnitAddCircle) :
      r ^ (i : ℕ) • E p = E (squareQuarterTurnNormalForm i p) := by
    fin_cases i <;>
      (simp [squareQuarterTurnNormalForm, pow_succ, mul_smul, hR, quarterTurnCirclePair] <;> rfl)
  rcases hModel with hM | hM
  · refine ⟨E, e, false, ?_⟩
    rintro ⟨i, b⟩ p
    change rep (i, b) • E p = E (squareMirrorIndex (i, b) • p)
    rw [squareMirrorIndex_apply]
    cases b <;> simp [rep, m, mul_smul, hPowerAction, hM]
  · refine ⟨E, e, true, ?_⟩
    rintro ⟨i, b⟩ p
    change rep (i, b) • E p = E (squareGlideMap (i, b) p)
    cases b <;> simp [rep, m, mul_smul, hPowerAction, hM, squareGlideMap]

/-- The affine orbit relation agrees with the orbit relation of the chosen square model. -/
theorem fourRotationDihedral_orbitRel_iff
    (E : UnitAddCircle × UnitAddCircle ≃ₜ Torus basis) (e : SquareGlideIndex ≃ G) (glide : Bool) :
    letI := A.torusMulAction
    (∀ i p, e i • E p = E (squareDihedralMap glide i p)) →
    ∀ p q, MulAction.orbitRel G (Torus basis) (E p) (E q) ↔
      ∃ i : SquareGlideIndex, squareDihedralMap glide i q = p := by
  let _ := A.torusMulAction
  intro hEval p q
  rw [MulAction.orbitRel_apply, MulAction.mem_orbit_iff]
  constructor
  · rintro ⟨k, hk⟩
    obtain ⟨i, rfl⟩ := e.surjective k
    exact ⟨i, E.injective ((hEval i q).symm.trans hk)⟩
  · rintro ⟨i, hi⟩
    exact ⟨e i, (hEval i q).trans (congrArg E hi)⟩

/-- Both square normal forms give a disk quotient. -/
theorem fourRotationDihedralQuotient_topology
    (hLin : Injective A.linear) (g s : G)
    (hg : 0 < LinearMap.det (A.linear g).toLinearMap)
    (hOrder : orderOf (A.linear g) = 4)
    (hs : LinearMap.det (A.linear s).toLinearMap < 0)
    (hGen : ∀ k : G, 0 < LinearMap.det (A.linear k).toLinearMap → k ∈ Subgroup.zpowers g) :
    letI := A.torusMulAction
    Nonempty (TorusOrbit G basis ≃ₜ closedBall (0 : ℂ) 1) := by
  let _ := A.torusMulAction
  obtain ⟨E, e, glide, hEval⟩ := A.exists_fourRotationDihedral_normalForms hLin g s hg hOrder hs hGen
  let P := UnitAddCircle × UnitAddCircle
  have hF {α : Type} [TopologicalSpace α] [T2Space α]
      (F : P → α) (hCont : Continuous F) (hSurj : Surjective F)
      (hFib : ∀ p q : P, F p = F q ↔ ∃ i : SquareGlideIndex, squareDihedralMap glide i q = p) :
      TorusOrbit G basis ≃ₜ α :=
    quotientHomeomorphOfFibers (MulAction.orbitRel G (Torus basis)) (F ∘ E.symm)
      (hCont.comp E.symm.continuous) (hSurj.comp E.symm.surjective) (by
        intro x y
        obtain ⟨p, rfl⟩ := E.surjective x
        obtain ⟨q, rfl⟩ := E.surjective y
        change F (E.symm (E p)) = F (E.symm (E q)) ↔ _
        rw [E.symm_apply_apply, E.symm_apply_apply, hFib, A.fourRotationDihedral_orbitRel_iff E e glide hEval])
  cases glide
  · have hFib (p q : P) : squareDihedralFold p = squareDihedralFold q ↔
        ∃ i : SquareGlideIndex, squareDihedralMap false i q = p := by
      rw [squareDihedralFold_eq_iff, MulAction.orbitRel_apply, MulAction.mem_orbit_iff]
      constructor
      · rintro ⟨k, hk⟩
        obtain ⟨i, rfl⟩ := squareMirrorIndex_bijective.surjective k
        exact ⟨i, hk⟩
      · rintro ⟨i, hi⟩
        exact ⟨squareMirrorIndex i, hi⟩
    exact ⟨(hF squareDihedralFold continuous_squareDihedralFold squareDihedralFold_surjective hFib).trans
      (squareMirrorTriangleHomeomorphPeriodTriangle.trans periodTriangleHomeomorphDisk)⟩
  · exact ⟨hF squareGlideFold continuous_squareGlideFold squareGlideFold_surjective fun p q =>
      (squareGlideFold_eq_iff p q).trans (squareGlideRel_iff_exists_normalForm p q)⟩

/-- The untranslated square model has three corners with stabilizer sizes eight, eight and four. -/
theorem fourRotationDihedral_mirror_stabilizer_cards
    (E : UnitAddCircle × UnitAddCircle ≃ₜ Torus basis) (e : SquareGlideIndex ≃ G) :
    letI := A.torusMulAction
    (∀ i p, e i • E p = E (squareDihedralMap false i p)) →
    Nat.card (MulAction.stabilizer G (E squareZeroCorner)) = 8 ∧
    Nat.card (MulAction.stabilizer G (E squareHalfCorner)) = 8 ∧
    Nat.card (MulAction.stabilizer G (E squareMixedCorner)) = 4 := by
  let _ := A.torusMulAction
  intro hEval
  let iToSquare := Equiv.ofBijective squareMirrorIndex squareMirrorIndex_bijective
  have hCard (p : UnitAddCircle × UnitAddCircle) :
      Nat.card (MulAction.stabilizer SquareDihedralGroup p) = Nat.card (MulAction.stabilizer G (E p)) := by
    let iso := iToSquare.symm.trans e
    apply Nat.card_congr (iso.subtypeEquiv ?_)
    intro k
    obtain ⟨i, rfl⟩ := iToSquare.surjective k
    change iToSquare i ∈ MulAction.stabilizer SquareDihedralGroup p ↔
      e (iToSquare.symm (iToSquare i)) ∈ MulAction.stabilizer G (E p)
    rw [iToSquare.symm_apply_apply, MulAction.mem_stabilizer_iff,
      MulAction.mem_stabilizer_iff, hEval i p, E.injective.eq_iff]
    rfl
  exact ⟨(hCard _).symm.trans natCard_square_stabilizer_zeroCorner,
    (hCard _).symm.trans natCard_square_stabilizer_halfCorner,
    (hCard _).symm.trans natCard_square_stabilizer_mixedCorner⟩

/-- In the square glide model, the cone and the corner each have stabilizer size four. -/
theorem fourRotationDihedral_glide_stabilizer_cards
    (E : UnitAddCircle × UnitAddCircle ≃ₜ Torus basis) (e : SquareGlideIndex ≃ G) :
    letI := A.torusMulAction
    (∀ i p, e i • E p = E (squareDihedralMap true i p)) →
    Nat.card (MulAction.stabilizer G (E squareGlideCone)) = 4 ∧
    Nat.card (MulAction.stabilizer G (E squareGlideCorner)) = 4 := by
  let _ := A.torusMulAction
  intro hEval
  classical
  have hCard (p : UnitAddCircle × UnitAddCircle) :
      Nat.card (MulAction.stabilizer G (E p)) = (squareGlideStabilizerIndices p).card := by
    let iso : (squareGlideStabilizerIndices p : Type) ≃ MulAction.stabilizer G (E p) :=
      e.subtypeEquiv (fun i => by
        simp [squareGlideStabilizerIndices, MulAction.mem_stabilizer_iff, hEval i p,
          E.injective.eq_iff, squareDihedralMap])
    exact (Nat.card_congr iso).symm.trans (Nat.card_eq_finsetCard _)
  exact ⟨(hCard _).trans card_squareGlideStabilizerIndices_cone,
    (hCard _).trans card_squareGlideStabilizerIndices_corner⟩

/-- The square disk conclusion survives translation reduction. -/
theorem fourRotationPointGroupDihedralQuotient_topology [Finite G] {b : LatticeBasis}
    (hb : lattice b = translationPreimage basis A.translationSubgroup)
    (g s : A.linear.range)
    (hg : 0 < LinearMap.det g.val.toLinearMap) (hOrder : orderOf g.val = 4)
    (hs : LinearMap.det s.val.toLinearMap < 0)
    (hGen : ∀ k : A.linear.range,
      0 < LinearMap.det k.val.toLinearMap → k ∈ Subgroup.zpowers g) :
    letI := A.torusMulAction
    Nonempty (TorusOrbit G basis ≃ₜ closedBall (0 : ℂ) 1) := by
  let _ := A.torusMulAction
  let B := A.pointGroupAction hb
  obtain ⟨D⟩ := B.fourRotationDihedralQuotient_topology Subtype.val_injective g s hg hOrder hs hGen
  exact ⟨(A.translationReducedOrbitHomeomorph hb).trans D⟩

end AffineTorusAction
end MinMax.FlatTorus
