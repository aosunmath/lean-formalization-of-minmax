import MinMax.FlatTorus.FlatOrbifoldOtherNormalForms

/-! # Distinguishing the triangular and square reversing normal forms -/

namespace MinMax.FlatTorus.AffineTorusAction

open Set

variable {G : Type*} [Group G] {basis : LatticeBasis} (A : AffineTorusAction G basis)

/-- The two triangular models differ in the number of points fixed by the whole group. -/
theorem not_both_p31m_p3m1 {r s r' s' : G}
    (hSwap : A.IsOtherReversingAffineNormalForm r s .p31m) :
    ¬ A.IsOtherReversingAffineNormalForm r' s' .p3m1 := by
  let _ := A.torusMulAction
  rintro ⟨E', e', _, _, hEval'⟩
  obtain ⟨E, e, _, _, hEval⟩ := hSwap
  have hOnly (x : Torus basis) (hx : ∀ g : G, g • x = x) : x = E triangularZeroThird := by
    obtain ⟨p, rfl⟩ := E.surjective x
    have hRot := E.injective ((hEval (1, false) p).symm.trans (hx (e (1, false))))
    have hRot' : thirdTurnCirclePair p = p := by
      change (if (1 : Fin 3) = 0 then p else if (1 : Fin 3) = 1 then thirdTurnCirclePair p
        else thirdTurnCirclePair (thirdTurnCirclePair p)) = p at hRot
      simpa using hRot
    rcases (thirdTurnCirclePair_fixed_iff p).mp hRot' with rfl | rfl | rfl
    · rfl
    · obtain ⟨i, hi⟩ := (triangularSwapDihedralRel_iff_exists_normalForm _ _).mp
        triangularSwap_third_order_orbits.2.2
      have he := E.injective ((hEval i _).symm.trans (hx (e i)))
      rw [hi] at he
      exact (triangularNegativeSwap_third_order_orbits.2.2.2.2.2 (Or.inl (Or.inl he.symm))).elim
    · have hRel : TriangularSwapDihedralRel triangularFirstThird triangularSecondThird :=
        triangularSwapDihedralSetoid.symm triangularSwap_third_order_orbits.2.2
      obtain ⟨i, hi⟩ := (triangularSwapDihedralRel_iff_exists_normalForm _ _).mp hRel
      have he := E.injective ((hEval i _).symm.trans (hx (e i)))
      rw [hi] at he
      exact (triangularNegativeSwap_third_order_orbits.2.2.2.2.2 (Or.inl (Or.inl he))).elim
  have hFixed (p : UnitAddCircle × UnitAddCircle)
      (hSingle : ∀ q, TriangularNegativeSwapDihedralRel q p ↔ q = p) (g : G) : g • E' p = E' p := by
    obtain ⟨i, rfl⟩ := e'.surjective g
    exact (hEval' i p).trans (congrArg E' ((hSingle _).mp
      ((triangularNegativeSwapDihedralRel_iff_exists_normalForm _ _).mpr ⟨i, rfl⟩)))
  have h₁ := hOnly _ (hFixed triangularFirstThird triangularNegativeSwap_orbitRel_firstThird_iff)
  have h₂ := hOnly _ (hFixed triangularSecondThird triangularNegativeSwap_orbitRel_secondThird_iff)
  exact triangularNegativeSwap_third_order_orbits.2.2.2.2.2
    (Or.inl (Or.inl (E'.injective (h₁.trans h₂.symm))))

/-- The square mirror model has a point fixed by the entire group. The square glide
model has a group element with an empty fixed locus. -/
theorem not_both_p4m_p4g {r s r' s' : G}
    (hMirror : A.IsOtherReversingAffineNormalForm r s .p4m) :
    ¬ A.IsOtherReversingAffineNormalForm r' s' .p4g := by
  let _ := A.torusMulAction
  rintro ⟨E', e', _, _, hEval'⟩
  obtain ⟨E, e, _, _, hEval⟩ := hMirror
  let _ : Finite G := Finite.of_equiv SquareGlideIndex e
  have hG : Nat.card G = 8 := by
    rw [← Nat.card_congr e, Nat.card_eq_fintype_card]
    decide
  let x := E squareZeroCorner
  have hx : Nat.card (MulAction.stabilizer G x) = 8 :=
    (A.fourRotationDihedral_mirror_stabilizer_cards E e hEval).1
  have hTop := Subgroup.eq_top_of_card_eq (MulAction.stabilizer G x) (hx.trans hG.symm)
  have hFixed (g : G) : g • x = x := by
    apply MulAction.mem_stabilizer_iff.mp
    rw [hTop]
    trivial
  obtain ⟨p, hp⟩ := E'.surjective x
  have he := hFixed (e' (0, true))
  rw [← hp, hEval'] at he
  have hShift : p.1 + unitCircleHalf = p.1 := by
    have h := congrArg Prod.fst (E'.injective he)
    simpa [squareDihedralMap, squareGlideMap, squareQuarterTurnNormalForm, doubleGlideCirclePair, unitCircleHalf] using h
  have hNo := halfShiftProduct_ne_self (fun q : UnitAddCircle => q) (p.1, p.2)
  apply hNo
  exact Prod.ext hShift rfl

end MinMax.FlatTorus.AffineTorusAction
