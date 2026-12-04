import MinMax.FlatTorus.HalfTurnAffineQuotients
import MinMax.FlatTorus.QuotientConePoints

/-!
# Stabilizers in the rectangular half-turn normal forms

The coordinate changes used to identify the four rectangular half-turn orbit
quotients also identify their point stabilizers with those of the explicit
double-reflection, reflection--glide, and double-glide models.
-/

namespace MinMax.FlatTorus

open Function

noncomputable section

namespace AffineTorusAction

variable {G : Type*} [Group G] {basis : LatticeBasis}
  (A : AffineTorusAction G basis)

private def fourElementLabel (r s : G) (i : Bool × Bool) : G :=
  if i.1 then (if i.2 then r else r * s) else (if i.2 then s else 1)

private theorem fourElementLabel_bijective (r s : G)
    (hr : 0 < LinearMap.det (A.linear r).toLinearMap)
    (hrNe : A.linear r ≠ 1)
    (hs : LinearMap.det (A.linear s).toLinearMap < 0)
    (hGroup : ∀ g : G, g = 1 ∨ g = r ∨ g = s ∨ g = r * s) :
    Bijective (fourElementLabel r s) := by
  let d := determinantHom.comp A.linear
  have hdR : d r = 1 :=
    (det_isometry_eq_one_or_neg_one (A.linear r)).resolve_right (by linarith)
  have hdS : d s = -1 :=
    (det_isometry_eq_one_or_neg_one (A.linear s)).resolve_left (by linarith)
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
  constructor
  · rintro ⟨a, b⟩ ⟨c, e⟩ h
    cases a <;> cases b <;> cases c <;> cases e <;>
      simp [fourElementLabel, hR1, hS1, hRS1, hRS, hRrs, hSrs,
        Ne.symm hR1, Ne.symm hS1, Ne.symm hRS1, Ne.symm hRS,
        Ne.symm hRrs, Ne.symm hSrs] at h ⊢
  · intro g
    rcases hGroup g with rfl | rfl | rfl | rfl
    · exact ⟨(false, false), rfl⟩
    · exact ⟨(true, true), rfl⟩
    · exact ⟨(false, true), rfl⟩
    · exact ⟨(true, false), rfl⟩

private def rectangularReflectionLabelEquiv :
    RectangularReflectionGroup ≃ Bool × Bool where
  toFun g := (g.first, g.second)
  invFun g := ⟨g.1, g.2⟩
  left_inv := by rintro ⟨a, b⟩; rfl
  right_inv := by rintro ⟨a, b⟩; rfl

private def rectangularDoubleGlideLabelEquiv :
    RectangularDoubleGlideGroup ≃ Bool × Bool where
  toFun g := (g.second, g.first)
  invFun g := ⟨g.2, g.1⟩
  left_inv := by rintro ⟨a, b⟩; rfl
  right_inv := by rintro ⟨a, b⟩; rfl

private def reflectionGlideLabelEquiv : ReflectionGlideGroup ≃ Bool × Bool where
  toFun g := (g.first, g.second)
  invFun g := ⟨g.1, g.2⟩
  left_inv := by rintro ⟨a, b⟩; rfl
  right_inv := by rintro ⟨a, b⟩; rfl

private theorem stabilizer_card_eq_of_equivariantEquiv
    {H X Y : Type*} [Group H] [MulAction H X] [MulAction G Y]
    (e : H ≃ G) (E : X ≃ Y)
    (hEval : ∀ i p, e i • E p = E (i • p)) (p : X) :
    Nat.card (MulAction.stabilizer G (E p)) =
      Nat.card (MulAction.stabilizer H p) := by
  let iso : MulAction.stabilizer H p ≃ MulAction.stabilizer G (E p) :=
    e.subtypeEquiv (fun i => by
      rw [MulAction.mem_stabilizer_iff, MulAction.mem_stabilizer_iff,
        hEval i, E.injective.eq_iff])
  exact (Nat.card_congr iso).symm

/-- Recenter the first circle coordinate by a quarter period, as in the mixed
half-shift quotient conjugacy. -/
def firstShiftStabilizerCoordinates
    (E : (UnitAddCircle × UnitAddCircle) ≃ₜ Torus basis) :
    (UnitAddCircle × UnitAddCircle) ≃ₜ Torus basis :=
  (Homeomorph.addLeft (((1 / 4 : ℝ) : UnitAddCircle), 0)).trans E

/-- Swap the two circles and then apply the quarter-period recentering used for
the second mixed half-shift. -/
def secondShiftStabilizerCoordinates
    (E : (UnitAddCircle × UnitAddCircle) ≃ₜ Torus basis) :
    (UnitAddCircle × UnitAddCircle) ≃ₜ Torus basis :=
  firstShiftStabilizerCoordinates
    ((Homeomorph.prodComm UnitAddCircle UnitAddCircle).trans E)

private theorem reflectionGlide_stabilizer_card_of_coordinates (r s : G)
    (hr : 0 < LinearMap.det (A.linear r).toLinearMap)
    (hrNe : A.linear r ≠ 1)
    (hs : LinearMap.det (A.linear s).toLinearMap < 0)
    (hGroup : ∀ g : G, g = 1 ∨ g = r ∨ g = s ∨ g = r * s)
    (E : (UnitAddCircle × UnitAddCircle) ≃ₜ Torus basis) :
    letI := A.torusMulAction
    (∀ p, r • E p = E (-p.1 + unitCircleHalf, -p.2)) →
    (∀ p, s • E p = E (p.1 + unitCircleHalf, -p.2)) →
    ∀ p, Nat.card (MulAction.stabilizer G (E p)) =
      Nat.card (MulAction.stabilizer ReflectionGlideGroup p) := by
  let _ := A.torusMulAction
  intro hR hS p
  have hNegHalf : -unitCircleHalf = unitCircleHalf :=
    neg_eq_iff_add_eq_zero.mpr unitAddCircle_half_add_half
  have hRS (q : UnitAddCircle × UnitAddCircle) :
      (r * s) • E q = E (-q.1, q.2) := by
    rw [mul_smul, hS, hR]
    apply congrArg E
    apply Prod.ext
    · change -(q.1 + unitCircleHalf) + unitCircleHalf = -q.1
      rw [neg_add, hNegHalf, add_assoc, unitAddCircle_half_add_half, add_zero]
    · simp
  let e : ReflectionGlideGroup ≃ G :=
    reflectionGlideLabelEquiv.trans
      (Equiv.ofBijective (fourElementLabel r s)
        (A.fourElementLabel_bijective r s hr hrNe hs hGroup))
  have hEval (i : ReflectionGlideGroup) (q : UnitAddCircle × UnitAddCircle) :
      e i • E q = E (i • q) := by
    rcases i with ⟨a, b⟩
    cases a <;> cases b
    · change (1 : G) • E q = E ((1 : ReflectionGlideGroup) • q)
      rw [one_smul, one_smul]
    · change s • E q = E (reflectionGlideSecond • q)
      rw [hS, reflectionGlideSecond_smul]
    · change (r * s) • E q = E (reflectionGlideFirst • q)
      rw [hRS, reflectionGlideFirst_smul]
    · change r • E q = E (reflectionGlideProduct • q)
      rw [hR, reflectionGlideProduct_smul]
  exact stabilizer_card_eq_of_equivariantEquiv e E.toEquiv hEval p

/-- In the no-shift normal form, affine point stabilizers have the same
cardinality as those in the rectangular double-reflection model. -/
theorem rectangularDoubleReflection_stabilizer_card_of_normalForm (r s : G)
    (hr : 0 < LinearMap.det (A.linear r).toLinearMap)
    (hrNe : A.linear r ≠ 1)
    (hs : LinearMap.det (A.linear s).toLinearMap < 0)
    (hGroup : ∀ g : G, g = 1 ∨ g = r ∨ g = s ∨ g = r * s)
    (E : (UnitAddCircle × UnitAddCircle) ≃ₜ Torus basis) :
    letI := A.torusMulAction
    (∀ p, r • E p = E (-p)) →
    (∀ p, s • E p = E (p.1, -p.2)) →
    ∀ p, Nat.card (MulAction.stabilizer G (E p)) =
      Nat.card (MulAction.stabilizer RectangularReflectionGroup p) := by
  let _ := A.torusMulAction
  intro hR hS p
  have hRS (q : UnitAddCircle × UnitAddCircle) :
      (r * s) • E q = E (-q.1, q.2) := by
    rw [mul_smul, hS, hR]
    apply congrArg E
    apply Prod.ext <;> simp
  let e : RectangularReflectionGroup ≃ G :=
    rectangularReflectionLabelEquiv.trans
      (Equiv.ofBijective (fourElementLabel r s)
        (A.fourElementLabel_bijective r s hr hrNe hs hGroup))
  have hEval (i : RectangularReflectionGroup) (q : UnitAddCircle × UnitAddCircle) :
      e i • E q = E (i • q) := by
    rcases i with ⟨a, b⟩
    cases a <;> cases b
    · change (1 : G) • E q = E ((1 : RectangularReflectionGroup) • q)
      rw [one_smul, one_smul]
    · exact hS q
    · exact hRS q
    · exact hR q
  exact stabilizer_card_eq_of_equivariantEquiv e E.toEquiv hEval p

/-- In the diagonal half-shift normal form, affine point stabilizers have the
same cardinality as those in the rectangular double-glide model. -/
theorem rectangularDoubleGlide_stabilizer_card_of_normalForm (r s : G)
    (hr : 0 < LinearMap.det (A.linear r).toLinearMap)
    (hrNe : A.linear r ≠ 1)
    (hs : LinearMap.det (A.linear s).toLinearMap < 0)
    (hGroup : ∀ g : G, g = 1 ∨ g = r ∨ g = s ∨ g = r * s)
    (E : (UnitAddCircle × UnitAddCircle) ≃ₜ Torus basis) :
    letI := A.torusMulAction
    (∀ p, r • E p = E (-p)) →
    (∀ p, s • E p =
      E (p.1 + unitCircleHalf, -p.2 + unitCircleHalf)) →
    ∀ p, Nat.card (MulAction.stabilizer G (E p)) =
      Nat.card (MulAction.stabilizer RectangularDoubleGlideGroup p) := by
  let _ := A.torusMulAction
  intro hR hS p
  have hHalfNeg : -unitCircleHalf = unitCircleHalf :=
    neg_eq_iff_add_eq_zero.mpr unitAddCircle_half_add_half
  have hRS (q : UnitAddCircle × UnitAddCircle) :
      (r * s) • E q = E (-q.1 + unitCircleHalf, q.2 + unitCircleHalf) := by
    rw [mul_smul, hS, hR]
    apply congrArg E
    apply Prod.ext
    · change -(q.1 + unitCircleHalf) = -q.1 + unitCircleHalf
      rw [neg_add, hHalfNeg]
    · change -(-q.2 + unitCircleHalf) = q.2 + unitCircleHalf
      rw [neg_add, neg_neg, hHalfNeg]
  let e : RectangularDoubleGlideGroup ≃ G :=
    rectangularDoubleGlideLabelEquiv.trans
      (Equiv.ofBijective (fourElementLabel r s)
        (A.fourElementLabel_bijective r s hr hrNe hs hGroup))
  have hEval (i : RectangularDoubleGlideGroup)
      (q : UnitAddCircle × UnitAddCircle) : e i • E q = E (i • q) := by
    rcases i with ⟨a, b⟩
    cases a <;> cases b
    · change (1 : G) • E q = E ((1 : RectangularDoubleGlideGroup) • q)
      rw [one_smul, one_smul]
    · change (r * s) • E q = E (rectangularDoubleGlideSecond • q)
      rw [hRS, rectangularDoubleGlideSecond_smul]
      apply congrArg E
      change (-q.1 + unitCircleHalf, q.2 + unitCircleHalf) =
        (-(q.1 + unitCircleHalf), -(-q.2 + unitCircleHalf))
      rw [neg_add, neg_add, hHalfNeg, neg_neg]
    · change s • E q = E (rectangularDoubleGlideFirst • q)
      rw [hS, rectangularDoubleGlideFirst_smul]
      rfl
    · change r • E q = E (rectangularDoubleGlideProduct • q)
      rw [hR, rectangularDoubleGlide_product_smul]
  exact stabilizer_card_eq_of_equivariantEquiv e E.toEquiv hEval p

/-- After the quarter-period recentering, stabilizers in the first mixed
half-shift normal form agree with those of the reflection--glide model. -/
theorem reflectionGlide_stabilizer_card_of_firstShiftNormalForm (r s : G)
    (hr : 0 < LinearMap.det (A.linear r).toLinearMap)
    (hrNe : A.linear r ≠ 1)
    (hs : LinearMap.det (A.linear s).toLinearMap < 0)
    (hGroup : ∀ g : G, g = 1 ∨ g = r ∨ g = s ∨ g = r * s)
    (E : (UnitAddCircle × UnitAddCircle) ≃ₜ Torus basis) :
    letI := A.torusMulAction
    (∀ p, r • E p = E (-p)) →
    (∀ p, s • E p = E (p.1 + unitCircleHalf, -p.2)) →
    ∀ p, Nat.card
        (MulAction.stabilizer G (firstShiftStabilizerCoordinates E p)) =
      Nat.card (MulAction.stabilizer ReflectionGlideGroup p) := by
  let _ := A.torusMulAction
  intro hR hS
  let q : UnitAddCircle := ((1 / 4 : ℝ) : UnitAddCircle)
  let Q : UnitAddCircle × UnitAddCircle := (q, 0)
  have hQQ : q + q = unitCircleHalf := by
    dsimp [q, unitCircleHalf]
    rw [← AddCircle.coe_add]
    norm_num
  have hHalfHalf : unitCircleHalf + unitCircleHalf = 0 :=
    unitAddCircle_half_add_half
  have hNegHalf : -unitCircleHalf = unitCircleHalf :=
    neg_eq_iff_add_eq_zero.mpr hHalfHalf
  have hHalfQuarter : unitCircleHalf + q = -q := by
    apply eq_neg_iff_add_eq_zero.mpr
    rw [add_assoc, hQQ, hHalfHalf]
  have hNegQuarter : -q = q + unitCircleHalf := by
    rw [← hHalfQuarter, add_comm]
  let E' := firstShiftStabilizerCoordinates E
  have hE' (p : UnitAddCircle × UnitAddCircle) : E' p = E (Q + p) := rfl
  have hS' (p : UnitAddCircle × UnitAddCircle) :
      s • E' p = E' (p.1 + unitCircleHalf, -p.2) := by
    rw [hE', hE', hS]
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
  exact A.reflectionGlide_stabilizer_card_of_coordinates r s hr hrNe hs hGroup
    E' hR' hS'

/-- Swapping the circles and applying the same quarter-period recentering
transfers stabilizers in the second mixed half-shift normal form to the
reflection--glide model. -/
theorem reflectionGlide_stabilizer_card_of_secondShiftNormalForm (r s : G)
    (hr : 0 < LinearMap.det (A.linear r).toLinearMap)
    (hrNe : A.linear r ≠ 1)
    (hs : LinearMap.det (A.linear s).toLinearMap < 0)
    (hGroup : ∀ g : G, g = 1 ∨ g = r ∨ g = s ∨ g = r * s)
    (hrr : r * r = 1)
    (E : (UnitAddCircle × UnitAddCircle) ≃ₜ Torus basis) :
    letI := A.torusMulAction
    (∀ p, r • E p = E (-p)) →
    (∀ p, s • E p = E (p.1, -p.2 + unitCircleHalf)) →
    ∀ p, Nat.card
        (MulAction.stabilizer G (secondShiftStabilizerCoordinates E p)) =
      Nat.card (MulAction.stabilizer ReflectionGlideGroup p) := by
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
  have hGroup' (g : G) :
      g = 1 ∨ g = r ∨ g = r * s ∨ g = r * (r * s) := by
    rcases hGroup g with rfl | rfl | rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr (Or.inr (by rw [← mul_assoc, hrr, one_mul])))
    · exact Or.inr (Or.inr (Or.inl rfl))
  let d := determinantHom.comp A.linear
  have hdR : d r = 1 :=
    (det_isometry_eq_one_or_neg_one (A.linear r)).resolve_right (by linarith)
  have hdS : d s = -1 :=
    (det_isometry_eq_one_or_neg_one (A.linear s)).resolve_left (by linarith)
  have hRSdet : LinearMap.det (A.linear (r * s)).toLinearMap < 0 := by
    change d (r * s) < 0
    rw [map_mul, hdR, hdS]
    norm_num
  have h := A.reflectionGlide_stabilizer_card_of_firstShiftNormalForm
    r (r * s) hr hrNe hRSdet hGroup' E₀ hR₀ hRS₀
  simpa only [secondShiftStabilizerCoordinates] using h

/-- The reversing fixed-point equations in rectangular coordinates determine
the actual mirror locus of the affine quotient. -/
theorem rectangularHalfTurn_mem_quotientMirrorLocus_iff (r s : G)
    (hr : 0 < LinearMap.det (A.linear r).toLinearMap)
    (hs : LinearMap.det (A.linear s).toLinearMap < 0)
    (hGroup : ∀ g : G, g = 1 ∨ g = r ∨ g = s ∨ g = r * s)
    (E : (UnitAddCircle × UnitAddCircle) ≃ₜ Torus basis) (t : UnitAddCircle × UnitAddCircle) :
    letI := A.torusMulAction
    (∀ p, r • E p = E (-p)) → (∀ p, s • E p = E (rectangularReversingMap t p)) →
    ∀ p, torusOrbitProjection G basis (E p) ∈ A.quotientMirrorLocus ↔
      rectangularReversingMap t p = p ∨ -(rectangularReversingMap t p) = p := by
  let _ := A.torusMulAction
  intro hR hS p
  let d := determinantHom.comp A.linear
  have hRS : (r * s) • E p = E (-(rectangularReversingMap t p)) := by rw [mul_smul, hS, hR]
  have hDetRS : LinearMap.det (A.linear (r * s)).toLinearMap < 0 := by
    change d (r * s) < 0
    rw [map_mul]
    exact mul_neg_of_pos_of_neg hr hs
  change E p ∈ (torusOrbitProjection G basis) ⁻¹' (torusOrbitProjection G basis '' A.reversingFixedPoints) ↔ _
  rw [A.preimage_image_reversingFixedPoints]
  constructor
  · rintro ⟨g, hg, hp⟩
    rcases hGroup g with rfl | rfl | rfl | rfl
    · have hg' : d 1 < 0 := hg
      rw [map_one] at hg'
      linarith
    · exact (hr.not_gt hg).elim
    · exact Or.inl (E.injective ((hS p).symm.trans hp))
    · exact Or.inr (E.injective (hRS.symm.trans hp))
  · rintro (h | h)
    · exact ⟨s, hs, (hS p).trans (congrArg E h)⟩
    · exact ⟨r * s, hDetRS, hRS.trans (congrArg E h)⟩

/-- A fixed point of the half turn gives an interior cone exactly when
neither reversing element fixes that point. -/
theorem rectangularHalfTurn_mem_quotientConeLocus_iff [Finite G] (r s : G)
    (hr : 0 < LinearMap.det (A.linear r).toLinearMap) (hrNe : A.linear r ≠ 1)
    (hs : LinearMap.det (A.linear s).toLinearMap < 0)
    (hGroup : ∀ g : G, g = 1 ∨ g = r ∨ g = s ∨ g = r * s)
    (E : (UnitAddCircle × UnitAddCircle) ≃ₜ Torus basis) (t : UnitAddCircle × UnitAddCircle) :
    letI := A.torusMulAction
    (∀ p, r • E p = E (-p)) → (∀ p, s • E p = E (rectangularReversingMap t p)) →
    ∀ p, torusOrbitProjection G basis (E p) ∈ A.quotientConeLocus ↔
      -p = p ∧ rectangularReversingMap t p ≠ p ∧ -(rectangularReversingMap t p) ≠ p := by
  let _ := A.torusMulAction
  intro hR hS p
  have hRS : (r * s) • E p = E (-(rectangularReversingMap t p)) := by rw [mul_smul, hS, hR]
  have hMirror := A.rectangularHalfTurn_mem_quotientMirrorLocus_iff r s hr hs hGroup E t hR hS p
  have hReg : torusOrbitProjection G basis (E p) ∈ A.regularOrbitLocus ↔
      MulAction.stabilizer G (E p) = ⊥ :=
    ⟨A.stabilizer_eq_bot_of_projection_mem_regularOrbitLocus (E p),
      fun h => Set.mem_image_of_mem (torusOrbitProjection G basis) h⟩
  change (torusOrbitProjection G basis (E p) ∉ A.regularOrbitLocus ∧
    torusOrbitProjection G basis (E p) ∉ A.quotientMirrorLocus) ↔ _
  rw [hReg, hMirror, not_or]
  constructor
  · rintro ⟨hSing, hNo⟩
    refine ⟨?_, hNo⟩
    by_contra h
    apply hSing
    apply le_antisymm _ bot_le
    intro g hg
    rw [Subgroup.mem_bot]
    change g • E p = E p at hg
    rcases hGroup g with rfl | rfl | rfl | rfl
    · rfl
    · exact (h (E.injective ((hR p).symm.trans hg))).elim
    · exact (hNo.1 (E.injective ((hS p).symm.trans hg))).elim
    · exact (hNo.2 (E.injective (hRS.symm.trans hg))).elim
  · rintro ⟨hFix, hNo⟩
    refine ⟨?_, hNo⟩
    intro hStab
    have h : r ∈ MulAction.stabilizer G (E p) := (hR p).trans (congrArg E hFix)
    rw [hStab, Subgroup.mem_bot] at h
    exact hrNe (h ▸ map_one A.linear)

end AffineTorusAction

end

end MinMax.FlatTorus
