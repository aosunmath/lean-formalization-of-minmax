import MinMax.FlatTorus.FlatOrbifoldNormalForms

/-!
# The remaining reversing affine normal forms

This module classifies the translation-reduced reversing branches outside
rotation order two by exact equivariant period coordinates.  The resulting
witnesses retain the homeomorphism from the original affine quotient to the
reduced point-group quotient.
-/

namespace MinMax.FlatTorus

open Function Set
open scoped ComplexConjugate

noncomputable section

namespace AffineTorusAction

variable {G : Type*} [Group G] {basis : LatticeBasis}
  (A : AffineTorusAction G basis)

/-- An exact equivariant witness for a reversing affine normal form outside
the rotation-order-two branch. -/
def IsOtherReversingAffineNormalForm (r s : G) : FlatOrbifoldType → Prop
  | .pm =>
      let _ := A.torusMulAction
      ∃ E : UnitAddCircle × UnitAddCircle ≃ₜ Torus basis,
        ∀ p, s • E p = E (circleReflectionWithShift 0 p)
  | .pg =>
      let _ := A.torusMulAction
      ∃ E : UnitAddCircle × UnitAddCircle ≃ₜ Torus basis,
        ∀ p, s • E p = E (circleReflectionWithShift unitCircleHalf p)
  | .cm =>
      let _ := A.torusMulAction
      ∃ F : UnitAddCircle × UnitAddCircle →+ Torus basis,
        Continuous F ∧ Surjective F ∧
        (∀ p, F p = 0 ↔ p = 0 ∨ p = (unitCircleHalf, unitCircleHalf)) ∧
        ∃ x : Torus basis, ∀ p, s • (x + F p) = x + F (p.1, -p.2)
  | .p31m =>
      let _ := A.torusMulAction
      ∃ (E : UnitAddCircle × UnitAddCircle ≃ₜ Torus basis)
        (e : TriangularDihedralIndex ≃ G),
        (∀ p, r • E p = E (triangularSwapDihedralMap (e.symm r) p)) ∧
        (∀ p, s • E p = E (triangularSwapDihedralMap (e.symm s) p)) ∧
        ∀ i p, e i • E p = E (triangularSwapDihedralMap i p)
  | .p3m1 =>
      let _ := A.torusMulAction
      ∃ (E : UnitAddCircle × UnitAddCircle ≃ₜ Torus basis)
        (e : TriangularDihedralIndex ≃ G),
        (∀ p, r • E p = E (triangularNegativeSwapDihedralMap (e.symm r) p)) ∧
        (∀ p, s • E p = E (triangularNegativeSwapDihedralMap (e.symm s) p)) ∧
        ∀ i p, e i • E p = E (triangularNegativeSwapDihedralMap i p)
  | .p4m =>
      let _ := A.torusMulAction
      ∃ (E : UnitAddCircle × UnitAddCircle ≃ₜ Torus basis)
        (e : SquareGlideIndex ≃ G),
        (∀ p, r • E p = E (squareDihedralMap false (e.symm r) p)) ∧
        (∀ p, s • E p = E (squareDihedralMap false (e.symm s) p)) ∧
        ∀ i p, e i • E p = E (squareDihedralMap false i p)
  | .p4g =>
      let _ := A.torusMulAction
      ∃ (E : UnitAddCircle × UnitAddCircle ≃ₜ Torus basis)
        (e : SquareGlideIndex ≃ G),
        (∀ p, r • E p = E (squareDihedralMap true (e.symm r) p)) ∧
        (∀ p, s • E p = E (squareDihedralMap true (e.symm s) p)) ∧
        ∀ i p, e i • E p = E (squareDihedralMap true i p)
  | .p6m =>
      let _ := A.torusMulAction
      ∃ (E : UnitAddCircle × UnitAddCircle ≃ₜ Torus basis)
        (e : HexagonalDihedralIndex ≃ G),
        (∀ p, r • E p = E (hexagonalDihedralMap (e.symm r) p)) ∧
        (∀ p, s • E p = E (hexagonalDihedralMap (e.symm s) p)) ∧
        ∀ i p, e i • E p = E (hexagonalDihedralMap i p)
  | _ => False

private theorem exists_centeredReflectionFixedPoint
    (s : G) (hGroup : ∀ k : G, k = 1 ∨ k = s)
    (c : Plane ≃ₗᵢ[ℝ] ℂ) (hc : ∀ p, c (A.linear s p) = conj (c p))
    {a b : ℝ} (hb : b ≠ 0) (hLat : IsCenteredRectangularLattice basis c a b) :
    letI := A.torusMulAction
    ∃ x : Plane, s • (x : Torus basis) = (x : Torus basis) := by
  let _ := A.torusMulAction
  have hss : s * s = 1 := by
    rcases hGroup (s * s) with h | h
    · exact h
    · have hs : s = 1 := mul_right_cancel (h.trans (one_mul s).symm)
      rw [hs, one_mul]
  let u := complexAxis c 1
  let v := complexAxis c Complex.I
  have hPeriod (t : ℝ) : u t ∈ lattice basis ↔ ∃ m : ℤ, t = (m : ℝ) * a := by
    rw [hLat, show c (u t) = t • (1 : ℂ) from complexAxis_coordinates c 1 t]
    have hRe : (t • (1 : ℂ)).re = t := by simp [Complex.real_smul]
    have hIm : (t • (1 : ℂ)).im = 0 := by simp [Complex.real_smul]
    rw [hRe, hIm]
    constructor
    · rintro ⟨eta, heta, m, n, hm, hn⟩
      have hn' := (mul_eq_zero.mp hn.symm).resolve_right hb
      rcases heta with rfl | rfl
      · exact ⟨m, by simpa only [add_zero] using hm⟩
      · have he : (2 : ℝ) * (n : ℝ) = -1 := by linarith
        have he' : (2 : ℤ) * n = -1 := by exact_mod_cast he
        omega
    · rintro ⟨m, hm⟩
      exact ⟨0, Or.inl rfl, m, 0, by simpa only [add_zero] using hm, by simp⟩
  obtain ⟨x, rho, hRho, hShift⟩ :=
    A.exists_rebased_affine_reflection_involution_of_periods s c hc a hPeriod hss
  rcases hRho with rfl | hRho
  · exact ⟨x, by simpa only [map_zero, add_zero] using hShift 0⟩
  · let y := v (-b / 4)
    have hReflect (t : ℝ) : A.linear s (v t) = -v t := by
      apply c.injective
      rw [hc, map_neg,
        show c (v t) = t • Complex.I from complexAxis_coordinates c Complex.I t]
      simp [Complex.real_smul]
    have hLinear : A.linear s y = -y := hReflect (-b / 4)
    have hY : -y - y = v (b / 2) := by
      change -v (-b / 4) - v (-b / 4) = v (b / 2)
      rw [← map_neg, ← map_sub]
      congr 1
      ring
    refine ⟨x + y, ?_⟩
    rw [hShift y, hRho]
    apply QuotientAddGroup.eq_iff_sub_mem.mpr
    change (x + A.linear s y + u (a / 2)) - (x + y) ∈ lattice basis
    rw [hLinear,
      show (x + -y + u (a / 2)) - (x + y) = u (a / 2) + (-y - y) by abel,
      hY]
    refine (hLat _).mpr ⟨1 / 2, Or.inr rfl, 0, 0, ?_, ?_⟩
    · rw [map_add, complexAxis_coordinates, complexAxis_coordinates]
      simpa [Complex.add_re] using (show a / 2 = 1 / 2 * a by ring)
    · rw [map_add, complexAxis_coordinates, complexAxis_coordinates]
      simpa [Complex.add_im] using (show b / 2 = 1 / 2 * b by ring)

/-- A two-element reversing action is exactly one of the rectangular mirror,
rectangular glide, or centered-reflection affine normal forms. -/
theorem exists_twoElementReversingAffineNormalForm
    (s : G) (hs : LinearMap.det (A.linear s).toLinearMap < 0)
    (hGroup : ∀ k : G, k = 1 ∨ k = s) :
    ∃ kind : FlatOrbifoldType,
      (kind = .pm ∨ kind = .pg ∨ kind = .cm) ∧
      A.IsOtherReversingAffineNormalForm 1 s kind := by
  let _ := A.torusMulAction
  have hss : s * s = 1 := by
    rcases hGroup (s * s) with h | h
    · exact h
    · have hsOne : s = 1 := mul_right_cancel (h.trans (one_mul s).symm)
      rw [hsOne, one_mul]
  obtain ⟨c, a, b, hc, ha, hb, hLat | hLat⟩ :=
    A.exists_rectangular_or_centered_reflection_periods s hs
  · have hPeriod (t : ℝ) : complexAxis c 1 t ∈ lattice basis ↔
        ∃ m : ℤ, t = (m : ℝ) * a := by
      rw [hLat, complexAxis_coordinates]
      have hRe : (t • (1 : ℂ)).re = t := by simp [Complex.real_smul]
      have hIm : (t • (1 : ℂ)).im = 0 := by simp [Complex.real_smul]
      rw [hRe, hIm]
      constructor
      · rintro ⟨m, _, hm, _⟩
        exact ⟨m, hm⟩
      · rintro ⟨m, hm⟩
        exact ⟨m, 0, hm, by simp⟩
    obtain ⟨x, rho, hRho, hShift⟩ :=
      A.exists_rebased_affine_reflection_involution_of_periods s c hc a hPeriod hss
    obtain ⟨e, he⟩ := exists_rectangularTorusCoordinates c ha hb hLat
    let u := complexAxis c 1
    let v := complexAxis c Complex.I
    let E := e.trans (Homeomorph.addLeft (x : Torus basis))
    have hE (q t : ℝ) : E ((q : UnitAddCircle), (t : UnitAddCircle)) =
        ((x + (u (q * a) + v (t * b)) : Plane) : Torus basis) := by
      change (x : Torus basis) + e ((q : UnitAddCircle), (t : UnitAddCircle)) = _
      rw [he, ← QuotientAddGroup.mk_add]
    have hU (t : ℝ) : A.linear s (u t) = u t := by
      apply c.injective
      rw [hc, show c (u t) = t • (1 : ℂ) from complexAxis_coordinates c 1 t]
      simp [Complex.real_smul]
    have hV (t : ℝ) : A.linear s (v t) = -v t := by
      apply c.injective
      rw [hc, map_neg,
        show c (v t) = t • Complex.I from complexAxis_coordinates c Complex.I t]
      simp [Complex.real_smul]
    have hAction (d : ℝ) (hd : rho = d * a) (p : UnitAddCircle × UnitAddCircle) :
        s • E p = E (circleReflectionWithShift (d : UnitAddCircle) p) := by
      rcases p with ⟨q, t⟩
      obtain ⟨q, rfl⟩ := QuotientAddGroup.mk_surjective q
      obtain ⟨t, rfl⟩ := QuotientAddGroup.mk_surjective t
      change s • E ((q : UnitAddCircle), (t : UnitAddCircle)) =
        E ((q : UnitAddCircle) + (d : UnitAddCircle), -(t : UnitAddCircle))
      rw [← AddCircle.coe_add, ← AddCircle.coe_neg, hE, hE, hShift, hd]
      apply congrArg (fun p : Plane => (p : Torus basis))
      change x + A.linear s (u (q * a) + v (t * b)) + u (d * a) =
        x + (u ((q + d) * a) + v ((-t) * b))
      simp only [add_mul, neg_mul, map_add, map_neg, hU, hV]
      abel
    rcases hRho with rfl | hRho
    · refine ⟨.pm, Or.inl rfl, E, ?_⟩
      intro p
      simpa using hAction 0 (by simp) p
    · refine ⟨.pg, Or.inr (Or.inl rfl), E, ?_⟩
      intro p
      simpa [unitCircleHalf] using hAction (1 / 2) (by rw [hRho]; ring) p
  · obtain ⟨F, hF, hSurj, hEval, hKer⟩ := exists_centeredTorusCoordinates c ha hb hLat
    obtain ⟨x, hx⟩ := A.exists_centeredReflectionFixedPoint s hGroup c hc hb hLat
    let u := complexAxis c 1
    let v := complexAxis c Complex.I
    have hU (t : ℝ) : A.linear s (u t) = u t := by
      apply c.injective
      rw [hc, show c (u t) = t • (1 : ℂ) from complexAxis_coordinates c 1 t]
      simp [Complex.real_smul]
    have hV (t : ℝ) : A.linear s (v t) = -v t := by
      apply c.injective
      rw [hc, map_neg,
        show c (v t) = t • Complex.I from complexAxis_coordinates c Complex.I t]
      simp [Complex.real_smul]
    have hShift (y : Plane) : s • ((x + y : Plane) : Torus basis) =
        ((x + A.linear s y : Plane) : Torus basis) := by
      change A.linearTorus s ((x + y : Plane) : Torus basis) + A.translation s = _
      change A.linearTorus s (x : Torus basis) + A.translation s = (x : Torus basis) at hx
      rw [QuotientAddGroup.mk_add, map_add,
        show A.linearTorus s (x : Torus basis) + A.linearTorus s (y : Torus basis) +
          A.translation s = (A.linearTorus s (x : Torus basis) + A.translation s) +
            A.linearTorus s (y : Torus basis) by abel,
        hx, linearTorus, mapTorus_coe, ← QuotientAddGroup.mk_add]
      rfl
    have hAction (p : UnitAddCircle × UnitAddCircle) :
        s • ((x : Torus basis) + F p) = (x : Torus basis) + F (p.1, -p.2) := by
      rcases p with ⟨q, t⟩
      obtain ⟨q, rfl⟩ := QuotientAddGroup.mk_surjective q
      obtain ⟨t, rfl⟩ := QuotientAddGroup.mk_surjective t
      change s • ((x : Torus basis) + F ((q : UnitAddCircle), (t : UnitAddCircle))) =
        (x : Torus basis) + F ((q : UnitAddCircle), -(t : UnitAddCircle))
      rw [hEval, ← AddCircle.coe_neg, hEval,
        ← QuotientAddGroup.mk_add, ← QuotientAddGroup.mk_add,
        hShift, map_add, hU, hV, neg_mul, map_neg]
    refine ⟨.cm, Or.inr (Or.inr rfl), F, hF, hSurj, ?_, (x : Torus basis), hAction⟩
    intro p
    simpa [unitCircleHalf] using hKer p

/-- Translation reduction preserves the original orbit quotient and puts a
reversing action with trivial rotation subgroup into the `pm`, `pg`, or `cm`
normal form. -/
theorem exists_rotationCardOneAffineNormalForm [Finite G] {b : LatticeBasis}
    (hb : lattice b = translationPreimage basis A.translationSubgroup)
    (s : A.linear.range) (hs : LinearMap.det s.val.toLinearMap < 0)
    (hCard : Nat.card (rotationSubgroup A.linear.range) = 1) :
    let B := A.pointGroupAction hb
    letI := A.torusMulAction
    letI := B.torusMulAction
    Nonempty (TorusOrbit G basis ≃ₜ TorusOrbit A.linear.range b) ∧
      ∃ kind : FlatOrbifoldType,
        (kind = .pm ∨ kind = .pg ∨ kind = .cm) ∧
        B.IsOtherReversingAffineNormalForm 1 s kind := by
  let B := A.pointGroupAction hb
  let _ := A.torusMulAction
  let _ := B.torusMulAction
  let H := A.linear.range
  let K := rotationSubgroup H
  have hK (x : Plane ≃ₗᵢ[ℝ] Plane) (hx : x ∈ K) : x = 1 :=
    congrArg Subtype.val ((Nat.card_eq_one_iff_unique.mp hCard).1.elim (⟨x, hx⟩ : K) 1)
  have hGroup (k : H) : k = 1 ∨ k = s := by
    have hk : k.val ∈ (H : Set (Plane ≃ₗᵢ[ℝ] Plane)) := k.property
    rw [pointGroup_eq_rotations_union_reflection_coset H s hs] at hk
    rcases hk with h | ⟨x, hx, he⟩
    · exact Or.inl (Subtype.ext (hK _ h))
    · have h := hK x hx
      change s.val * x = k.val at he
      rw [h, mul_one] at he
      exact Or.inr (Subtype.ext he.symm)
  exact ⟨⟨A.translationReducedOrbitHomeomorph hb⟩,
    B.exists_twoElementReversingAffineNormalForm s hs hGroup⟩

/-- The exact reversing normal-form predicate combines the order-two branch
with all other named reversing branches. -/
def IsReversingAffineNormalForm (r s : G) (kind : FlatOrbifoldType) : Prop :=
  A.IsRotationTwoAffineNormalForm r s kind ∨
    A.IsOtherReversingAffineNormalForm r s kind

/-- Translation reduction preserves the original orbit quotient and puts a
reversing action with three rotations into the `p31m` or `p3m1` normal form. -/
theorem exists_rotationCardThreeAffineNormalForm [Finite G] {b : LatticeBasis}
    (hb : lattice b = translationPreimage basis A.translationSubgroup)
    (s : A.linear.range) (hs : LinearMap.det s.val.toLinearMap < 0)
    (hCard : Nat.card (rotationSubgroup A.linear.range) = 3) :
    let B := A.pointGroupAction hb
    letI := A.torusMulAction
    letI := B.torusMulAction
    Nonempty (TorusOrbit G basis ≃ₜ TorusOrbit A.linear.range b) ∧
      ∃ r : A.linear.range,
        0 < LinearMap.det r.val.toLinearMap ∧ orderOf r.val = 3 ∧
        (∀ k : A.linear.range,
          0 < LinearMap.det k.val.toLinearMap → k ∈ Subgroup.zpowers r) ∧
        ∃ kind : FlatOrbifoldType,
          (kind = .p31m ∨ kind = .p3m1) ∧
            B.IsOtherReversingAffineNormalForm r s kind := by
  let B := A.pointGroupAction hb
  let _ := A.torusMulAction
  let _ := B.torusMulAction
  refine ⟨⟨A.translationReducedOrbitHomeomorph hb⟩, ?_⟩
  obtain ⟨r, hr, hOrder, hGen⟩ := A.exists_pointGroup_rotation_generator
  have hOrderThree : orderOf r.val = 3 := hOrder.trans hCard
  obtain ⟨E, e, negativeSwap, hEval⟩ :=
    B.exists_threeRotationDihedral_normalForms
      Subtype.val_injective r s hr hOrderThree hs hGen
  refine ⟨r, hr, hOrderThree, hGen, ?_⟩
  cases negativeSwap
  · refine ⟨.p31m, Or.inl rfl, E, e, ?_, ?_, by simpa using hEval⟩
    · intro p
      simpa using hEval (e.symm r) p
    · intro p
      simpa using hEval (e.symm s) p
  · refine ⟨.p3m1, Or.inr rfl, E, e, ?_, ?_, by simpa using hEval⟩
    · intro p
      simpa using hEval (e.symm r) p
    · intro p
      simpa using hEval (e.symm s) p

/-- Translation reduction preserves the original orbit quotient and puts a
reversing action with four rotations into the `p4m` or `p4g` normal form. -/
theorem exists_rotationCardFourAffineNormalForm [Finite G] {b : LatticeBasis}
    (hb : lattice b = translationPreimage basis A.translationSubgroup)
    (s : A.linear.range) (hs : LinearMap.det s.val.toLinearMap < 0)
    (hCard : Nat.card (rotationSubgroup A.linear.range) = 4) :
    let B := A.pointGroupAction hb
    letI := A.torusMulAction
    letI := B.torusMulAction
    Nonempty (TorusOrbit G basis ≃ₜ TorusOrbit A.linear.range b) ∧
      ∃ r : A.linear.range,
        0 < LinearMap.det r.val.toLinearMap ∧ orderOf r.val = 4 ∧
        (∀ k : A.linear.range,
          0 < LinearMap.det k.val.toLinearMap → k ∈ Subgroup.zpowers r) ∧
        ∃ kind : FlatOrbifoldType,
          (kind = .p4m ∨ kind = .p4g) ∧
            B.IsOtherReversingAffineNormalForm r s kind := by
  let B := A.pointGroupAction hb
  let _ := A.torusMulAction
  let _ := B.torusMulAction
  refine ⟨⟨A.translationReducedOrbitHomeomorph hb⟩, ?_⟩
  obtain ⟨r, hr, hOrder, hGen⟩ := A.exists_pointGroup_rotation_generator
  have hOrderFour : orderOf r.val = 4 := hOrder.trans hCard
  obtain ⟨E, e, glide, hEval⟩ :=
    B.exists_fourRotationDihedral_normalForms
      Subtype.val_injective r s hr hOrderFour hs hGen
  refine ⟨r, hr, hOrderFour, hGen, ?_⟩
  cases glide
  · refine ⟨.p4m, Or.inl rfl, E, e, ?_, ?_, by simpa using hEval⟩
    · intro p
      simpa using hEval (e.symm r) p
    · intro p
      simpa using hEval (e.symm s) p
  · refine ⟨.p4g, Or.inr rfl, E, e, ?_, ?_, by simpa using hEval⟩
    · intro p
      simpa using hEval (e.symm r) p
    · intro p
      simpa using hEval (e.symm s) p

/-- Translation reduction preserves the original orbit quotient and puts a
reversing action with six rotations into the `p6m` normal form. -/
theorem exists_rotationCardSixAffineNormalForm [Finite G] {b : LatticeBasis}
    (hb : lattice b = translationPreimage basis A.translationSubgroup)
    (s : A.linear.range) (hs : LinearMap.det s.val.toLinearMap < 0)
    (hCard : Nat.card (rotationSubgroup A.linear.range) = 6) :
    let B := A.pointGroupAction hb
    letI := A.torusMulAction
    letI := B.torusMulAction
    Nonempty (TorusOrbit G basis ≃ₜ TorusOrbit A.linear.range b) ∧
      ∃ r : A.linear.range,
        0 < LinearMap.det r.val.toLinearMap ∧ orderOf r.val = 6 ∧
        (∀ k : A.linear.range,
          0 < LinearMap.det k.val.toLinearMap → k ∈ Subgroup.zpowers r) ∧
        ∃ kind : FlatOrbifoldType,
          kind = .p6m ∧ B.IsOtherReversingAffineNormalForm r s kind := by
  let B := A.pointGroupAction hb
  let _ := A.torusMulAction
  let _ := B.torusMulAction
  refine ⟨⟨A.translationReducedOrbitHomeomorph hb⟩, ?_⟩
  obtain ⟨r, hr, hOrder, hGen⟩ := A.exists_pointGroup_rotation_generator
  have hOrderSix : orderOf r.val = 6 := hOrder.trans hCard
  obtain ⟨E, e, hEval⟩ :=
    B.exists_sixRotationDihedral_normalForms
      Subtype.val_injective r s hr hOrderSix hs hGen
  refine ⟨r, hr, hOrderSix, hGen, .p6m, rfl, E, e, ?_, ?_, hEval⟩
  · intro p
    simpa using hEval (e.symm r) p
  · intro p
    simpa using hEval (e.symm s) p

/-- The three higher reversing rotation orders have exactly the named normal
forms supplied by their checked dihedral coordinate models. -/
theorem exists_highRotationReversingAffineNormalForm [Finite G] {b : LatticeBasis}
    (hb : lattice b = translationPreimage basis A.translationSubgroup)
    (s : A.linear.range) (hs : LinearMap.det s.val.toLinearMap < 0)
    (hCard : Nat.card (rotationSubgroup A.linear.range) ∈ ({3, 4, 6} : Finset ℕ)) :
    let B := A.pointGroupAction hb
    letI := A.torusMulAction
    letI := B.torusMulAction
    Nonempty (TorusOrbit G basis ≃ₜ TorusOrbit A.linear.range b) ∧
      ∃ r : A.linear.range,
        0 < LinearMap.det r.val.toLinearMap ∧
        orderOf r.val = Nat.card (rotationSubgroup A.linear.range) ∧
        (∀ k : A.linear.range,
          0 < LinearMap.det k.val.toLinearMap → k ∈ Subgroup.zpowers r) ∧
        ∃ kind : FlatOrbifoldType,
          ((Nat.card (rotationSubgroup A.linear.range) = 3 ∧
              (kind = .p31m ∨ kind = .p3m1)) ∨
            (Nat.card (rotationSubgroup A.linear.range) = 4 ∧
              (kind = .p4m ∨ kind = .p4g)) ∨
            (Nat.card (rotationSubgroup A.linear.range) = 6 ∧ kind = .p6m)) ∧
            B.IsOtherReversingAffineNormalForm r s kind := by
  let B := A.pointGroupAction hb
  let _ := A.torusMulAction
  let _ := B.torusMulAction
  simp only [Finset.mem_insert, Finset.mem_singleton] at hCard
  rcases hCard with hCard | hCard | hCard
  · obtain ⟨hOrbit, r, hr, hOrder, hGen, kind, hKind, hNorm⟩ :=
      A.exists_rotationCardThreeAffineNormalForm hb s hs hCard
    exact ⟨hOrbit, r, hr, hOrder.trans hCard.symm, hGen, kind,
      ⟨Or.inl ⟨hCard, hKind⟩, hNorm⟩⟩
  · obtain ⟨hOrbit, r, hr, hOrder, hGen, kind, hKind, hNorm⟩ :=
      A.exists_rotationCardFourAffineNormalForm hb s hs hCard
    exact ⟨hOrbit, r, hr, hOrder.trans hCard.symm, hGen, kind,
      ⟨Or.inr (Or.inl ⟨hCard, hKind⟩), hNorm⟩⟩
  · obtain ⟨hOrbit, r, hr, hOrder, hGen, kind, hKind, hNorm⟩ :=
      A.exists_rotationCardSixAffineNormalForm hb s hs hCard
    exact ⟨hOrbit, r, hr, hOrder.trans hCard.symm, hGen, kind,
      ⟨Or.inr (Or.inr ⟨hCard, hKind⟩), hNorm⟩⟩

/-- Every reversing translation-reduced affine action has a witness for one
of the twelve named normal forms, with the corresponding rotation order. -/
theorem exists_reversingAffineNormalForm [Finite G] {b : LatticeBasis}
    (hb : lattice b = translationPreimage basis A.translationSubgroup)
    (s : A.linear.range) (hs : LinearMap.det s.val.toLinearMap < 0) :
    let B := A.pointGroupAction hb
    letI := A.torusMulAction
    letI := B.torusMulAction
    Nonempty (TorusOrbit G basis ≃ₜ TorusOrbit A.linear.range b) ∧
      ∃ r : A.linear.range,
        0 < LinearMap.det r.val.toLinearMap ∧
        orderOf r.val = Nat.card (rotationSubgroup A.linear.range) ∧
        ∃ kind : FlatOrbifoldType, kind.rotationOrder = Nat.card (rotationSubgroup A.linear.range) ∧
          B.IsReversingAffineNormalForm r s kind := by
  let B := A.pointGroupAction hb
  let _ := A.torusMulAction
  let _ := B.torusMulAction
  have hCard := A.finite_linear_pointGroup_rotations.2
  simp only [Finset.mem_insert, Finset.mem_singleton] at hCard
  rcases hCard with hCard | hCard | hCard | hCard | hCard
  · obtain ⟨hOrbit, kind, hKind, hNorm⟩ :=
      A.exists_rotationCardOneAffineNormalForm hb s hs hCard
    obtain ⟨r, hr, hOrder, _⟩ := A.exists_pointGroup_rotation_generator
    refine ⟨hOrbit, r, hr, hOrder, kind, ?_, Or.inr ?_⟩
    · rcases hKind with rfl | rfl | rfl <;> exact hCard.symm
    · rcases hKind with rfl | rfl | rfl <;> exact hNorm
  · obtain ⟨r, hr, hOrder, _, kind, hNorm⟩ :=
      A.exists_rotationCardTwoAffineNormalForm hb s hs hCard
    exact ⟨⟨A.translationReducedOrbitHomeomorph hb⟩, r, hr,
      hOrder.trans hCard.symm, kind, by cases kind <;> first | exact hCard.symm | exact False.elim hNorm,
      Or.inl hNorm⟩
  · obtain ⟨hOrbit, r, hr, hOrder, _, kind, hKind, hNorm⟩ :=
      A.exists_rotationCardThreeAffineNormalForm hb s hs hCard
    exact ⟨hOrbit, r, hr, hOrder.trans hCard.symm, kind,
      by rcases hKind with rfl | rfl <;> exact hCard.symm, Or.inr hNorm⟩
  · obtain ⟨hOrbit, r, hr, hOrder, _, kind, hKind, hNorm⟩ :=
      A.exists_rotationCardFourAffineNormalForm hb s hs hCard
    exact ⟨hOrbit, r, hr, hOrder.trans hCard.symm, kind,
      by rcases hKind with rfl | rfl <;> exact hCard.symm, Or.inr hNorm⟩
  · obtain ⟨hOrbit, r, hr, hOrder, _, kind, rfl, hNorm⟩ :=
      A.exists_rotationCardSixAffineNormalForm hb s hs hCard
    exact ⟨hOrbit, r, hr, hOrder.trans hCard.symm, .p6m, hCard.symm, Or.inr hNorm⟩

end AffineTorusAction

end

end MinMax.FlatTorus
