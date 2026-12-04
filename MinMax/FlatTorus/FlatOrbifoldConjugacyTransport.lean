import MinMax.FlatTorus.FlatOrbifoldConjugacy
import MinMax.FlatTorus.FlatOrbifoldOtherNormalForms
import MinMax.FlatTorus.FlatOrbifoldRotationNormalForms

/-!
# Transport of affine normal-form witnesses

Exact normal-form witnesses are preserved by affine torus conjugacy.
The affine torus homeomorphism is centered at the origin to obtain the additive
equivalence needed for the centered-rectangular double-cover witness.
-/

namespace MinMax.FlatTorus

open Function

noncomputable section

namespace AffineTorusConjugacy

variable {G H : Type*} [Group G] [Group H] {a b : LatticeBasis}
  {A : AffineTorusAction G a} {B : AffineTorusAction H b}
  (C : AffineTorusConjugacy A B)

/-- Centering the affine torus homeomorphism at the origin gives an additive
homomorphism of the quotient tori. -/
def centeredAddHom : Torus a →+ Torus b where
  toFun q := C.torusHomeomorph q - C.torusHomeomorph 0
  map_zero' := sub_self _
  map_add' q r := by
    have hzero : C.torusHomeomorph 0 = (C.originImage : Torus b) := by
      simpa using C.apply_coe 0
    obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective q
    obtain ⟨y, rfl⟩ := QuotientAddGroup.mk_surjective r
    rw [← QuotientAddGroup.mk_add]
    simp only [C.apply_coe, map_add]
    rw [hzero]
    simp only [QuotientAddGroup.mk_add]
    abel

@[simp]
theorem centeredAddHom_apply (q : Torus a) :
    C.centeredAddHom q = C.torusHomeomorph q - C.torusHomeomorph 0 :=
  rfl

/-- Centering the affine torus homeomorphism at the origin gives an additive
equivalence of the quotient tori. -/
def centeredAddEquiv : Torus a ≃+ Torus b :=
  AddEquiv.ofBijective C.centeredAddHom
    ⟨by
      intro q r h
      apply C.torusHomeomorph.injective
      apply add_right_cancel (b := -C.torusHomeomorph 0)
      simpa only [centeredAddHom_apply, sub_eq_add_neg] using h,
    by
      intro q
      refine ⟨C.torusHomeomorph.symm (q + C.torusHomeomorph 0), ?_⟩
      simp⟩

@[simp]
theorem centeredAddEquiv_apply (q : Torus a) :
    C.centeredAddEquiv q = C.torusHomeomorph q - C.torusHomeomorph 0 :=
  rfl

/-- The centered additive equivalence is continuous. -/
theorem continuous_centeredAddEquiv : Continuous C.centeredAddEquiv := by
  change Continuous fun q => C.torusHomeomorph q - C.torusHomeomorph 0
  fun_prop

/-- An affine torus homeomorphism converts addition in its source into
addition by its centered linear part in the target. -/
theorem apply_add_centered (q r : Torus a) :
    C.torusHomeomorph (q + r) = C.torusHomeomorph q + C.centeredAddEquiv r := by
  have h := C.centeredAddEquiv.map_add q r
  change C.torusHomeomorph (q + r) - C.torusHomeomorph 0 =
    (C.torusHomeomorph q - C.torusHomeomorph 0) +
      (C.torusHomeomorph r - C.torusHomeomorph 0) at h
  calc
    C.torusHomeomorph (q + r) =
        (C.torusHomeomorph (q + r) - C.torusHomeomorph 0) +
          C.torusHomeomorph 0 := (sub_add_cancel _ _).symm
    _ = ((C.torusHomeomorph q - C.torusHomeomorph 0) +
          (C.torusHomeomorph r - C.torusHomeomorph 0)) +
          C.torusHomeomorph 0 := by rw [h]
    _ = C.torusHomeomorph q +
          (C.torusHomeomorph r - C.torusHomeomorph 0) := by abel

private theorem trans_torusHomeomorph_smul
    {X : Type*} [TopologicalSpace X] (E : X ≃ₜ Torus a)
    (g : G) (f : X → X)
    (h : letI := A.torusMulAction
      ∀ p, g • E p = E (f p)) :
    letI := B.torusMulAction
    ∀ p, C.groupEquiv g • (E.trans C.torusHomeomorph) p =
      (E.trans C.torusHomeomorph) (f p) := by
  let _ := A.torusMulAction
  let _ := B.torusMulAction
  intro p
  exact (C.equivariant g (E p)).symm.trans
    (congrArg C.torusHomeomorph (h p))

/-- An affine conjugacy transports each exact rotation-only normal form. -/
theorem isRotationAffineNormalForm (hLinA : Injective A.linear) (hLinB : Injective B.linear)
    {r : G} {kind : FlatOrbifoldType} (h : A.IsRotationAffineNormalForm r kind) :
    B.IsRotationAffineNormalForm (C.groupEquiv r) kind := by
  have order_eq : orderOf (B.linear (C.groupEquiv r)) = orderOf (A.linear r) := by
    calc
      _ = orderOf (C.groupEquiv r) := orderOf_injective B.linear hLinB _
      _ = orderOf r := orderOf_injective C.groupEquiv.toMonoidHom C.groupEquiv.injective r
      _ = _ := (orderOf_injective A.linear hLinA r).symm
  have generate (hr : ∀ g : G, g ∈ Subgroup.zpowers r) :
      ∀ k : H, k ∈ Subgroup.zpowers (C.groupEquiv r) := by
    intro k
    obtain ⟨g, rfl⟩ := C.groupEquiv.surjective k
    obtain ⟨n, rfl⟩ := hr g
    exact ⟨n, (map_zpow C.groupEquiv r n).symm⟩
  cases kind <;> simp only [AffineTorusAction.IsRotationAffineNormalForm] at h ⊢
  · obtain ⟨hTrivial, E, hE⟩ := h
    refine ⟨fun k => ?_, E.trans C.torusHomeomorph, C.trans_torusHomeomorph_smul E r id hE⟩
    obtain ⟨g, rfl⟩ := C.groupEquiv.surjective k
    rw [hTrivial g, map_one]
  · obtain ⟨hOrder, hGen, E, hE⟩ := h
    exact ⟨order_eq.trans hOrder, generate hGen, E.trans C.torusHomeomorph,
      C.trans_torusHomeomorph_smul E r (fun p => -p) hE⟩
  · obtain ⟨hOrder, hGen, E, hE⟩ := h
    exact ⟨order_eq.trans hOrder, generate hGen, E.trans C.torusHomeomorph,
      C.trans_torusHomeomorph_smul E r thirdTurnCirclePair hE⟩
  · obtain ⟨hOrder, hGen, u, hU, E, hE⟩ := h
    refine ⟨order_eq.trans hOrder, generate hGen, C.groupEquiv u, ?_, E.trans C.torusHomeomorph,
      C.trans_torusHomeomorph_smul E u quarterTurnCirclePair hE⟩
    rcases hU with rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr (map_inv C.groupEquiv r)
  · obtain ⟨hOrder, hGen, E, hE⟩ := h
    exact ⟨order_eq.trans hOrder, generate hGen, E.trans C.torusHomeomorph,
      C.trans_torusHomeomorph_smul E r sixthTurnCirclePair hE⟩

/-- An affine torus conjugacy transports each exact order-two reversing
normal-form witness to the conjugate action. -/
theorem isRotationTwoAffineNormalForm {r s : G} {kind : FlatOrbifoldType}
    (h : A.IsRotationTwoAffineNormalForm r s kind) :
    B.IsRotationTwoAffineNormalForm (C.groupEquiv r) (C.groupEquiv s) kind := by
  let _ := A.torusMulAction
  let _ := B.torusMulAction
  cases kind <;>
    simp only [AffineTorusAction.IsRotationTwoAffineNormalForm] at h ⊢
  · obtain ⟨E, hR, hS⟩ := h
    refine ⟨E.trans C.torusHomeomorph, ?_, ?_⟩
    · exact C.trans_torusHomeomorph_smul E r (fun p => -p) hR
    · exact C.trans_torusHomeomorph_smul E s (fun p => (p.1, -p.2)) hS
  · obtain ⟨E, hR, hS⟩ := h
    refine ⟨E.trans C.torusHomeomorph, ?_, ?_⟩
    · exact C.trans_torusHomeomorph_smul E r
        (fun p => doubleReflectionHalfTurn • p) hR
    · exact C.trans_torusHomeomorph_smul E s
        (fun p => secondReflection • p) hS
  · obtain ⟨u, hu, E, hR, hU⟩ := h
    refine ⟨C.groupEquiv u, ?_, E.trans C.torusHomeomorph, ?_, ?_⟩
    · rcases hu with rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr (map_mul C.groupEquiv r s)
    · exact C.trans_torusHomeomorph_smul E r
        (fun p => (-p.1 + unitCircleHalf, -p.2)) hR
    · exact C.trans_torusHomeomorph_smul E u
        (fun p => (p.1 + unitCircleHalf, -p.2)) hU
  · obtain ⟨E, hR, hS⟩ := h
    refine ⟨E.trans C.torusHomeomorph, ?_, ?_⟩
    · exact C.trans_torusHomeomorph_smul E r (fun p => -p) hR
    · exact C.trans_torusHomeomorph_smul E s
        (fun p => (p.1 + unitCircleHalf, -p.2 + unitCircleHalf)) hS

/-- An affine torus conjugacy transports every remaining exact reversing
normal-form witness to the conjugate action. -/
theorem isOtherReversingAffineNormalForm {r s : G} {kind : FlatOrbifoldType}
    (h : A.IsOtherReversingAffineNormalForm r s kind) :
    B.IsOtherReversingAffineNormalForm (C.groupEquiv r) (C.groupEquiv s) kind := by
  let _ := A.torusMulAction
  let _ := B.torusMulAction
  cases kind <;>
    simp only [AffineTorusAction.IsOtherReversingAffineNormalForm] at h ⊢
  · obtain ⟨E, hS⟩ := h
    exact ⟨E.trans C.torusHomeomorph,
      C.trans_torusHomeomorph_smul E s (circleReflectionWithShift 0) hS⟩
  · obtain ⟨F, hF, hSurj, hKer, x, hAction⟩ := h
    let F' : UnitAddCircle × UnitAddCircle →+ Torus b :=
      C.centeredAddEquiv.toAddMonoidHom.comp F
    have hF' : Continuous F' := by
      change Continuous fun p => C.centeredAddEquiv (F p)
      exact C.continuous_centeredAddEquiv.comp hF
    have hSurj' : Surjective F' :=
      C.centeredAddEquiv.surjective.comp hSurj
    have hKer' (p : UnitAddCircle × UnitAddCircle) :
        F' p = 0 ↔ p = 0 ∨ p = (unitCircleHalf, unitCircleHalf) := by
      change C.centeredAddEquiv (F p) = 0 ↔ _
      rw [← C.centeredAddEquiv.map_zero]
      exact C.centeredAddEquiv.injective.eq_iff.trans (hKer p)
    have hAction' (p : UnitAddCircle × UnitAddCircle) :
        C.groupEquiv s • (C.torusHomeomorph x + F' p) =
          C.torusHomeomorph x + F' (p.1, -p.2) := by
      calc
        C.groupEquiv s • (C.torusHomeomorph x + F' p) =
            C.groupEquiv s • C.torusHomeomorph (x + F p) := by
              change C.groupEquiv s •
                (C.torusHomeomorph x + C.centeredAddEquiv (F p)) = _
              rw [C.apply_add_centered]
        _ = C.torusHomeomorph (s • (x + F p)) :=
          (C.equivariant s (x + F p)).symm
        _ = C.torusHomeomorph (x + F (p.1, -p.2)) :=
          congrArg C.torusHomeomorph (hAction p)
        _ = C.torusHomeomorph x + F' (p.1, -p.2) :=
          C.apply_add_centered _ _
    exact ⟨F', hF', hSurj', hKer', C.torusHomeomorph x, hAction'⟩
  · obtain ⟨E, hS⟩ := h
    exact ⟨E.trans C.torusHomeomorph,
      C.trans_torusHomeomorph_smul E s
        (circleReflectionWithShift unitCircleHalf) hS⟩
  · obtain ⟨E, e, hR, hS, hAll⟩ := h
    let e' : TriangularDihedralIndex ≃ H := e.trans C.groupEquiv.toEquiv
    refine ⟨E.trans C.torusHomeomorph, e', ?_, ?_, ?_⟩
    · simpa [e'] using C.trans_torusHomeomorph_smul E r
        (fun p => triangularNegativeSwapDihedralMap (e.symm r) p) hR
    · simpa [e'] using C.trans_torusHomeomorph_smul E s
        (fun p => triangularNegativeSwapDihedralMap (e.symm s) p) hS
    · intro i p
      simpa [e'] using C.trans_torusHomeomorph_smul E (e i)
        (triangularNegativeSwapDihedralMap i) (hAll i) p
  · obtain ⟨E, e, hR, hS, hAll⟩ := h
    let e' : TriangularDihedralIndex ≃ H := e.trans C.groupEquiv.toEquiv
    refine ⟨E.trans C.torusHomeomorph, e', ?_, ?_, ?_⟩
    · simpa [e'] using C.trans_torusHomeomorph_smul E r
        (fun p => triangularSwapDihedralMap (e.symm r) p) hR
    · simpa [e'] using C.trans_torusHomeomorph_smul E s
        (fun p => triangularSwapDihedralMap (e.symm s) p) hS
    · intro i p
      simpa [e'] using C.trans_torusHomeomorph_smul E (e i)
        (triangularSwapDihedralMap i) (hAll i) p
  · obtain ⟨E, e, hR, hS, hAll⟩ := h
    let e' : SquareGlideIndex ≃ H := e.trans C.groupEquiv.toEquiv
    refine ⟨E.trans C.torusHomeomorph, e', ?_, ?_, ?_⟩
    · simpa [e'] using C.trans_torusHomeomorph_smul E r
        (fun p => squareDihedralMap false (e.symm r) p) hR
    · simpa [e'] using C.trans_torusHomeomorph_smul E s
        (fun p => squareDihedralMap false (e.symm s) p) hS
    · intro i p
      simpa [e'] using C.trans_torusHomeomorph_smul E (e i)
        (squareDihedralMap false i) (hAll i) p
  · obtain ⟨E, e, hR, hS, hAll⟩ := h
    let e' : SquareGlideIndex ≃ H := e.trans C.groupEquiv.toEquiv
    refine ⟨E.trans C.torusHomeomorph, e', ?_, ?_, ?_⟩
    · simpa [e'] using C.trans_torusHomeomorph_smul E r
        (fun p => squareDihedralMap true (e.symm r) p) hR
    · simpa [e'] using C.trans_torusHomeomorph_smul E s
        (fun p => squareDihedralMap true (e.symm s) p) hS
    · intro i p
      simpa [e'] using C.trans_torusHomeomorph_smul E (e i)
        (squareDihedralMap true i) (hAll i) p
  · obtain ⟨E, e, hR, hS, hAll⟩ := h
    let e' : HexagonalDihedralIndex ≃ H := e.trans C.groupEquiv.toEquiv
    refine ⟨E.trans C.torusHomeomorph, e', ?_, ?_, ?_⟩
    · simpa [e'] using C.trans_torusHomeomorph_smul E r
        (fun p => hexagonalDihedralMap (e.symm r) p) hR
    · simpa [e'] using C.trans_torusHomeomorph_smul E s
        (fun p => hexagonalDihedralMap (e.symm s) p) hS
    · intro i p
      simpa [e'] using C.trans_torusHomeomorph_smul E (e i)
        (hexagonalDihedralMap i) (hAll i) p

end AffineTorusConjugacy

end

end MinMax.FlatTorus
