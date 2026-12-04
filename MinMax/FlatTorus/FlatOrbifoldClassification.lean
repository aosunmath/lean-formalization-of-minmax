import MinMax.FlatTorus.FlatOrbifoldOtherNormalForms
import MinMax.FlatTorus.FlatOrbifoldRotationNormalForms

/-! # Exhaustion by the seventeen flat orbifold affine normal forms -/

namespace MinMax.FlatTorus.AffineTorusAction

open Set

variable {G : Type*} [Group G] {basis : LatticeBasis} (A : AffineTorusAction G basis)

/-- The exact torus action models in the flat orbifold classification. -/
def HasFlatOrbifoldNormalForm (kind : FlatOrbifoldType) : Prop :=
  ((∀ g, 0 < LinearMap.det (A.linear g).toLinearMap) ∧ ∃ r, A.IsRotationAffineNormalForm r kind) ∨
  (∃ r s, 0 < LinearMap.det (A.linear r).toLinearMap ∧ LinearMap.det (A.linear s).toLinearMap < 0 ∧
    orderOf (A.linear r) = kind.rotationOrder ∧
    Nat.card {g : G // 0 < LinearMap.det (A.linear g).toLinearMap} = kind.rotationOrder ∧
    A.IsReversingAffineNormalForm r s kind)

/-- The reduced action has a named normal form for any basis of its translation lattice. -/
theorem exists_flatOrbifoldNormalForm_for_translationBasis [Finite G] {b : LatticeBasis}
    (hb : lattice b = translationPreimage basis A.translationSubgroup) :
    ∃ kind : FlatOrbifoldType, (A.pointGroupAction hb).HasFlatOrbifoldNormalForm kind := by
  let _ := A.torusMulAction
  let B := A.pointGroupAction hb
  let _ := B.torusMulAction
  by_cases hReversing : ∃ s : A.linear.range, LinearMap.det s.val.toLinearMap < 0
  · obtain ⟨s, hs⟩ := hReversing
    obtain ⟨_, r, hr, hOrder, kind, hKindOrder, hKind⟩ := A.exists_reversingAffineNormalForm hb s hs
    let e : {g : A.linear.range // 0 < LinearMap.det (B.linear g).toLinearMap} ≃
        rotationSubgroup A.linear.range :=
      { toFun := fun g => ⟨g.val.val, mem_rotationSubgroup_iff.mpr ⟨g.val.property, g.property⟩⟩
        invFun := fun g => ⟨⟨g.val, (mem_rotationSubgroup_iff.mp g.property).1⟩,
          (mem_rotationSubgroup_iff.mp g.property).2⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    exact ⟨kind, Or.inr ⟨r, s, hr, hs, hOrder.trans hKindOrder.symm,
      (Nat.card_congr e).trans hKindOrder.symm, hKind⟩⟩
  · have hPos (r : A.linear.range) : 0 < LinearMap.det r.val.toLinearMap := by
      rcases det_isometry_eq_one_or_neg_one r.val with h | h
      · rw [h]; exact zero_lt_one
      · exact False.elim (hReversing ⟨r, by rw [h]; norm_num⟩)
    obtain ⟨r, kind, hKind⟩ := A.exists_rotationAffineNormalForm hb (fun g => hPos (A.linear.rangeRestrict g))
    exact ⟨kind, Or.inl ⟨hPos, r, hKind⟩⟩

/-- Every finite affine torus quotient has one of the seventeen exact affine
action models on its translation-reduced torus. -/
theorem exists_flatOrbifoldNormalForm [Finite G] :
    letI := A.torusMulAction
    ∃ (b : LatticeBasis) (hb : lattice b = translationPreimage basis A.translationSubgroup),
      let B := A.pointGroupAction hb
      letI := B.torusMulAction
      Nonempty (TorusOrbit G basis ≃ₜ TorusOrbit A.linear.range b) ∧
        ∃ kind : FlatOrbifoldType, B.HasFlatOrbifoldNormalForm kind := by
  let _ := A.torusMulAction
  obtain ⟨b, hb, hHomeomorph⟩ := A.exists_pointGroup_presentation
  exact ⟨b, hb, hHomeomorph, A.exists_flatOrbifoldNormalForm_for_translationBasis hb⟩

end MinMax.FlatTorus.AffineTorusAction
