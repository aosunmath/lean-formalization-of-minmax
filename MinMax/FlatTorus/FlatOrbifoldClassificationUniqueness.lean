import MinMax.FlatTorus.FlatOrbifoldClassification
import MinMax.FlatTorus.FlatOrbifoldHigherReversingUniqueness
import MinMax.FlatTorus.FlatOrbifoldReflectionUniqueness
import MinMax.FlatTorus.FlatOrbifoldReversingUniqueness

/-! # Uniqueness of the normal form of a translation-reduced affine action -/

namespace MinMax.FlatTorus.AffineTorusAction

open Function

variable {G : Type*} [Group G] {basis : LatticeBasis} (A : AffineTorusAction G basis)

private theorem det_pos_mul_inv_of_det_neg {s s' : G}
    (hs : LinearMap.det (A.linear s).toLinearMap < 0)
    (hs' : LinearMap.det (A.linear s').toLinearMap < 0) :
    0 < LinearMap.det (A.linear (s' * s⁻¹)).toLinearMap := by
  let d := determinantHom.comp A.linear
  have hs₁ : d s = -1 := (det_isometry_eq_one_or_neg_one (A.linear s)).resolve_left (by linarith)
  have hs₂ : d s' = -1 := (det_isometry_eq_one_or_neg_one (A.linear s')).resolve_left (by linarith)
  change 0 < d (s' * s⁻¹)
  rw [map_mul, map_inv, hs₁, hs₂]
  norm_num

private theorem det_pos_identity : 0 < LinearMap.det (A.linear 1).toLinearMap := by
  rw [map_one]
  change 0 < LinearMap.det (1 : Plane →ₗ[ℝ] Plane)
  rw [map_one]
  exact zero_lt_one

private theorem reversingRepresentatives_eq_of_rotationOrder_one
    (hCard : Nat.card {g : G // 0 < LinearMap.det (A.linear g).toLinearMap} = 1)
    {s s' : G} (hs : LinearMap.det (A.linear s).toLinearMap < 0)
    (hs' : LinearMap.det (A.linear s').toLinearMap < 0) : s' = s := by
  let K := {g : G // 0 < LinearMap.det (A.linear g).toLinearMap}
  let _ : Subsingleton K := (Nat.card_eq_one_iff_unique.mp hCard).1
  have h : (⟨s' * s⁻¹, A.det_pos_mul_inv_of_det_neg hs hs'⟩ : K) = ⟨1, A.det_pos_identity⟩ :=
    Subsingleton.elim _ _
  exact ((eq_mul_of_mul_inv_eq (congrArg Subtype.val h)).trans (one_mul s))

private theorem eq_one_or_rotation_of_rotationOrder_two
    (hCard : Nat.card {g : G // 0 < LinearMap.det (A.linear g).toLinearMap} = 2)
    {r : G} (hr : 0 < LinearMap.det (A.linear r).toLinearMap) (hr₀ : r ≠ 1)
    (g : G) (hg : 0 < LinearMap.det (A.linear g).toLinearMap) : g = 1 ∨ g = r := by
  by_cases h : g = 1
  · exact Or.inl h
  let K := {g : G // 0 < LinearMap.det (A.linear g).toLinearMap}
  let e : K := ⟨1, A.det_pos_identity⟩
  obtain ⟨a, _, ha⟩ := (Nat.card_eq_two_iff' e).mp hCard
  have hG := ha (⟨g, hg⟩ : K) (fun hEq => h (congrArg Subtype.val hEq))
  have hR := ha (⟨r, hr⟩ : K) (fun hEq => hr₀ (congrArg Subtype.val hEq))
  exact Or.inr (congrArg Subtype.val (hG.trans hR.symm))

set_option maxHeartbeats 1000000 in
private theorem reversingNormalForm_unique {r s r' s' : G} {kind kind' : FlatOrbifoldType}
    (hLinear : Injective A.linear)
    (hr : 0 < LinearMap.det (A.linear r).toLinearMap) (hr' : 0 < LinearMap.det (A.linear r').toLinearMap)
    (hs : LinearMap.det (A.linear s).toLinearMap < 0) (hs' : LinearMap.det (A.linear s').toLinearMap < 0)
    (hOrder : orderOf (A.linear r) = kind.rotationOrder)
    (hOrder' : orderOf (A.linear r') = kind'.rotationOrder)
    (hCard : Nat.card {g : G // 0 < LinearMap.det (A.linear g).toLinearMap} = kind.rotationOrder)
    (hCard' : Nat.card {g : G // 0 < LinearMap.det (A.linear g).toLinearMap} = kind'.rotationOrder)
    (hK : A.IsReversingAffineNormalForm r s kind) (hK' : A.IsReversingAffineNormalForm r' s' kind') :
    kind = kind' := by
  have hSame := hCard.symm.trans hCard'
  by_cases hOne : kind.rotationOrder = 1
  · have hOne' := hSame.symm.trans hOne
    have hR : r = 1 := orderOf_eq_one_iff.mp ((orderOf_injective A.linear hLinear r).symm.trans (hOrder.trans hOne))
    have hR' : r' = 1 := orderOf_eq_one_iff.mp ((orderOf_injective A.linear hLinear r').symm.trans (hOrder'.trans hOne'))
    have hS := A.reversingRepresentatives_eq_of_rotationOrder_one (hCard.trans hOne) hs hs'
    subst r
    subst r'
    subst s'
    have hForms (k : FlatOrbifoldType) (h : k.rotationOrder = 1) (hK : A.IsReversingAffineNormalForm 1 s k) :
        (k = .pm ∨ k = .pg ∨ k = .cm) ∧ A.IsOtherReversingAffineNormalForm 1 s k := by
      cases k <;> first
      | exact ⟨by decide, hK.resolve_left id⟩
      | exact False.elim (show False from hK.elim id id)
      | norm_num [FlatOrbifoldType.rotationOrder] at h
    exact A.reflectionOnly_normalForm_unique (hForms kind hOne hK).1 (hForms kind' hOne' hK').1
      (hForms kind hOne hK).2 (hForms kind' hOne' hK').2
  by_cases hTwo : kind.rotationOrder = 2
  · have hTwo' := hSame.symm.trans hTwo
    have hR : orderOf r = 2 := (orderOf_injective A.linear hLinear r).symm.trans (hOrder.trans hTwo)
    have hR' : orderOf r' = 2 := (orderOf_injective A.linear hLinear r').symm.trans (hOrder'.trans hTwo')
    have hr₀ : r ≠ 1 := fun he => by simp [he] at hR
    have hCanonical := A.eq_one_or_rotation_of_rotationOrder_two (hCard.trans hTwo) hr hr₀ r' hr'
    have he : r' = r := hCanonical.resolve_left (fun he => by simp [he] at hR')
    subst r'
    have hSquare : r * r = 1 := by simpa [hR, pow_two] using pow_orderOf_eq_one r
    have hCoset : s' = s ∨ s' = r * s := by
      have h := A.eq_one_or_rotation_of_rotationOrder_two (hCard.trans hTwo) hr hr₀ (s' * s⁻¹)
        (A.det_pos_mul_inv_of_det_neg hs hs')
      rcases h with h | h
      · exact Or.inl ((eq_mul_of_mul_inv_eq h).trans (one_mul s))
      · exact Or.inr (eq_mul_of_mul_inv_eq h)
    have hForm (t : G) (k : FlatOrbifoldType) (h : k.rotationOrder = 2) (hK : A.IsReversingAffineNormalForm r t k) :
        A.IsRotationTwoAffineNormalForm r t k := by
      cases k <;> first
      | exact hK.resolve_right id
      | norm_num [FlatOrbifoldType.rotationOrder] at h
    exact A.rotationTwoAffineNormalForm_unique_of_coset r s s' hSquare hCoset
      (hForm s kind hTwo hK) (hForm s' kind' hTwo' hK')
  have hOne' : kind'.rotationOrder ≠ 1 := hSame ▸ hOne
  have hTwo' : kind'.rotationOrder ≠ 2 := hSame ▸ hTwo
  have hHigher (t u : G) (k : FlatOrbifoldType) (h₁ : k.rotationOrder ≠ 1) (h₂ : k.rotationOrder ≠ 2)
      (hK : A.IsReversingAffineNormalForm t u k) :
      (k = .p31m ∨ k = .p3m1 ∨ k = .p4m ∨ k = .p4g ∨ k = .p6m) ∧ A.IsOtherReversingAffineNormalForm t u k := by
    cases k <;> first
    | exact ⟨by decide, hK.resolve_left id⟩
    | exact False.elim (show False from hK.elim id id)
    | exact (h₁ rfl).elim
    | exact (h₂ rfl).elim
  obtain ⟨hHigh, hModel⟩ := hHigher r s kind hOne hTwo hK
  obtain ⟨hHigh', hModel'⟩ := hHigher r' s' kind' hOne' hTwo' hK'
  rcases hHigh with rfl | rfl | rfl | rfl | rfl <;> rcases hHigh' with rfl | rfl | rfl | rfl | rfl
  all_goals first | rfl | contradiction | exact False.elim (A.not_both_p31m_p3m1 hModel hModel') |
    exact False.elim (A.not_both_p31m_p3m1 hModel' hModel) |
    exact False.elim (A.not_both_p4m_p4g hModel hModel') |
    exact False.elim (A.not_both_p4m_p4g hModel' hModel)

/-- A translation-reduced effective affine action belongs to a unique normal form. -/
theorem flatOrbifoldNormalForm_unique [Finite G] (hLin : Injective A.linear)
    {kind kind' : FlatOrbifoldType} (h : A.HasFlatOrbifoldNormalForm kind)
    (h' : A.HasFlatOrbifoldNormalForm kind') : kind = kind' := by
  rcases h with ⟨hp, r, hK⟩ | ⟨r, s, hr, hs, hOrder, hCard, hK⟩
  · rcases h' with ⟨_, r', hK'⟩ | ⟨_, s', _, hs', _, _, _⟩
    · exact A.rotationAffineNormalForm_unique hLin hK hK'
    · exact ((not_lt_of_ge (hp s').le) hs').elim
  · rcases h' with ⟨hp, _, _⟩ | ⟨r', s', hr', hs', hOrder', hCard', hK'⟩
    · exact ((not_lt_of_ge (hp s).le) hs).elim
    · exact A.reversingNormalForm_unique hLin hr hr' hs hs' hOrder hOrder' hCard hCard' hK hK'

/-- Translation reduction assigns a unique normal form to every finite affine torus action. -/
theorem exists_unique_flatOrbifoldNormalForm [Finite G] :
    letI := A.torusMulAction
    ∃ (b : LatticeBasis) (hb : lattice b = translationPreimage basis A.translationSubgroup),
      let B := A.pointGroupAction hb
      letI := B.torusMulAction
      Nonempty (TorusOrbit G basis ≃ₜ TorusOrbit A.linear.range b) ∧
        ∃! kind : FlatOrbifoldType, B.HasFlatOrbifoldNormalForm kind := by
  let _ := A.torusMulAction
  obtain ⟨b, hb, hOrbit, kind, hKind⟩ := A.exists_flatOrbifoldNormalForm
  let _ : Finite A.linear.range := Finite.of_surjective _ A.linear.rangeRestrict_surjective
  exact ⟨b, hb, hOrbit, kind, hKind,
    fun _ h => (A.pointGroupAction hb).flatOrbifoldNormalForm_unique Subtype.val_injective h hKind⟩

end MinMax.FlatTorus.AffineTorusAction
