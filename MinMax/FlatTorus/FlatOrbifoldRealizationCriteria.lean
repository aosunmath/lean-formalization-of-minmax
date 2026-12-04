import MinMax.FlatTorus.FlatOrbifoldClassification

/-! # Recognizing the normal forms of concrete reduced affine actions -/

namespace MinMax.FlatTorus.AffineTorusAction

open Function

variable {G : Type*} [Group G] {basis : LatticeBasis} (A : AffineTorusAction G basis)

/-- If an orientation-preserving element generates the action, its rotation
normal form is also the normal form of the whole action. -/
theorem hasNormalForm_of_rotationGenerator {r : G} {kind : FlatOrbifoldType}
    (hr : 0 < LinearMap.det (A.linear r).toLinearMap)
    (hGen : ∀ g : G, g ∈ Subgroup.zpowers r)
    (hKind : A.IsRotationAffineNormalForm r kind) : A.HasFlatOrbifoldNormalForm kind := by
  refine Or.inl ⟨?_, r, hKind⟩
  intro g
  obtain ⟨n, rfl⟩ := hGen g
  let d := determinantHom.comp A.linear
  change 0 < d r at hr
  change 0 < d (r ^ n)
  rw [map_zpow]
  exact zpow_pos hr _

/-- Half of the elements of a reduced reversing action preserve orientation. -/
theorem card_eq_two_mul_card_orientationPreserving [Finite G] (hLin : Injective A.linear)
    {s : G} (hs : LinearMap.det (A.linear s).toLinearMap < 0) :
    Nat.card G = 2 * Nat.card {g : G // 0 < LinearMap.det (A.linear g).toLinearMap} := by
  let _ : Finite A.linear.range := Finite.of_surjective _ A.linear.rangeRestrict_surjective
  let e : G ≃ A.linear.range := Equiv.ofBijective A.linear.rangeRestrict
    ⟨fun _ _ h => hLin (congrArg Subtype.val h), A.linear.rangeRestrict_surjective⟩
  let ePositive : {g : G // 0 < LinearMap.det (A.linear g).toLinearMap} ≃
      {g : A.linear.range // 0 < LinearMap.det g.val.toLinearMap} :=
    e.subtypeEquiv (fun g => Iff.rfl)
  let eRot : {g : A.linear.range // 0 < LinearMap.det g.val.toLinearMap} ≃
      rotationSubgroup A.linear.range :=
    { toFun := fun g => ⟨g.val.val, mem_rotationSubgroup_iff.mpr ⟨g.val.property, g.property⟩⟩
      invFun := fun g => ⟨⟨g.val, (mem_rotationSubgroup_iff.mp g.property).1⟩,
        (mem_rotationSubgroup_iff.mp g.property).2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have hPoint := card_pointGroup_of_reversing_isometry A.linear.range (A.linear.rangeRestrict s) hs
  have hCard := Nat.card_congr e
  have hRotCard := Nat.card_congr (ePositive.trans eRot)
  rw [hCard, hRotCard, hPoint]

/-- A concrete reversing realization may use the cardinality of its whole
group to verify the rotation-subgroup size required by the named normal form. -/
theorem hasNormalForm_of_reversingGenerator [Finite G] (hLin : Injective A.linear)
    {r s : G} {kind : FlatOrbifoldType}
    (hr : 0 < LinearMap.det (A.linear r).toLinearMap)
    (hs : LinearMap.det (A.linear s).toLinearMap < 0)
    (hrOrder : orderOf r = kind.rotationOrder) (hSize : Nat.card G = 2 * kind.rotationOrder)
    (hKind : A.IsReversingAffineNormalForm r s kind) : A.HasFlatOrbifoldNormalForm kind := by
  have hCard := A.card_eq_two_mul_card_orientationPreserving hLin hs
  exact Or.inr ⟨r, s, hr, hs, (orderOf_injective A.linear hLin r).trans hrOrder, by omega, hKind⟩

end MinMax.FlatTorus.AffineTorusAction
