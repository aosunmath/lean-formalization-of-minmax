import MinMax.FlatTorus.FlatOrbifoldClassificationUniqueness
import MinMax.FlatTorus.FlatOrbifoldConjugacyTransport
import MinMax.FlatTorus.FlatOrbifoldReductionConjugacy
import MinMax.FlatTorus.FlatOrbifoldPlaneConjugacy

/-! # The orbifold type is invariant under affine conjugacy -/

namespace MinMax.FlatTorus.AffineTorusConjugacy

open Function

variable {G H : Type*} [Group G] [Group H] {a b : LatticeBasis}
variable {A : AffineTorusAction G a} {B : AffineTorusAction H b} (C : AffineTorusConjugacy A B)

include C in
/-- Affine conjugacy carries the exact normal form to the other reduced action. -/
theorem hasFlatOrbifoldNormalForm (hLinA : Injective A.linear) (hLinB : Injective B.linear)
    {kind : FlatOrbifoldType} (hA : A.HasFlatOrbifoldNormalForm kind) :
    B.HasFlatOrbifoldNormalForm kind := by
  rcases hA with ⟨hp, r, hK⟩ | ⟨r, s, hr, hs, hOrder, hCard, hK⟩
  · refine Or.inl ⟨?_, C.groupEquiv r, C.isRotationAffineNormalForm hLinA hLinB hK⟩
    intro h
    obtain ⟨g, rfl⟩ := C.groupEquiv.surjective h
    exact C.det_eq g ▸ hp g
  · have hrB : 0 < LinearMap.det (B.linear (C.groupEquiv r)).toLinearMap := C.det_eq r ▸ hr
    have hsB : LinearMap.det (B.linear (C.groupEquiv s)).toLinearMap < 0 := C.det_eq s ▸ hs
    have hCardB := C.positiveLinearPart_card_eq.symm.trans hCard
    have hOrderB : orderOf (B.linear (C.groupEquiv r)) = kind.rotationOrder := by
      calc
        _ = orderOf (C.groupEquiv r) := orderOf_injective B.linear hLinB _
        _ = orderOf r := orderOf_injective C.groupEquiv.toMonoidHom C.groupEquiv.injective r
        _ = orderOf (A.linear r) := (orderOf_injective A.linear hLinA r).symm
        _ = _ := hOrder
    have hKindB : B.IsReversingAffineNormalForm (C.groupEquiv r) (C.groupEquiv s) kind :=
      hK.imp C.isRotationTwoAffineNormalForm C.isOtherReversingAffineNormalForm
    exact Or.inr ⟨C.groupEquiv r, C.groupEquiv s, hrB, hsB, hOrderB, hCardB, hKindB⟩

include C in
/-- Affine-conjugate reduced actions have the same crystallographic type. -/
theorem normalForm_type_eq [Finite H] (hLinA : Injective A.linear) (hLinB : Injective B.linear)
    {kind kind' : FlatOrbifoldType} (hA : A.HasFlatOrbifoldNormalForm kind)
    (hB : B.HasFlatOrbifoldNormalForm kind') : kind = kind' :=
  B.flatOrbifoldNormalForm_unique hLinB (C.hasFlatOrbifoldNormalForm hLinA hLinB hA) hB

end MinMax.FlatTorus.AffineTorusConjugacy

namespace MinMax.FlatTorus.AffineTorusAction

open Function

variable {G : Type*} [Group G] {basis b c : LatticeBasis} (A : AffineTorusAction G basis)

private theorem translationPreimage_eq_lattice_of_linear_injective (hLin : Injective A.linear) :
    lattice basis = translationPreimage basis A.translationSubgroup := by
  refine le_antisymm (lattice_le_translationPreimage _) ?_
  intro x hx
  change (x : Torus basis) ∈ A.translationSubgroup at hx
  obtain ⟨g, hg⟩ := hx
  have h : g.toMul.val = 1 := hLin (g.toMul.property.trans (map_one A.linear).symm)
  change A.translation g.toMul.val = (x : Torus basis) at hg
  rw [h, A.translation_one] at hg
  exact (QuotientAddGroup.eq_zero_iff _).mp hg.symm

/-- An action with injective linear part already acts on its translation torus. -/
private noncomputable def pointGroupConjugacy_of_linear_injective (hLin : Injective A.linear) :
    AffineTorusConjugacy A (A.pointGroupAction (A.translationPreimage_eq_lattice_of_linear_injective hLin)) := by
  let hb := A.translationPreimage_eq_lattice_of_linear_injective hLin
  let e : G ≃* A.linear.range := MulEquiv.ofBijective A.linear.rangeRestrict
    ⟨fun _ _ h => hLin (congrArg Subtype.val h), A.linear.rangeRestrict_surjective⟩
  refine ⟨e, Homeomorph.refl _, LinearEquiv.refl ℝ _, 0, fun x => ?_, fun g q => ?_⟩
  · change (x : Torus basis) = ((x + 0 : Plane) : Torus basis)
    rw [add_zero]
  · have hId (x : Torus basis) : A.translationReductionMap hb x = x := by
      obtain ⟨v, rfl⟩ := QuotientAddGroup.mk_surjective x
      rfl
    have h := A.translationReductionMap_smul hb g q
    rw [hId, hId] at h
    exact h

/-- Every finite affine action with injective linear part has exactly one named type
on its given torus. -/
theorem exists_unique_flatOrbifoldNormalForm_of_linear_injective [Finite G] (hLin : Injective A.linear) :
    ∃! kind : FlatOrbifoldType, A.HasFlatOrbifoldNormalForm kind := by
  let _ : Finite A.linear.range := Finite.of_surjective _ A.linear.rangeRestrict_surjective
  obtain ⟨kind, hKind⟩ := A.exists_flatOrbifoldNormalForm_for_translationBasis
    (A.translationPreimage_eq_lattice_of_linear_injective hLin)
  have hA := (A.pointGroupConjugacy_of_linear_injective hLin).symm.hasFlatOrbifoldNormalForm
    Subtype.val_injective hLin hKind
  exact ⟨kind, hA, fun _ h => A.flatOrbifoldNormalForm_unique hLin h hA⟩

/-- Choosing a different basis for the translation subgroup gives the same named type. -/
theorem normalForm_type_eq_of_translationBases [Finite G]
    (hb : lattice b = translationPreimage basis A.translationSubgroup)
    (hc : lattice c = translationPreimage basis A.translationSubgroup)
    {kind kind' : FlatOrbifoldType}
    (hB : (A.pointGroupAction hb).HasFlatOrbifoldNormalForm kind)
    (hC : (A.pointGroupAction hc).HasFlatOrbifoldNormalForm kind') : kind = kind' := by
  let _ : Finite A.linear.range := Finite.of_surjective _ A.linear.rangeRestrict_surjective
  exact (A.translationBasisConjugacy hb hc).normalForm_type_eq Subtype.val_injective Subtype.val_injective hB hC

end MinMax.FlatTorus.AffineTorusAction

namespace MinMax.FlatTorus

open Set

/-- The type of a plane group is the affine normal form of its action on the
torus of its full translation lattice. -/
def EuclideanPlaneGroupHasNormalForm (Γ : Subgroup EuclideanPlaneIsometry)
    (kind : FlatOrbifoldType) : Prop :=
  ∃ (b : LatticeBasis) (hb : (lattice b).toAddSubgroup = euclideanTranslationVectors Γ),
    (euclideanPointGroupTorusAction Γ hb).HasFlatOrbifoldNormalForm kind

/-- Affine-conjugate plane groups have the same normal form. -/
theorem ConjugatesEuclideanPlaneGroups.normalForm_eq {E : Plane ≃ᵃ[ℝ] Plane}
    {Γ Δ : Subgroup EuclideanPlaneIsometry} [Finite (euclideanLinearRepresentation Δ).range]
    (h : ConjugatesEuclideanPlaneGroups E Γ Δ) {kind kind' : FlatOrbifoldType}
    (hΓ : EuclideanPlaneGroupHasNormalForm Γ kind) (hΔ : EuclideanPlaneGroupHasNormalForm Δ kind') :
    kind = kind' := by
  obtain ⟨a, ha, hA⟩ := hΓ
  obtain ⟨b, hb, hB⟩ := hΔ
  exact (h.torusConjugacy ha hb).normalForm_type_eq Subtype.val_injective Subtype.val_injective hA hB

/-- A discrete cocompact group of Euclidean plane isometries has a unique named
normal form, independent of the choice of translation basis. -/
theorem exists_unique_euclideanPlaneGroupNormalForm (Γ : Subgroup EuclideanPlaneIsometry)
    (hDiscrete : IsDiscrete (range fun g : Γ => euclideanPlaneFrameImages g.val))
    (hCompact : letI := euclideanPlaneMulAction Γ
      CompactSpace (MulAction.orbitRel.Quotient Γ Plane)) :
    ∃! kind : FlatOrbifoldType, EuclideanPlaneGroupHasNormalForm Γ kind := by
  obtain ⟨_, hFinite, b, hb, _⟩ := euclidean_crystallographic_reduction Γ hDiscrete hCompact
  let _ := hFinite
  obtain ⟨kind, hKind, _⟩ := AffineTorusAction.exists_unique_flatOrbifoldNormalForm_of_linear_injective
    (euclideanPointGroupTorusAction Γ hb) Subtype.val_injective
  have hId : ConjugatesEuclideanPlaneGroups (AffineEquiv.refl ℝ Plane) Γ Γ :=
    ⟨fun F hF => ⟨F, hF, fun _ => rfl⟩, fun F hF => ⟨F, hF, fun _ => rfl⟩⟩
  exact ⟨kind, ⟨b, hb, hKind⟩, fun _ h => hId.normalForm_eq h ⟨b, hb, hKind⟩⟩

end MinMax.FlatTorus
