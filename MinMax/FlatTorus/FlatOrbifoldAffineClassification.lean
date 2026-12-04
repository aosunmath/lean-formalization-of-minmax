import MinMax.FlatTorus.FlatOrbifoldEquivariantAffineAverage
import MinMax.FlatTorus.FlatOrbifoldSameTypeConjugacy
import MinMax.FlatTorus.FlatOrbifoldTypeInvariant

/-! # Classification of reduced torus actions and plane groups up to affine conjugacy -/

namespace MinMax.FlatTorus

open Function

variable {G H : Type*} [Group G] [Group H] {a b : LatticeBasis}
  {A : AffineTorusAction G a} {B : AffineTorusAction H b}

/-- An equivariant homeomorphism of tori carrying finite affine actions can
be replaced by an affine conjugacy with the same group isomorphism. -/
theorem exists_affineTorusConjugacy_of_equivariantHomeomorph [Finite G]
    (γ : G ≃* H) (e : Torus a ≃ₜ Torus b)
    (he : ∀ g x, e (A.torusMulAction.smul g x) = B.torusMulAction.smul (γ g) (e x)) :
    ∃ C : AffineTorusConjugacy A B, C.groupEquiv = γ := by
  obtain ⟨d, hd⟩ := exists_equivariantDiscrepancyAverage_fixed A B γ e he
  let L := torusHomeomorphLinearEquiv e
  let E := AffineEquiv.ofLinearEquiv L (0 : Plane) d
  have hLat (v : Plane) : v ∈ lattice a ↔ E.linear v ∈ lattice b := by
    change v ∈ lattice a ↔ L v ∈ lattice b
    constructor
    · intro hv
      let z : lattice a := ⟨v, hv⟩
      change torusHomeomorphLinearEquiv e (z : Plane) ∈ lattice b
      rw [torusHomeomorphLinearEquiv_apply_lattice]
      exact (torusHomeomorphPeriodEquiv e z).property
    · intro hv
      obtain ⟨z, hZ⟩ := (torusHomeomorphPeriodEquiv e).surjective ⟨L v, hv⟩
      have hz : L (z : Plane) = L v :=
        (torusHomeomorphLinearEquiv_apply_lattice e z).trans (congrArg Subtype.val hZ)
      exact L.injective hz ▸ z.property
  let U := torusHomeomorphOfAffineEquiv E hLat
  have hE (x : Plane) : E x = L x + d := by simp [E]
  refine ⟨⟨γ, U, L, d, fun x => ?_, fun g q => ?_⟩, rfl⟩
  · change torusHomeomorphOfAffineEquiv E hLat (x : Torus a) = ((L x + d : Plane) : Torus b)
    rw [torusHomeomorphOfAffineEquiv_apply_coe, hE]
  · obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective q
    have hA : (A.planeLift g x : Torus a) = A.torusMulAction.smul g (x : Torus a) := A.planeLift_coe g x
    have hB : (B.planeLift (γ g) (E x) : Torus b) =
        B.torusMulAction.smul (γ g) (E x : Torus b) := B.planeLift_coe (γ g) (E x)
    have hU (y : Plane) : U (y : Torus a) = (E y : Torus b) :=
      torusHomeomorphOfAffineEquiv_apply_coe E hLat y
    rw [← hA, hU, hU, ← hB]
    let F := torusHomeomorphLift e
    let w := F (A.planeLift g 0) - (B.linear (γ g) (F 0) + B.translationLift (γ g))
    have hLift : F (A.planeLift g x) = B.linear (γ g) (F x) + B.translationLift (γ g) + w :=
      torusHomeomorphLift_planeLift A B γ e he g x
    have hW : (w : Torus b) = 0 := by
      change ((F (A.planeLift g 0) - B.planeLift (γ g) (F 0) : Plane) : Torus b) = 0
      rw [QuotientAddGroup.mk_sub]
      apply sub_eq_zero.mpr
      change (torusHomeomorphLift e (A.planeLift g 0) : Torus b) =
        (B.planeLift (γ g) (torusHomeomorphLift e 0) : Torus b)
      rw [torusHomeomorphLift_coe, A.planeLift_coe, B.planeLift_coe, torusHomeomorphLift_coe]
      exact he g (0 : Torus a)
    have hD := torusHomeomorphDiscrepancy_planeLift A B γ e he g x
    have hc : equivariantDiscrepancyDefect A B γ e g =
        F (A.planeLift g x) - L (A.planeLift g x) - B.linear (γ g) (F x - L x) := by
      change equivariantDiscrepancyDefect A B γ e g =
        torusHomeomorphDiscrepancy e (A.planeLift g x) - B.linear (γ g) (torusHomeomorphDiscrepancy e x)
      rw [hD]
      abel
    have hPlane : E (A.planeLift g x) = B.planeLift (γ g) (E x) + w := by
      rw [hE, show E x = L x + d from hE x]
      change L (A.planeLift g x) + d = (B.linear (γ g) (L x + d) + B.translationLift (γ g)) + w
      calc
        L (A.planeLift g x) + d =
            L (A.planeLift g x) + (B.linear (γ g) d + equivariantDiscrepancyDefect A B γ e g) :=
          congrArg (fun u : Plane => L (A.planeLift g x) + u) (hd g).symm
        _ = _ := by
          rw [hc, hLift, map_sub, map_add]
          abel
    rw [hPlane, QuotientAddGroup.mk_add, hW, add_zero]

/-- Equal named types imply affine conjugacy for finite reduced torus actions. -/
theorem AffineTorusAction.nonempty_affineTorusConjugacy_of_same_normalForm [Finite G] [Finite H]
    (hLinA : Injective A.linear) (hLinB : Injective B.linear) {kind : FlatOrbifoldType}
    (hA : A.HasFlatOrbifoldNormalForm kind) (hB : B.HasFlatOrbifoldNormalForm kind) :
    Nonempty (AffineTorusConjugacy A B) := by
  obtain ⟨γ, e, he⟩ := AffineTorusAction.exists_equivariantHomeomorph_of_same_normalForm hLinA hLinB hA hB
  obtain ⟨C, _⟩ := exists_affineTorusConjugacy_of_equivariantHomeomorph γ e he
  exact ⟨C⟩

/-- For plane groups with finite point groups, equality of named types is
equivalent to affine conjugacy. -/
theorem euclideanPlaneGroups_affinelyConjugate_iff_same_normalForm
    {Γ Δ : Subgroup EuclideanPlaneIsometry} [Finite (euclideanLinearRepresentation Γ).range]
    [Finite (euclideanLinearRepresentation Δ).range] {kind kind' : FlatOrbifoldType}
    (hΓ : EuclideanPlaneGroupHasNormalForm Γ kind) (hΔ : EuclideanPlaneGroupHasNormalForm Δ kind') :
    (∃ E : Plane ≃ᵃ[ℝ] Plane, ConjugatesEuclideanPlaneGroups E Γ Δ) ↔ kind = kind' := by
  constructor
  · rintro ⟨E, hE⟩
    exact hE.normalForm_eq hΓ hΔ
  · rintro rfl
    obtain ⟨a, ha, hA⟩ := hΓ
    obtain ⟨b, hb, hB⟩ := hΔ
    obtain ⟨C⟩ := AffineTorusAction.nonempty_affineTorusConjugacy_of_same_normalForm
      Subtype.val_injective Subtype.val_injective hA hB
    exact ⟨C.planeEquiv, C.conjugates_originalPlaneGroups⟩

end MinMax.FlatTorus
