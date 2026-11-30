import MinMax.FlatTorus.CenteredReflectionQuotient
import MinMax.FlatTorus.HexagonalAffineQuotient
import MinMax.FlatTorus.SquareAffineQuotient
import MinMax.FlatTorus.TriangularAffineQuotient

/-!
# Underlying surfaces for reversing point groups

The rotation subgroup of the reduced action is cyclic. A reversing
point group with no nonidentity rotations gives one of the three
reflection quotients. Orders three, four and six give disks.
-/

namespace MinMax.FlatTorus.AffineTorusAction

open Metric Set

variable {G : Type*} [Group G] [Finite G] {basis : LatticeBasis} (A : AffineTorusAction G basis)

/-- A generator of the rotation subgroup, regarded as an element of the full point group. -/
theorem exists_pointGroup_rotation_generator :
    ∃ r : A.linear.range, 0 < LinearMap.det r.val.toLinearMap ∧
      orderOf r.val = Nat.card (rotationSubgroup A.linear.range) ∧
      ∀ k : A.linear.range, 0 < LinearMap.det k.val.toLinearMap → k ∈ Subgroup.zpowers r := by
  let H := A.linear.range
  let K := rotationSubgroup H
  let _ : IsCyclic K := A.finite_linear_pointGroup_rotations.1
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := K)
  let i : K →* H := Subgroup.inclusion (show K ≤ H from inf_le_left)
  let r := i g
  have hr : 0 < LinearMap.det r.val.toLinearMap := (mem_rotationSubgroup_iff.mp g.property).2
  have hOrder : orderOf r.val = Nat.card K :=
    (orderOf_injective K.subtype Subtype.val_injective g).trans (orderOf_eq_card_of_forall_mem_zpowers hg)
  refine ⟨r, hr, hOrder, fun k hk => ?_⟩
  let k' : K := ⟨k.val, mem_rotationSubgroup_iff.mpr ⟨k.property, hk⟩⟩
  have hMem : k ∈ (Subgroup.zpowers g).map i := ⟨k', hg k', Subtype.ext rfl⟩
  rwa [MonoidHom.map_zpowers] at hMem

/-- A reversing point group with trivial rotation subgroup gives an
annulus, a Klein bottle, or a Möbius band after removing translations. -/
theorem reversingPointGroup_surface_of_rotationCard_one {b : LatticeBasis}
    (hb : lattice b = translationPreimage basis A.translationSubgroup)
    (s : A.linear.range) (hs : LinearMap.det s.val.toLinearMap < 0)
    (hCard : Nat.card (rotationSubgroup A.linear.range) = 1) :
    letI := A.torusMulAction
    Nonempty (TorusOrbit G basis ≃ₜ UnitAddCircle × Icc (0 : ℝ) (1 / 2)) ∨
      Nonempty (TorusOrbit G basis ≃ₜ KleinBottle) ∨ Nonempty (TorusOrbit G basis ≃ₜ MobiusBand) := by
  let _ := A.torusMulAction
  let H := A.linear.range
  let K := rotationSubgroup H
  let B := A.pointGroupAction hb
  let _ := B.torusMulAction
  have hK (x : Plane ≃ₗᵢ[ℝ] Plane) (hx : x ∈ K) : x = 1 :=
    congrArg Subtype.val ((Nat.card_eq_one_iff_unique.mp hCard).1.elim (⟨x, hx⟩ : K) 1)
  have hH (k : H) : k = 1 ∨ k = s := by
    have hk : k.val ∈ (H : Set (Plane ≃ₗᵢ[ℝ] Plane)) := k.property
    rw [pointGroup_eq_rotations_union_reflection_coset H s hs] at hk
    rcases hk with h | ⟨x, hx, he⟩
    · exact Or.inl (Subtype.ext (hK _ h))
    · have h := hK x hx
      change s.val * x = k.val at he
      rw [h, mul_one] at he
      exact Or.inr (Subtype.ext he.symm)
  let e := A.translationReducedOrbitHomeomorph hb
  rcases B.twoElementReversingQuotient_topology s hH hs with h | h | h
  · obtain ⟨F⟩ := h
    exact Or.inl ⟨e.trans F⟩
  · obtain ⟨F⟩ := h
    exact Or.inr (Or.inl ⟨e.trans F⟩)
  · obtain ⟨F⟩ := h
    exact Or.inr (Or.inr ⟨e.trans F⟩)

/-- The disk classification for rotation orders three, four and six
applies directly to the order of the translation-reduced point group. -/
theorem reversingPointGroup_surface_of_rotationCard_three_four_six {b : LatticeBasis}
    (hb : lattice b = translationPreimage basis A.translationSubgroup)
    (s : A.linear.range) (hs : LinearMap.det s.val.toLinearMap < 0)
    (hCard : Nat.card (rotationSubgroup A.linear.range) ∈ ({3, 4, 6} : Finset ℕ)) :
    letI := A.torusMulAction
    Nonempty (TorusOrbit G basis ≃ₜ closedBall (0 : ℂ) 1) := by
  let _ := A.torusMulAction
  obtain ⟨r, hr, hOrder, hGen⟩ := A.exists_pointGroup_rotation_generator
  simp only [Finset.mem_insert, Finset.mem_singleton] at hCard
  rcases hCard with h | h | h
  · exact A.threeRotationPointGroupDihedralQuotient_topology hb r s hr (hOrder.trans h) hs hGen
  · exact A.fourRotationPointGroupDihedralQuotient_topology hb r s hr (hOrder.trans h) hs hGen
  · exact A.sixRotationPointGroupDihedralQuotient_topology hb r s hr (hOrder.trans h) hs hGen

end MinMax.FlatTorus.AffineTorusAction
