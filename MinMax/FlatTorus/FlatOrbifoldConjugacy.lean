import MinMax.FlatTorus.QuotientConePoints
import MinMax.FlatTorus.Winding
import Mathlib.Topology.Homeomorph.Quotient

/-! # Invariants of affine torus conjugacy -/

namespace MinMax.FlatTorus

open Function Set

variable {G H : Type*} [Group G] [Group H] {a b : LatticeBasis}

/-- An equivariant torus homeomorphism induced by an affine change of coordinates
on the covering planes. -/
structure AffineTorusConjugacy (A : AffineTorusAction G a) (B : AffineTorusAction H b) where
  groupEquiv : G ≃* H
  torusHomeomorph : Torus a ≃ₜ Torus b
  linearChange : Plane ≃ₗ[ℝ] Plane
  originImage : Plane
  apply_coe : ∀ x : Plane, torusHomeomorph (x : Torus a) = ((linearChange x + originImage : Plane) : Torus b)
  equivariant : ∀ g x, torusHomeomorph (A.torusMulAction.smul g x) = B.torusMulAction.smul (groupEquiv g) (torusHomeomorph x)

namespace AffineTorusConjugacy

variable {A : AffineTorusAction G a} {B : AffineTorusAction H b} (C : AffineTorusConjugacy A B)

private theorem add_coe (x : Plane) (q : Torus a) :
    C.torusHomeomorph ((x : Torus a) + q) = (C.linearChange x : Torus b) + C.torusHomeomorph q := by
  obtain ⟨y, rfl⟩ := QuotientAddGroup.mk_surjective q
  rw [← QuotientAddGroup.mk_add, C.apply_coe, C.apply_coe, map_add, add_assoc, QuotientAddGroup.mk_add]

/-- A conjugacy intertwines the linear parts on the plane. -/
theorem linear_intertwines (g : G) :
    C.linearChange.toLinearMap * (A.linear g).toLinearMap =
      (B.linear (C.groupEquiv g)).toLinearMap * C.linearChange.toLinearMap := by
  let L := C.linearChange.toLinearMap * (A.linear g).toLinearMap
  let M := (B.linear (C.groupEquiv g)).toLinearMap * C.linearChange.toLinearMap
  let p : Plane → Torus b := fun x => x
  have hConst : C.torusHomeomorph (A.translation g) =
      B.torusMulAction.smul (C.groupEquiv g) (C.torusHomeomorph 0) := by
    have h := C.equivariant g 0
    change C.torusHomeomorph (A.linearTorus g 0 + A.translation g) = _ at h
    simpa only [map_zero, zero_add] using h
  have hProjection : p ∘ L = p ∘ M := by
    funext x
    have hA : A.torusMulAction.smul g (x : Torus a) =
        ((A.linear g x : Plane) : Torus a) + A.translation g := by
      change A.linearTorus g (x : Torus a) + A.translation g = _
      rw [AffineTorusAction.linearTorus, mapTorus_coe]
      rfl
    have hB (v : Plane) (q : Torus b) :
        B.torusMulAction.smul (C.groupEquiv g) ((v : Torus b) + q) =
          ((B.linear (C.groupEquiv g) v : Plane) : Torus b) + B.torusMulAction.smul (C.groupEquiv g) q := by
      let h := C.groupEquiv g
      change B.linearTorus h ((v : Torus b) + q) + B.translation h =
        ((B.linear h v : Plane) : Torus b) + (B.linearTorus h q + B.translation h)
      have hv : B.linearTorus h (v : Torus b) = ((B.linear h v : Plane) : Torus b) := by
        rw [AffineTorusAction.linearTorus, mapTorus_coe]
        rfl
      rw [map_add, hv, add_assoc]
    have h := C.equivariant g (x : Torus a)
    rw [hA, C.add_coe, hConst] at h
    have hx : C.torusHomeomorph (x : Torus a) = (C.linearChange x : Torus b) + C.torusHomeomorph 0 := by
      simpa only [add_zero] using C.add_coe x 0
    rw [hx, hB] at h
    exact add_right_cancel h
  have he := (torusProjection_isAddQuotientCoveringMap b).isCoveringMap.eq_of_comp_eq
    L.continuous_of_finiteDimensional M.continuous_of_finiteDimensional hProjection 0 (by rw [map_zero, map_zero])
  exact LinearMap.ext (congrFun he)

/-- The orientation character is preserved by affine conjugacy. -/
theorem det_eq (g : G) :
    LinearMap.det (A.linear g).toLinearMap = LinearMap.det (B.linear (C.groupEquiv g)).toLinearMap := by
  have h := congrArg LinearMap.det (C.linear_intertwines g)
  rw [map_mul, map_mul, mul_comm _ (LinearMap.det C.linearChange.toLinearMap)] at h
  exact mul_left_cancel₀ C.linearChange.isUnit_det'.ne_zero h

/-- Affine conjugacy preserves the full group of stabilizers at corresponding points. -/
def stabilizerEquiv (x : Torus a) :
    letI := A.torusMulAction
    letI := B.torusMulAction
    MulAction.stabilizer G x ≃* MulAction.stabilizer H (C.torusHomeomorph x) := by
  let _ := A.torusMulAction
  let _ := B.torusMulAction
  let e : MulAction.stabilizer G x ≃ MulAction.stabilizer H (C.torusHomeomorph x) :=
    C.groupEquiv.toEquiv.subtypeEquiv (fun g => by
      change g ∈ MulAction.stabilizer G x ↔ C.groupEquiv g ∈ MulAction.stabilizer H (C.torusHomeomorph x)
      rw [MulAction.mem_stabilizer_iff, MulAction.mem_stabilizer_iff]
      constructor
      · intro h
        exact (C.equivariant g x).symm.trans (congrArg C.torusHomeomorph h)
      · intro h
        exact C.torusHomeomorph.injective ((C.equivariant g x).trans h))
  exact { e with map_mul' := fun _ _ => Subtype.ext (map_mul C.groupEquiv _ _) }

include C in
/-- The orientation-preserving point group has invariant cardinality. -/
theorem positiveLinearPart_card_eq :
    Nat.card {g : G // 0 < LinearMap.det (A.linear g).toLinearMap} =
      Nat.card {h : H // 0 < LinearMap.det (B.linear h).toLinearMap} := by
  let e : {g : G // 0 < LinearMap.det (A.linear g).toLinearMap} ≃
      {h : H // 0 < LinearMap.det (B.linear h).toLinearMap} :=
    Equiv.subtypeEquiv C.groupEquiv.toEquiv (fun g => by
      change 0 < LinearMap.det (A.linear g).toLinearMap ↔ 0 < LinearMap.det (B.linear (C.groupEquiv g)).toLinearMap
      rw [C.det_eq])
  exact Nat.card_congr e

/-- The equivariant homeomorphism descends to the two orbit spaces. -/
def orbitHomeomorph : letI := A.torusMulAction
    letI := B.torusMulAction
    TorusOrbit G a ≃ₜ TorusOrbit H b := by
  let _ := A.torusMulAction
  let _ := B.torusMulAction
  apply Homeomorph.Quotient.congr C.torusHomeomorph
  intro x y
  constructor
  · rintro ⟨g, hg⟩
    exact ⟨C.groupEquiv g, (C.equivariant g y).symm.trans (congrArg C.torusHomeomorph hg)⟩
  · rintro ⟨h, hh⟩
    obtain ⟨g, rfl⟩ := C.groupEquiv.surjective h
    exact ⟨g, C.torusHomeomorph.injective ((C.equivariant g y).trans hh)⟩

/-- The homeomorphism of orbit spaces sends mirror points to mirror points. -/
theorem image_quotientMirrorLocus : letI := A.torusMulAction
    letI := B.torusMulAction
    C.orbitHomeomorph '' A.quotientMirrorLocus = B.quotientMirrorLocus := by
  let _ := A.torusMulAction
  let _ := B.torusMulAction
  change C.orbitHomeomorph '' (torusOrbitProjection G a '' A.reversingFixedPoints) =
    torusOrbitProjection H b '' B.reversingFixedPoints
  rw [image_image]
  change (fun x => torusOrbitProjection H b (C.torusHomeomorph x)) '' A.reversingFixedPoints = _
  rw [← image_image]
  congr 1
  ext y
  obtain ⟨x, rfl⟩ := C.torusHomeomorph.surjective y
  rw [C.torusHomeomorph.injective.mem_set_image]
  change (∃ g : G, LinearMap.det (A.linear g).toLinearMap < 0 ∧ g • x = x) ↔
    ∃ h : H, LinearMap.det (B.linear h).toLinearMap < 0 ∧ h • C.torusHomeomorph x = C.torusHomeomorph x
  constructor
  · rintro ⟨g, hDet, hFix⟩
    exact ⟨C.groupEquiv g, C.det_eq g ▸ hDet,
      (C.equivariant g x).symm.trans (congrArg C.torusHomeomorph hFix)⟩
  · rintro ⟨h, hDet, hFix⟩
    obtain ⟨g, rfl⟩ := C.groupEquiv.surjective h
    exact ⟨g, (C.det_eq g).symm ▸ hDet,
      C.torusHomeomorph.injective ((C.equivariant g x).trans hFix)⟩

end AffineTorusConjugacy

end MinMax.FlatTorus
