import MinMax.FlatTorus.AffinePolyhedralFillingTransfer
import MinMax.FlatTorus.QuotientRelativePolyhedralEndpoints

/-! # Relative complexes from affine polyhedral lift relations -/

namespace MinMax.FlatTorus.AffineTorusAction

open Set
open scoped ENNReal

variable {G : Type*} [Group G] {basis : LatticeBasis} (A : AffineTorusAction G basis)

/-- Affine changes of lift and short segments contained in an involution mirror
give the relations on relative polyhedral one-chains. -/
noncomputable def relativePolyhedralOneRelations : AddSubgroup (TorusPolyhedralOneChainsModTwo basis) :=
  AddSubgroup.closure {x | (∃ g u, x = A.pushPolyhedralOneChainModTwo g u - u) ∨
    ∃ (g : G) (a b : Plane), LinearMap.det (A.linear g).toLinearMap < 0 ∧ g * g = 1 ∧
      A.smulHomeomorph g (a : Torus basis) = (a : Torus basis) ∧
      A.smulHomeomorph g (b : Torus basis) = (b : Torus basis) ∧
      ENNReal.ofReal (2 * ‖b - a‖) < latticeSystole basis ∧
      x = torusPolyhedralOneChainModTwo basis (torusPolyhedralSegment basis a b)}

/-- Relative mod-two one-chains presented by polyhedral lifts. -/
abbrev RelativePolyhedralOneChains := TorusPolyhedralOneChainsModTwo basis ⧸ A.relativePolyhedralOneRelations

/-- Project a polyhedral torus chain to its relative quotient class. -/
noncomputable def projectRelativePolyhedralOne :
    TorusPolyhedralOneChainsModTwo basis →+ A.RelativePolyhedralOneChains :=
  QuotientAddGroup.mk' A.relativePolyhedralOneRelations

theorem projectRelativePolyhedralOne_push (g : G) (u : TorusPolyhedralOneChainsModTwo basis) :
    A.projectRelativePolyhedralOne (A.pushPolyhedralOneChainModTwo g u) =
      A.projectRelativePolyhedralOne u :=
  QuotientAddGroup.eq_iff_sub_mem.mpr (AddSubgroup.subset_closure (Or.inl ⟨g, u, rfl⟩))

/-- A short chord along the mirror vanishes in the relative one-chain group. -/
theorem projectRelativePolyhedralOne_mirror (g : G) (a b : Plane)
    (hg : LinearMap.det (A.linear g).toLinearMap < 0) (hg₂ : g * g = 1)
    (ha : A.smulHomeomorph g (a : Torus basis) = (a : Torus basis))
    (hb : A.smulHomeomorph g (b : Torus basis) = (b : Torus basis))
    (hshort : ENNReal.ofReal (2 * ‖b - a‖) < latticeSystole basis) :
    A.projectRelativePolyhedralOne (torusPolyhedralOneChainModTwo basis (torusPolyhedralSegment basis a b)) = 0 :=
  (QuotientAddGroup.eq_zero_iff _).mpr (AddSubgroup.subset_closure (Or.inr ⟨g, a, b, hg, hg₂, ha, hb, hshort, rfl⟩))

/-- Record the mod-two endpoint count on interior orbits. -/
noncomputable def relativePolyhedralBoundaryOne : letI := A.torusMulAction
    A.RelativePolyhedralOneChains →+ (A.QuotientInteriorOrbit →₀ ZMod 2) := by
  let _ := A.torusMulAction
  let E := A.quotientRelativeEndpointOfPolyhedralLift
  refine QuotientAddGroup.lift A.relativePolyhedralOneRelations E ((AddSubgroup.closure_le _).mpr ?_)
  intro x hx
  rcases hx with ⟨g, u, rfl⟩ | ⟨g, a, b, hg, _, ha, hb, _, rfl⟩
  · change E (A.pushPolyhedralOneChainModTwo g u - u) = 0
    rw [map_sub, A.quotientRelativeEndpointOfPolyhedralLift_push, sub_self]
  · exact A.quotientRelativeEndpointOfPolyhedralLift_segment_eq_zero_of_mirrors a b
      ⟨g, hg, ha⟩ ⟨g, hg, hb⟩

@[simp] theorem relativePolyhedralBoundaryOne_project (u : TorusPolyhedralOneChainsModTwo basis) :
    letI := A.torusMulAction
    A.relativePolyhedralBoundaryOne (A.projectRelativePolyhedralOne u) =
      A.quotientRelativeEndpointOfPolyhedralLift u := rfl

/-- Affine changes of lift and even coefficients give the relations on
relative polyhedral fillings. -/
noncomputable def relativePolyhedralTwoRelations : AddSubgroup (torusPolyhedralDensities basis) :=
  AddSubgroup.closure {v | (∃ w, v = w + w) ∨ ∃ g w, v = A.pushPolyhedralFilling g w - w}

/-- Relative mod-two two-chains presented by polyhedral density lifts. -/
abbrev RelativePolyhedralTwoChains := torusPolyhedralDensities basis ⧸ A.relativePolyhedralTwoRelations

/-- Project a polyhedral torus filling to its relative quotient class. -/
noncomputable def projectRelativePolyhedralTwo :
    torusPolyhedralDensities basis →+ A.RelativePolyhedralTwoChains :=
  QuotientAddGroup.mk' A.relativePolyhedralTwoRelations

/-- The relative boundary of a polyhedral filling is the class of the
boundary of its chosen lift. -/
noncomputable def relativePolyhedralBoundaryTwo : A.RelativePolyhedralTwoChains →+ A.RelativePolyhedralOneChains := by
  let M := torusPolyhedralOneChainModTwo basis
  let B := torusPolyhedralBoundary basis
  let F := A.projectRelativePolyhedralOne.comp (M.comp B)
  refine QuotientAddGroup.lift A.relativePolyhedralTwoRelations F ((AddSubgroup.closure_le _).mpr ?_)
  intro v hv
  rcases hv with ⟨w, rfl⟩ | ⟨g, w, rfl⟩
  · change A.projectRelativePolyhedralOne (M (B (w + w))) = 0
    rw [map_add, map_add, add_self_torusPolyhedralOneChainsModTwo, map_zero]
  · change A.projectRelativePolyhedralOne (M (B (A.pushPolyhedralFilling g w - w))) = 0
    rw [map_sub, ← A.pushPolyhedralOneChain_boundary, map_sub, ← A.pushPolyhedralOneChainModTwo_mk,
      map_sub, A.projectRelativePolyhedralOne_push, sub_self]

@[simp] theorem relativePolyhedralBoundaryTwo_project (v : torusPolyhedralDensities basis) :
    A.relativePolyhedralBoundaryTwo (A.projectRelativePolyhedralTwo v) =
      A.projectRelativePolyhedralOne (torusPolyhedralOneChainModTwo basis (torusPolyhedralBoundary basis v)) := rfl

/-- Relative polyhedral boundary squares to zero. -/
@[simp] theorem relativePolyhedralBoundaryOne_boundaryTwo (v : A.RelativePolyhedralTwoChains) :
    letI := A.torusMulAction
    A.relativePolyhedralBoundaryOne (A.relativePolyhedralBoundaryTwo v) = 0 := by
  let _ := A.torusMulAction
  obtain ⟨w, rfl⟩ := QuotientAddGroup.mk_surjective v
  change A.relativePolyhedralBoundaryOne (A.relativePolyhedralBoundaryTwo (A.projectRelativePolyhedralTwo w)) = 0
  rw [A.relativePolyhedralBoundaryTwo_project, A.relativePolyhedralBoundaryOne_project]
  change A.projectRelativeEndpoints (torusPolyhedralEndpointModTwo basis
    (torusPolyhedralOneChainModTwo basis (torusPolyhedralBoundary basis w))) = 0
  rw [← torusPolyhedralBoundaryInclusion_boundaryModTwo,
    torusPolyhedralEndpointModTwo_boundaryInclusion, map_zero]

/-- A short mirror chord closes a polygonal path for relative filling. The
projected fan has a lift with the usual radius-times-length area bound. -/
theorem exists_relativePolyhedralFilling_polygonalPath_on_mirror (g : G)
    (hg : LinearMap.det (A.linear g).toLinearMap < 0) (hg₂ : g * g = 1)
    (v : ℕ → Plane) (n : ℕ) {r : ℝ} (hr : ∀ i < n, ‖v i - v 0‖ ≤ r)
    (hStart : A.smulHomeomorph g (v 0 : Torus basis) = (v 0 : Torus basis))
    (hEnd : A.smulHomeomorph g (v n : Torus basis) = (v n : Torus basis))
    (hshort : ENNReal.ofReal (2 * ‖v n - v 0‖) < latticeSystole basis) :
    ∃ u : torusPolyhedralDensities basis,
      A.relativePolyhedralBoundaryTwo (A.projectRelativePolyhedralTwo u) =
        A.projectRelativePolyhedralOne (torusPolyhedralOneChainModTwo basis
          (∑ i ∈ Finset.range n, torusPolyhedralSegment basis (v i) (v (i + 1)))) ∧
      ‖u.val‖ ≤ (r / 2) * ∑ i ∈ Finset.range n, ‖v (i + 1) - v i‖ := by
  obtain ⟨u, hu, hArea⟩ := exists_polyhedralFilling_polygonalPath_sub_chord (basis := basis) v n hr
  refine ⟨u, ?_, hArea⟩
  rw [A.relativePolyhedralBoundaryTwo_project, hu, map_sub, map_sub,
    A.projectRelativePolyhedralOne_mirror g _ _ hg hg₂ hStart hEnd hshort, sub_zero]

variable [Fintype G]

/-- Sum a relative polyhedral one-chain over the affine lifts. -/
noncomputable def relativePolyhedralTransferOne :
    A.RelativePolyhedralOneChains →+ TorusPolyhedralOneChainsModTwo basis := by
  let T : TorusPolyhedralOneChainsModTwo basis →+ TorusPolyhedralOneChainsModTwo basis :=
    ∑ g : G, A.pushPolyhedralOneChainModTwo g
  have hT (x) : T x = A.orbitPolyhedralTransfer x := by
    simp only [T, AddMonoidHom.finsetSum_apply, orbitPolyhedralTransfer]
  refine QuotientAddGroup.lift A.relativePolyhedralOneRelations T ((AddSubgroup.closure_le _).mpr ?_)
  intro x hx
  rcases hx with ⟨g, u, rfl⟩ | ⟨g, a, b, hg, hg₂, ha, hb, hshort, rfl⟩
  · change T (A.pushPolyhedralOneChainModTwo g u - u) = 0
    rw [map_sub, hT, hT]
    apply sub_eq_zero.mpr
    simp only [orbitPolyhedralTransfer, ← A.pushPolyhedralOneChainModTwo_mul]
    exact Equiv.sum_comp (Equiv.mulRight g) (fun k => A.pushPolyhedralOneChainModTwo k u)
  · have hne : g ≠ 1 := by
      rintro rfl
      rw [map_one] at hg
      change LinearMap.det (LinearMap.id : Plane →ₗ[ℝ] Plane) < 0 at hg
      rw [LinearMap.det_id] at hg
      exact (not_lt_of_ge zero_le_one) hg
    change T (torusPolyhedralOneChainModTwo basis (torusPolyhedralSegment basis a b)) = 0
    rw [hT]
    exact A.orbitPolyhedralTransfer_eq_zero_of_mirror_segment g hne hg₂ a b ha hb hshort

@[simp] theorem relativePolyhedralTransferOne_project (u : TorusPolyhedralOneChainsModTwo basis) :
    A.relativePolyhedralTransferOne (A.projectRelativePolyhedralOne u) = A.orbitPolyhedralTransfer u := by
  change (∑ g : G, A.pushPolyhedralOneChainModTwo g) u = _
  simp only [AddMonoidHom.finsetSum_apply, orbitPolyhedralTransfer]

/-- The relative filling boundary transfers to the torus boundary of the
orbit sum of a chosen filling lift. -/
theorem relativePolyhedralTransferOne_boundaryTwo_project (v : torusPolyhedralDensities basis) :
    A.relativePolyhedralTransferOne (A.relativePolyhedralBoundaryTwo (A.projectRelativePolyhedralTwo v)) =
      torusPolyhedralOneChainModTwo basis (torusPolyhedralBoundary basis (A.orbitPolyhedralFillingLift v)) := by
  rw [A.relativePolyhedralBoundaryTwo_project, A.relativePolyhedralTransferOne_project,
    A.orbitPolyhedralTransfer_mk, A.boundary_orbitPolyhedralFillingLift]

end MinMax.FlatTorus.AffineTorusAction
