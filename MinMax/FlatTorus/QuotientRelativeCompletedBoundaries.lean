import MinMax.FlatTorus.QuotientRelativePolyhedralFlatNorm
import MinMax.FlatTorus.TorusAmbientZeroComponent

/-! # Transfers of completed relative polyhedral boundaries -/

namespace MinMax.FlatTorus.AffineTorusAction

open Set Topology UniformSpace

variable {G : Type*} [Group G] [Fintype G] {basis : LatticeBasis} (A : AffineTorusAction G basis)

attribute [local instance] torusAmbientPolyhedralFlatGroup

@[simp] theorem relativePolyhedralTransferOneCompletion_coe (x : A.RelativePolyhedralOneChains) :
    A.relativePolyhedralTransferOneCompletion (↑x : Completion A.RelativePolyhedralOneChains) =
      (A.relativePolyhedralTransferOne x : TorusAmbientFlatChains basis) :=
  NormedAddGroupHom.completion_coe _ x

/-- Every completed relative chain transfers to an affine-fixed ambient chain. -/
theorem pushAmbientFlatChain_relativePolyhedralTransferOneCompletion (g : G)
    (x : Completion A.RelativePolyhedralOneChains) :
    A.pushAmbientFlatChain g (A.relativePolyhedralTransferOneCompletion x) =
      A.relativePolyhedralTransferOneCompletion x := by
  let F := A.relativePolyhedralTransferOneCompletion
  refine Completion.induction_on x (isClosed_eq ((A.pushAmbientFlatChain g).continuous.comp F.continuous)
    F.continuous) ?_
  intro y
  obtain ⟨u, rfl⟩ := QuotientAddGroup.mk_surjective y
  change A.pushAmbientFlatChain g (F (A.projectRelativePolyhedralOne u)) =
    F (A.projectRelativePolyhedralOne u)
  simp only [F, A.relativePolyhedralTransferOneCompletion_coe, A.relativePolyhedralTransferOne_project,
    A.pushAmbientFlatChain_coe, A.pushPolyhedralOneChainModTwo_orbitPolyhedralTransfer]

/-- Close the polyhedral relative boundaries in the relative flat completion. -/
def completedRelativePolyhedralBoundaries : Set (Completion A.RelativePolyhedralOneChains) :=
  closure (range fun v : A.RelativePolyhedralTwoChains =>
    (A.relativePolyhedralBoundaryTwo v : Completion A.RelativePolyhedralOneChains))

/-- The transfer of a completed relative polyhedral boundary belongs to the
closed ambient torus boundary subgroup. -/
theorem relativePolyhedralTransferOneCompletion_mem_torusAmbientBoundarySubgroup
    {x : Completion A.RelativePolyhedralOneChains} (hx : x ∈ A.completedRelativePolyhedralBoundaries) :
    A.relativePolyhedralTransferOneCompletion x ∈ torusAmbientBoundarySubgroup basis := by
  let P := (torusAmbientBoundarySubgroup basis : Set (TorusAmbientFlatChains basis))
  let T := A.relativePolyhedralTransferOneCompletion
  have hP : IsClosed P := isClosed_closure
  refine closure_minimal ?_ (hP.preimage T.continuous) hx
  rintro _ ⟨v, rfl⟩
  obtain ⟨u, rfl⟩ := QuotientAddGroup.mk_surjective v
  change T (A.relativePolyhedralBoundaryTwo (A.projectRelativePolyhedralTwo u)) ∈ P
  rw [show T (A.relativePolyhedralBoundaryTwo (A.projectRelativePolyhedralTwo u)) =
      (torusPolyhedralOneChainModTwo basis (torusPolyhedralBoundary basis (A.orbitPolyhedralFillingLift u)) :
        TorusAmbientFlatChains basis) by
    rw [A.relativePolyhedralTransferOneCompletion_coe, A.relativePolyhedralTransferOne_boundaryTwo_project]]
  apply subset_closure
  refine ⟨torusPolyhedralBoundaryModTwo basis (A.orbitPolyhedralFillingLift u), ?_⟩
  change ((torusPolyhedralBoundaryInclusion basis
      (torusPolyhedralBoundaryModTwo basis (A.orbitPolyhedralFillingLift u))) : TorusAmbientFlatChains basis) = _
  rw [torusPolyhedralBoundaryInclusion_boundaryModTwo]

end MinMax.FlatTorus.AffineTorusAction
