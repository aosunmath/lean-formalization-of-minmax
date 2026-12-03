import MinMax.FlatTorus.AffineRectifiableCycleTransfer
import MinMax.FlatTorus.QuotientRelativeBoundaryMass
import MinMax.FlatTorus.QuotientRelativeEndpointCompletion
import MinMax.FlatTorus.QuotientRelativeTransferCycles

/-! # Rectifiable torus representatives of transferred relative cycles -/

namespace MinMax.FlatTorus.AffineTorusAction

open MeasureTheory Set Topology UniformSpace

variable {G : Type*} [Group G] [Fintype G] {basis : LatticeBasis} (A : AffineTorusAction G basis)

attribute [local instance] torusAmbientPolyhedralFlatGroup

private noncomputable def relativePolyhedralEndpointTransferNormed :
    NormedAddGroupHom A.RelativePolyhedralEndpointGroup (TorusPolyhedralEndpointGroup basis) := by
  let _ := A.torusMulAction
  let T := A.relativePolyhedralTransferOne.mkNormedAddGroupHom (Fintype.card G)
    A.norm_relativePolyhedralTransferOne_le
  refine NormedAddGroupHom.lift A.relativePolyhedralBoundaryOne.ker
    ((torusPolyhedralEndpointQuotientNormed basis).comp T) ?_
  intro u hu
  obtain ⟨v, hv⟩ := QuotientAddGroup.mk_surjective u
  change A.projectRelativePolyhedralOne v = u at hv
  have hV : A.quotientRelativeEndpointOfPolyhedralLift v = 0 := by
    rw [← A.relativePolyhedralBoundaryOne_project, hv]
    exact hu
  change (A.relativePolyhedralTransferOne u : TorusPolyhedralEndpointGroup basis) = 0
  apply (QuotientAddGroup.eq_zero_iff _).mpr
  change torusPolyhedralEndpointModTwo basis (A.relativePolyhedralTransferOne u) = 0
  rw [← hv, A.relativePolyhedralTransferOne_project]
  exact A.torusPolyhedralEndpoint_orbitPolyhedralTransfer_eq_zero v hV

/-- A bounded transfer on completed relative endpoints, retaining the interior
orbit coefficients used by the relative endpoint operator. -/
noncomputable def relativeEndpointTransferCompletion :
    NormedAddGroupHom (Completion A.RelativePolyhedralEndpointGroup) (TorusEndpointFlatChains basis) :=
  A.relativePolyhedralEndpointTransferNormed.completion

/-- Taking the ambient endpoint after transfer factors through the completed relative endpoint. -/
theorem relativeEndpointTransferCompletion_apply (x : Completion A.RelativePolyhedralOneChains) :
    A.relativeEndpointTransferCompletion (A.relativeEndpointCompletion x) =
      torusAmbientEndpoint basis (A.relativePolyhedralTransferOneCompletion x) := by
  let _ := A.torusMulAction
  let F := A.relativeEndpointTransferCompletion.comp A.relativeEndpointCompletion
  let T := (torusAmbientEndpoint basis).comp A.relativePolyhedralTransferOneCompletion
  change F x = T x
  refine Completion.induction_on x (isClosed_eq F.continuous T.continuous) ?_
  intro u
  change A.relativeEndpointTransferCompletion (A.relativeEndpointCompletion (u : Completion A.RelativePolyhedralOneChains)) =
    torusAmbientEndpoint basis (A.relativePolyhedralTransferOneCompletion (u : Completion A.RelativePolyhedralOneChains))
  rw [relativeEndpointCompletion, NormedAddGroupHom.completion_coe, relativeEndpointTransferCompletion,
    NormedAddGroupHom.completion_coe, A.relativePolyhedralTransferOneCompletion_coe, torusAmbientEndpoint,
    NormedAddGroupHom.completion_coe]
  rfl

/-- The transfer of a completed relative quotient cycle is a closed ambient torus cycle. -/
theorem torusAmbientEndpoint_relativePolyhedralTransferOneCompletion_eq_zero
    (x : Completion A.RelativePolyhedralOneChains) (hx : A.relativeEndpointCompletion x = 0) :
    torusAmbientEndpoint basis (A.relativePolyhedralTransferOneCompletion x) = 0 := by
  rw [← A.relativeEndpointTransferCompletion_apply, hx, map_zero]

/-- The torus transfer of a finite-mass completed relative cycle has a closed
multiplicity-one rectifiable representative attaining the torus relaxed mass.
Its variation is invariant under the affine action. -/
theorem exists_rectifiableCycle_of_relativePolyhedralTransfer_massBound
    (x : Completion A.RelativePolyhedralOneChains) (hx : A.relativeEndpointCompletion x = 0)
    {B : ℝ} (hB : A.HasRelativePolyhedralMassBound x B) :
    ∃ R : TorusIntegerRectifiableOne basis,
      HasTorusFiniteOrientedBoundary R.toVectorMeasure 0 ∧
      R.modTwoClass = A.relativePolyhedralTransferOneCompletion x ∧
      R.toVectorMeasure.variation.real univ =
        sInf {b | HasTorusAmbientMassBound (A.relativePolyhedralTransferOneCompletion x) b} ∧
      R.toVectorMeasure.variation.real univ ≤ (Fintype.card G : ℝ) * B ∧
      R.toVectorMeasure.variation = (μH[1] : Measure (Torus basis)).restrict R.oddCarrier ∧
      ∀ g : G, (A.pushVectorMeasure g R.toVectorMeasure).variation = R.toVectorMeasure.variation := by
  have hTransferMass := hB.transfer A
  obtain ⟨R, hR, hClass, hExact, hCarrier⟩ := exists_rectifiable_cycle_attaining_ambientMass
    (A.relativePolyhedralTransferOneCompletion x)
    (A.torusAmbientEndpoint_relativePolyhedralTransferOneCompletion_eq_zero x hx) hTransferMass
  have hMin : R.toVectorMeasure.variation.real univ ≤ sInf {b | HasTorusAmbientMassBound R.modTwoClass b} := by
    rw [hClass]
    exact hExact.le
  refine ⟨R, hR, hClass, hExact, hExact.le.trans (csInf_le (bddBelow_torusAmbientMassBounds _) hTransferMass),
    hCarrier, fun g => A.variation_pushVectorMeasure_eq_of_ambientMass_minimal g R hR ?_ hMin⟩
  rw [hClass, A.pushAmbientFlatChain_relativePolyhedralTransferOneCompletion]

end MinMax.FlatTorus.AffineTorusAction
