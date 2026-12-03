import MinMax.FlatTorus.AffineRectifiableCycleTransfer
import MinMax.FlatTorus.QuotientRelativeBoundaryMass
import MinMax.FlatTorus.QuotientRelativeEndpointCompletion
import MinMax.FlatTorus.QuotientRelativeTransferCycles
import MinMax.FlatTorus.TorusFiniteEndpointSeparation

/-! # Rectifiable torus representatives of transferred relative cycles -/

namespace MinMax.FlatTorus.AffineTorusAction

open MeasureTheory Set Topology UniformSpace

variable {G : Type*} [Group G] [Fintype G] {basis : LatticeBasis} (A : AffineTorusAction G basis)

attribute [local instance] torusAmbientPolyhedralFlatGroup

/-- The transfer of a completed relative quotient cycle is a closed ambient torus cycle. -/
theorem torusAmbientEndpoint_relativePolyhedralTransferOneCompletion_eq_zero
    (x : Completion A.RelativePolyhedralOneChains) (hx : A.relativeEndpointCompletion x = 0) :
    torusAmbientEndpoint basis (A.relativePolyhedralTransferOneCompletion x) = 0 := by
  let _ := A.torusMulAction
  let C : Set (Completion A.RelativePolyhedralOneChains) :=
    {y | torusAmbientEndpoint basis (A.relativePolyhedralTransferOneCompletion y) = 0}
  have hC : IsClosed C := isClosed_eq ((torusAmbientEndpoint basis).continuous.comp
    A.relativePolyhedralTransferOneCompletion.continuous) continuous_const
  have hPoly : A.relativePolyhedralCyclesInCompletion ⊆ C := by
    rintro _ ⟨u, hU, rfl⟩
    obtain ⟨v, hv⟩ := QuotientAddGroup.mk_surjective u
    change A.projectRelativePolyhedralOne v = u at hv
    have hV : A.quotientRelativeEndpointOfPolyhedralLift v = 0 := by
      rw [← A.relativePolyhedralBoundaryOne_project, hv]
      exact hU
    change torusAmbientEndpoint basis (A.relativePolyhedralTransferOneCompletion (u : Completion A.RelativePolyhedralOneChains)) = 0
    rw [← hv, A.relativePolyhedralTransferOneCompletion_coe, A.relativePolyhedralTransferOne_project]
    exact (torusAmbientEndpoint_polyhedral_eq_zero_iff _).mpr
      (A.torusPolyhedralEndpoint_orbitPolyhedralTransfer_eq_zero v hV)
  exact closure_minimal hPoly hC ((A.relativeEndpointCompletion_eq_zero_iff x).mp hx)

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
