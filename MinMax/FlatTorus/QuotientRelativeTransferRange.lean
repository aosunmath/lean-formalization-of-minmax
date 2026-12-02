import MinMax.FlatTorus.AffineUnsignedPolyhedralFillingTransfer
import MinMax.FlatTorus.QuotientAmbientFixedComponent
import MinMax.FlatTorus.QuotientInvariantPolyhedralFlatCost
import MinMax.FlatTorus.QuotientRelativeCompletedBoundaries

/-! # Relative filling transfers descend to quotient indicator boundaries -/

namespace MinMax.FlatTorus.AffineTorusAction

open MeasureTheory Set Topology UniformSpace

variable {G : Type*} [Group G] [Fintype G] {basis : LatticeBasis} (A : AffineTorusAction G basis)

attribute [local instance] torusAmbientPolyhedralFlatGroup

/-- The ambient boundary of a polyhedral density invariant without an
orientation sign is the lift of a quotient indicator boundary. -/
theorem polyhedralBoundaryInAmbientCompletion_mem_range_quotientAmbientBoundary
    (u : torusPolyhedralDensities basis) (hu : ∀ g : G, A.transportDensity g 1 u.val = u.val) :
    letI := A.torusMulAction
    torusPolyhedralBoundaryInAmbientCompletion basis (torusPolyhedralBoundaryModTwo basis u) ∈
      range A.quotientAmbientBoundary := by
  let _ := A.torusMulAction
  let μ := latticeArea basis
  let f := densityParityFilling u.val (ae_integer_of_mem_torusPolyhedralDensities u.property)
  have hf : torusPolyhedralParity u = IndicatorFilling.project μ f := rfl
  have hInv : IndicatorFilling.project μ f ∈ ⋂ g : G, A.indicatorLiftLevel g 0 := by
    apply mem_iInter.mpr
    intro g
    apply (A.project_mem_indicatorLiftLevel_iff g 0 f).mpr
    rw [zero_vadd]
    apply Subtype.ext
    change A.transportDensity g 1 (densityParity u.val) = densityParity u.val
    rw [A.transportDensity_one_densityParity, hu g]
  rw [← A.range_liftTorusOrbitFillingClass_eq_iInter_liftLevel_zero] at hInv
  obtain ⟨q, hq⟩ := hInv
  refine ⟨q, ?_⟩
  change torusIndicatorBoundaryInAmbientCompletion basis (liftTorusOrbitFillingClass q) = _
  rw [hq, ← hf, ← torusParityOfPolyhedralBoundary_boundaryModTwo,
    torusIndicatorBoundaryInAmbientCompletion_polyhedral]

/-- Transfer takes the completed relative boundary space into the closed
lifted quotient indicator boundary space. -/
theorem relativePolyhedralTransferOneCompletion_mem_range_quotientAmbientBoundary
    {x : Completion A.RelativePolyhedralOneChains} (hx : x ∈ A.completedRelativePolyhedralBoundaries) :
    letI := A.torusMulAction
    A.relativePolyhedralTransferOneCompletion x ∈ range A.quotientAmbientBoundary := by
  let _ := A.torusMulAction
  let _ := quotientLiftedIndicatorFlatMetric (G := G) (basis := basis)
  let T := A.relativePolyhedralTransferOneCompletion
  have hClosed : IsClosed (range A.quotientAmbientBoundary) := A.isClosedEmbedding_quotientAmbientBoundary.isClosed_range
  refine closure_minimal ?_ (hClosed.preimage T.continuous) hx
  rintro _ ⟨v, rfl⟩
  obtain ⟨u, rfl⟩ := QuotientAddGroup.mk_surjective v
  let w := A.orbitUnsignedPolyhedralFilling u
  have hw (g : G) : A.transportDensity g 1 w.val = w.val :=
    congrArg Subtype.val (A.pushUnsignedPolyhedralFilling_orbitUnsignedPolyhedralFilling g u)
  have h := A.polyhedralBoundaryInAmbientCompletion_mem_range_quotientAmbientBoundary w hw
  change T (A.relativePolyhedralBoundaryTwo (A.projectRelativePolyhedralTwo u)) ∈ range A.quotientAmbientBoundary
  rw [show T (A.relativePolyhedralBoundaryTwo (A.projectRelativePolyhedralTwo u)) =
      (torusPolyhedralOneChainModTwo basis (torusPolyhedralBoundary basis w) : TorusAmbientFlatChains basis) by
    rw [A.relativePolyhedralTransferOneCompletion_coe, A.relativePolyhedralTransferOne_boundaryTwo_project,
      A.modTwoBoundary_orbitUnsignedPolyhedralFilling]]
  change (torusPolyhedralBoundaryInclusion basis (torusPolyhedralBoundaryModTwo basis w) :
    TorusAmbientFlatChains basis) ∈ range A.quotientAmbientBoundary at h
  rwa [torusPolyhedralBoundaryInclusion_boundaryModTwo] at h

end MinMax.FlatTorus.AffineTorusAction
