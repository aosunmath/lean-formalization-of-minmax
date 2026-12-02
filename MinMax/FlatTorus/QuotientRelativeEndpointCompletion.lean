import MinMax.FlatTorus.QuotientRelativeAmbientProjection
import MinMax.FlatTorus.TorusArcGeneratedEndpoints

/-! # Relative endpoints on the affine quotient flat completion -/

namespace MinMax.FlatTorus.AffineTorusAction

open Metric Set Topology UniformSpace

variable {G : Type*} [Group G] {basis : LatticeBasis} (A : AffineTorusAction G basis)

attribute [local instance] torusAmbientPolyhedralFlatGroup

/-- The realizable finite relative endpoint chains with their quotient flat seminorm. -/
abbrev RelativePolyhedralEndpointGroup := letI := A.torusMulAction
  A.RelativePolyhedralOneChains ⧸ A.relativePolyhedralBoundaryOne.ker

/-- The finite relative endpoint operator equipped with its norm bound. -/
noncomputable def relativePolyhedralEndpointNormed :
    NormedAddGroupHom A.RelativePolyhedralOneChains A.RelativePolyhedralEndpointGroup := by
  let _ := A.torusMulAction
  exact A.relativePolyhedralBoundaryOne.ker.normedMk

theorem relativePolyhedralEndpointNormed_eq_iff (u v : A.RelativePolyhedralOneChains) :
    letI := A.torusMulAction
    A.relativePolyhedralEndpointNormed u = A.relativePolyhedralEndpointNormed v ↔
      A.relativePolyhedralBoundaryOne u = A.relativePolyhedralBoundaryOne v := by
  let _ := A.torusMulAction
  change (u : A.RelativePolyhedralEndpointGroup) = (v : A.RelativePolyhedralEndpointGroup) ↔ _
  rw [QuotientAddGroup.eq_iff_sub_mem, AddMonoidHom.mem_ker, map_sub, sub_eq_zero]

/-- The continuous relative endpoint operator includes interior cone endpoints
and discards mirror endpoints. -/
noncomputable def relativeEndpointCompletion :
    NormedAddGroupHom (Completion A.RelativePolyhedralOneChains) (Completion A.RelativePolyhedralEndpointGroup) :=
  A.relativePolyhedralEndpointNormed.completion

/-- The finite relative cycles viewed in the flat completion. -/
def relativePolyhedralCyclesInCompletion : Set (Completion A.RelativePolyhedralOneChains) :=
  letI := A.torusMulAction
  ((↑) : A.RelativePolyhedralOneChains → Completion A.RelativePolyhedralOneChains) ''
    (A.relativePolyhedralBoundaryOne.ker : Set A.RelativePolyhedralOneChains)

/-- The endpoint seminorm measures distance to the polyhedral relative cycles. -/
theorem norm_relativeEndpointCompletion_eq_infDist (x : Completion A.RelativePolyhedralOneChains) :
    ‖A.relativeEndpointCompletion x‖ = infDist x A.relativePolyhedralCyclesInCompletion := by
  let _ := A.torusMulAction
  let E := A.relativeEndpointCompletion
  refine Completion.induction_on x (isClosed_eq E.continuous.norm (continuous_infDist_pt _)) ?_
  intro u
  change ‖A.relativePolyhedralEndpointNormed.completion (u : Completion A.RelativePolyhedralOneChains)‖ =
    infDist _ A.relativePolyhedralCyclesInCompletion
  rw [NormedAddGroupHom.completion_coe, Completion.norm_coe]
  exact (QuotientAddGroup.norm_mk u).trans (infDist_image Completion.coe_isometry).symm

/-- The completed relative cycles are precisely the closure of the finite
relative cycles. -/
theorem relativeEndpointCompletion_eq_zero_iff (x : Completion A.RelativePolyhedralOneChains) :
    A.relativeEndpointCompletion x = 0 ↔ x ∈ closure A.relativePolyhedralCyclesInCompletion := by
  let _ := A.torusMulAction
  have hNonempty : A.relativePolyhedralCyclesInCompletion.Nonempty :=
    ⟨_, mem_image_of_mem _ (A.relativePolyhedralBoundaryOne.ker.zero_mem)⟩
  rw [mem_closure_iff_infDist_zero hNonempty, ← A.norm_relativeEndpointCompletion_eq_infDist, norm_eq_zero]

/-- Boundaries of completed polyhedral fillings are completed relative cycles. -/
theorem relativeEndpointCompletion_eq_zero_of_mem_completedBoundaries [Fintype G]
    {x : Completion A.RelativePolyhedralOneChains} (hx : x ∈ A.completedRelativePolyhedralBoundaries) :
    A.relativeEndpointCompletion x = 0 := by
  apply (A.relativeEndpointCompletion_eq_zero_iff x).2
  refine closure_mono (t := A.relativePolyhedralCyclesInCompletion) ?_ hx
  rintro _ ⟨v, rfl⟩
  exact ⟨A.relativePolyhedralBoundaryTwo v, A.relativePolyhedralBoundaryOne_boundaryTwo v, rfl⟩

/-- Torus endpoint chains project to the quotient, discarding the mirrors. -/
noncomputable def projectRelativePolyhedralEndpoints :
    NormedAddGroupHom (TorusPolyhedralEndpointGroup basis) A.RelativePolyhedralEndpointGroup := by
  let _ := A.torusMulAction
  let P := A.relativePolyhedralEndpointNormed.toAddMonoidHom.comp A.projectRelativePolyhedralOne
  have hKer : (torusPolyhedralEndpointModTwo basis).ker ≤ P.ker := by
    intro u hu
    change A.relativePolyhedralEndpointNormed (A.projectRelativePolyhedralOne u) = 0
    apply (QuotientAddGroup.eq_zero_iff _).2
    change A.quotientRelativeEndpointOfPolyhedralLift u = 0
    change A.projectRelativeEndpoints (torusPolyhedralEndpointModTwo basis u) = 0
    rw [show torusPolyhedralEndpointModTwo basis u = 0 from hu, map_zero]
  let Q := QuotientAddGroup.lift _ P hKer
  refine Q.mkNormedAddGroupHom 1 fun e => ?_
  rw [one_mul]
  apply QuotientAddGroup.le_norm_iff.mpr
  intro u hu
  rw [← hu]
  change ‖A.relativePolyhedralEndpointNormed (A.projectRelativePolyhedralOne u)‖ ≤ ‖u‖
  exact QuotientAddGroup.norm_mk_le_norm.trans QuotientAddGroup.norm_mk_le_norm

theorem relativeEndpointCompletion_project (x : TorusAmbientFlatChains basis) :
    A.relativeEndpointCompletion (A.projectRelativePolyhedralOneCompletion x) =
      A.projectRelativePolyhedralEndpoints.completion (torusAmbientEndpoint basis x) := by
  let P := A.projectRelativePolyhedralOneCompletion
  let E := A.relativeEndpointCompletion
  let Q := A.projectRelativePolyhedralEndpoints.completion
  let B := torusAmbientEndpoint basis
  refine Completion.induction_on x (isClosed_eq (E.continuous.comp P.continuous)
    (Q.continuous.comp B.continuous)) ?_
  intro u
  rw [A.projectRelativePolyhedralOneCompletion_coe]
  change A.relativePolyhedralEndpointNormed.completion (A.projectRelativePolyhedralOne u) =
    A.projectRelativePolyhedralEndpoints.completion
      ((torusPolyhedralEndpointQuotientNormed basis).completion (u : TorusAmbientFlatChains basis))
  rw [NormedAddGroupHom.completion_coe, NormedAddGroupHom.completion_coe, NormedAddGroupHom.completion_coe]
  rfl

/-- In the completed relative endpoint group a lifted arc has the same
endpoint chain as its chord, including its interior cone endpoints. -/
theorem relativeEndpointCompletion_project_arc (x : Plane)
    {a b : Torus basis} (γ : Path a b) (hx : (x : Torus basis) = a) {K : NNReal} (hγ : LipschitzWith K γ)
    (hArc : ArcGeneratedMeasure (univ : Set (Torus basis)) (torusPathVectorMeasure x γ hx)) :
    A.relativeEndpointCompletion
      (A.projectRelativePolyhedralOneCompletion (torusArcGeneratedInAmbientCompletion basis ⟨_, hArc⟩)) =
    A.relativeEndpointCompletion
      (A.projectRelativePolyhedralOne (torusPolyhedralOneChainModTwo basis
        (torusPolyhedralSegment basis x (liftTorusPath basis x γ hx 1)))) := by
  rw [← A.projectRelativePolyhedralOneCompletion_coe, A.relativeEndpointCompletion_project,
    A.relativeEndpointCompletion_project,
    torusAmbientEndpoint_torusArcGeneratedInAmbientCompletion_arc x γ hx hγ hArc]

@[simp] theorem relativeEndpointCompletion_coe (u : A.RelativePolyhedralOneChains) :
    A.relativeEndpointCompletion (u : Completion A.RelativePolyhedralOneChains) =
      (A.relativePolyhedralEndpointNormed u : Completion A.RelativePolyhedralEndpointGroup) :=
  NormedAddGroupHom.completion_coe _ u

end MinMax.FlatTorus.AffineTorusAction
