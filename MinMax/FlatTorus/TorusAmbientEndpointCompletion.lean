import MinMax.FlatTorus.TorusPolyhedralWindingClasses
import Mathlib.Analysis.Normed.Group.HomCompletion
import Mathlib.Analysis.Normed.Group.Quotient

/-! # The endpoint operator on the ambient flat completion -/

namespace MinMax.FlatTorus

open Metric Set Topology UniformSpace

variable {basis : LatticeBasis}

/-- The polyhedral endpoint group with the quotient flat seminorm. Its
elements are the finite mod-two endpoint chains of polyhedral one-chains. -/
abbrev TorusPolyhedralEndpointGroup (basis : LatticeBasis) :=
  TorusPolyhedralOneChainsModTwo basis ⧸ (torusPolyhedralEndpointModTwo basis).ker

/-- The completion of the mod-two endpoint group. -/
noncomputable abbrev TorusEndpointFlatChains (basis : LatticeBasis) :=
  letI := torusAmbientPolyhedralFlatGroup basis
  Completion (TorusPolyhedralEndpointGroup basis)

/-- Taking the endpoint boundary does not increase the flat seminorm. -/
noncomputable def torusPolyhedralEndpointQuotientNormed (basis : LatticeBasis) :
    letI := torusAmbientPolyhedralFlatGroup basis
    NormedAddGroupHom (TorusPolyhedralOneChainsModTwo basis) (TorusPolyhedralEndpointGroup basis) := by
  letI := torusAmbientPolyhedralFlatGroup basis
  let K := (torusPolyhedralEndpointModTwo basis).ker
  refine (QuotientAddGroup.mk' K).mkNormedAddGroupHom 1 ?_
  intro x
  rw [one_mul]
  exact QuotientAddGroup.norm_mk_le_norm (S := K)

/-- The continuous endpoint boundary of an ambient torus flat chain. -/
noncomputable def torusAmbientEndpoint (basis : LatticeBasis) :
    letI := torusAmbientPolyhedralFlatGroup basis
    NormedAddGroupHom (TorusAmbientFlatChains basis) (TorusEndpointFlatChains basis) := by
  letI := torusAmbientPolyhedralFlatGroup basis
  exact (torusPolyhedralEndpointQuotientNormed basis).completion

/-- The norm of the completed endpoint equals distance to the polyhedral
cycles. In particular the kernel is exactly their closure. -/
theorem norm_torusAmbientEndpoint_eq_infDist (x : TorusAmbientFlatChains basis) :
    letI := torusAmbientPolyhedralFlatGroup basis
    ‖torusAmbientEndpoint basis x‖ = infDist x (torusPolyhedralCyclesInAmbientCompletion basis) := by
  let _ := torusAmbientPolyhedralFlatGroup basis
  let H := torusAmbientEndpoint basis
  have hIso : Isometry (fun y : TorusPolyhedralOneChainsModTwo basis => (y : TorusAmbientFlatChains basis)) :=
    Completion.coe_isometry
  refine Completion.induction_on x (isClosed_eq H.continuous.norm (continuous_infDist_pt _)) ?_
  intro y
  change ‖(torusPolyhedralEndpointQuotientNormed basis).completion (y : TorusAmbientFlatChains basis)‖ =
    infDist (y : TorusAmbientFlatChains basis) (torusPolyhedralCyclesInAmbientCompletion basis)
  rw [NormedAddGroupHom.completion_coe, Completion.norm_coe]
  change ‖(y : TorusPolyhedralEndpointGroup basis)‖ =
    infDist (y : TorusAmbientFlatChains basis) (torusPolyhedralCyclesInAmbientCompletion basis)
  exact (QuotientAddGroup.norm_mk _).trans (infDist_image hIso).symm

theorem torusAmbientEndpoint_eq_zero_iff (x : TorusAmbientFlatChains basis) :
    torusAmbientEndpoint basis x = 0 ↔ x ∈ closure (torusPolyhedralCyclesInAmbientCompletion basis) := by
  let _ := torusAmbientPolyhedralFlatGroup basis
  have hNonempty : (torusPolyhedralCyclesInAmbientCompletion basis).Nonempty :=
    ⟨_, mem_image_of_mem _ (show torusPolyhedralEndpointModTwo basis 0 = 0 from map_zero _)⟩
  rw [mem_closure_iff_infDist_zero hNonempty, ← norm_torusAmbientEndpoint_eq_infDist, norm_eq_zero]

end MinMax.FlatTorus
