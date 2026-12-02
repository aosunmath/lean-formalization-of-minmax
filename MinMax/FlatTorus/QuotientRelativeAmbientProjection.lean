import MinMax.FlatTorus.AffineAmbientOrbitTransfer
import MinMax.FlatTorus.QuotientRegularArcTransfer
import MinMax.FlatTorus.QuotientRelativeCompletedBoundaries

/-! # Projection of ambient torus chains into the relative flat completion -/

namespace MinMax.FlatTorus.AffineTorusAction

open Set Topology UniformSpace unitInterval
open scoped NNReal

variable {G : Type*} [Group G] {basis : LatticeBasis} (A : AffineTorusAction G basis)

attribute [local instance] torusAmbientPolyhedralFlatGroup

/-- The contractive relative projection extends to all ambient flat torus chains. -/
noncomputable def projectRelativePolyhedralOneCompletion :
    NormedAddGroupHom (TorusAmbientFlatChains basis) (Completion A.RelativePolyhedralOneChains) :=
  A.relativePolyhedralOneRelations.normedMk.completion

@[simp] theorem projectRelativePolyhedralOneCompletion_coe (u : TorusPolyhedralOneChainsModTwo basis) :
    A.projectRelativePolyhedralOneCompletion (u : TorusAmbientFlatChains basis) =
      (A.projectRelativePolyhedralOne u : Completion A.RelativePolyhedralOneChains) :=
  NormedAddGroupHom.completion_coe _ u

theorem norm_projectRelativePolyhedralOneCompletion_le (x : TorusAmbientFlatChains basis) :
    ‖A.projectRelativePolyhedralOneCompletion x‖ ≤ ‖x‖ := by
  let P := A.projectRelativePolyhedralOneCompletion
  refine Completion.induction_on x (isClosed_le P.continuous.norm continuous_norm) ?_
  intro u
  rw [A.projectRelativePolyhedralOneCompletion_coe, Completion.norm_coe, Completion.norm_coe]
  exact QuotientAddGroup.norm_mk_le_norm

/-- Changing a torus lift by a group element leaves its relative class unchanged. -/
theorem projectRelativePolyhedralOneCompletion_push (g : G) (x : TorusAmbientFlatChains basis) :
    A.projectRelativePolyhedralOneCompletion (A.pushAmbientFlatChain g x) =
      A.projectRelativePolyhedralOneCompletion x := by
  let P := A.projectRelativePolyhedralOneCompletion
  refine Completion.induction_on x
    (isClosed_eq (P.continuous.comp (A.pushAmbientFlatChain g).continuous) P.continuous) ?_
  intro u
  simp only [A.pushAmbientFlatChain_coe, A.projectRelativePolyhedralOneCompletion_coe,
    A.projectRelativePolyhedralOne_push]

variable [Fintype G]

/-- Transfer after relative projection agrees with ambient orbit transfer. -/
theorem relativePolyhedralTransferOneCompletion_project (x : TorusAmbientFlatChains basis) :
    A.relativePolyhedralTransferOneCompletion (A.projectRelativePolyhedralOneCompletion x) =
      A.orbitAmbientTransfer x := by
  let P := A.projectRelativePolyhedralOneCompletion
  let T := A.relativePolyhedralTransferOneCompletion
  refine Completion.induction_on x
    (isClosed_eq (T.continuous.comp P.continuous) A.lipschitzWith_orbitAmbientTransfer.continuous) ?_
  intro u
  simp only [A.projectRelativePolyhedralOneCompletion_coe, A.relativePolyhedralTransferOneCompletion_coe,
    A.relativePolyhedralTransferOne_project, A.orbitAmbientTransfer_coe]

/-- A simple quotient arc with regular interior has a relative flat class
independent of the chosen regular lift. -/
theorem projectRelativeArc_eq_of_regularOrbitArcLifts {a b c d : Torus basis}
    (Γ : Path a b) (H : Path c d) (x y : Plane) (hx : (x : Torus basis) = a) (hy : (y : Torus basis) = c)
    {K : ℝ≥0} (hH : LipschitzWith K H)
    (hΓArc : ArcGeneratedMeasure (univ : Set (Torus basis)) (torusPathVectorMeasure x Γ hx))
    (hHArc : ArcGeneratedMeasure (univ : Set (Torus basis)) (torusPathVectorMeasure y H hy)) :
    letI := A.torusMulAction
    (∀ t, torusOrbitProjection G basis (Γ t) = torusOrbitProjection G basis (H t)) →
    (∀ t ∈ Ioo (0 : I) 1, torusOrbitProjection G basis (H t) ∈ A.regularOrbitLocus) →
    A.projectRelativePolyhedralOneCompletion (torusArcGeneratedInAmbientCompletion basis ⟨_, hΓArc⟩) =
      A.projectRelativePolyhedralOneCompletion (torusArcGeneratedInAmbientCompletion basis ⟨_, hHArc⟩) := by
  let _ := A.torusMulAction
  intro hOrbit hRegular
  obtain ⟨g, he⟩ := A.exists_pushArcGeneratedOneChain_eq_of_regularOrbitArcLifts
    Γ H x y hx hy hH hΓArc hHArc hOrbit hRegular
  rw [he, A.torusArcGeneratedInAmbientCompletion_push, A.projectRelativePolyhedralOneCompletion_push]

end MinMax.FlatTorus.AffineTorusAction
