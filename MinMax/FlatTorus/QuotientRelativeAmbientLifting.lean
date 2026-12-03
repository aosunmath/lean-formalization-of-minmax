import MinMax.FlatTorus.QuotientRelativeAmbientProjection
import MinMax.FlatTorus.TorusIntegralFlatCycleComparison
import MinMax.VolumeSpectrum.CompletionQuotientLifting

/-! # Lifts of arbitrary completed relative flat chains -/

namespace MinMax.FlatTorus.AffineTorusAction

open Metric Set Topology UniformSpace

variable {G : Type*} [Group G] {basis : LatticeBasis} (A : AffineTorusAction G basis)

attribute [local instance] torusAmbientPolyhedralFlatGroup torusIntegralFlatOneMetric

/-- Every completed relative chain has ambient torus lifts arbitrarily
close to its relative flat norm. -/
theorem exists_ambientLift_relativeCompletion_norm_lt (x : Completion A.RelativePolyhedralOneChains)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ y : TorusAmbientFlatChains basis, A.projectRelativePolyhedralOneCompletion y = x ∧ ‖y‖ < ‖x‖ + ε :=
  exists_normControlled_lift_completed_quotient A.relativePolyhedralOneRelations x hε

/-- The relative projection of completed torus chains is surjective. -/
theorem surjective_projectRelativePolyhedralOneCompletion :
    Function.Surjective A.projectRelativePolyhedralOneCompletion := by
  intro x
  obtain ⟨y, hy, _⟩ := A.exists_ambientLift_relativeCompletion_norm_lt x zero_lt_one
  exact ⟨y, hy⟩

/-- The same lift bound holds with the integral-flat completion of
rectifiable remainders and integer fillings in place of the polyhedral completion. -/
theorem exists_integralFlatLift_relativeCompletion_norm_lt (x : Completion A.RelativePolyhedralOneChains)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ z : TorusIntegralFlatOneCompletion basis,
      A.projectRelativePolyhedralOneCompletion (torusIntegralFlatOneCompletionEquiv basis z) = x ∧
      ‖z‖ < ‖x‖ + ε := by
  obtain ⟨y, hy, hNorm⟩ := A.exists_ambientLift_relativeCompletion_norm_lt x hε
  let e := torusIntegralFlatOneCompletionEquiv basis
  let z := e.symm y
  have he : e z = y := e.apply_symm_apply y
  have hNormZ : ‖z‖ = ‖y‖ := by
    have hDist := e.dist_eq z 0
    rw [he, show e 0 = 0 from torusIntegralFlatOneCompletionEquiv_zero, dist_zero_right, dist_zero_right] at hDist
    exact hDist.symm
  refine ⟨z, ?_, hNormZ.trans_lt hNorm⟩
  show A.projectRelativePolyhedralOneCompletion (e z) = x
  rwa [he]

/-- The relative flat norm is the infimum of ambient flat norms among all
completed torus lifts of the class. -/
theorem norm_relativeCompletion_eq_sInf_ambientLiftNorm (x : Completion A.RelativePolyhedralOneChains) :
    ‖x‖ = sInf {r : ℝ | ∃ y : TorusAmbientFlatChains basis,
      A.projectRelativePolyhedralOneCompletion y = x ∧ ‖y‖ = r} := by
  let C := {r : ℝ | ∃ y : TorusAmbientFlatChains basis,
    A.projectRelativePolyhedralOneCompletion y = x ∧ ‖y‖ = r}
  have hNE : C.Nonempty := by
    obtain ⟨y, hy⟩ := A.surjective_projectRelativePolyhedralOneCompletion x
    exact ⟨‖y‖, y, hy, rfl⟩
  have hBdd : BddBelow C := ⟨0, by rintro _ ⟨y, _, rfl⟩; exact norm_nonneg y⟩
  refine le_antisymm (le_csInf hNE ?_) ?_
  · rintro _ ⟨y, hy, rfl⟩
    rw [← hy]
    exact A.norm_projectRelativePolyhedralOneCompletion_le y
  · apply le_of_not_gt
    intro h
    obtain ⟨y, hy, hNorm⟩ := A.exists_ambientLift_relativeCompletion_norm_lt x (sub_pos.mpr h)
    have hInf := csInf_le hBdd (show ‖y‖ ∈ C from ⟨y, hy, rfl⟩)
    linarith only [hNorm, hInf]

/-- The norm of a projected ambient torus chain is its distance to the
closure of the finite relative relations. -/
theorem norm_projectRelativeCompletion_eq_infDist_relations (y : TorusAmbientFlatChains basis) :
    ‖A.projectRelativePolyhedralOneCompletion y‖ = infDist y
      (closure (((↑) : TorusPolyhedralOneChainsModTwo basis → TorusAmbientFlatChains basis) ''
        (A.relativePolyhedralOneRelations : Set (TorusPolyhedralOneChainsModTwo basis)))) := by
  let P := A.projectRelativePolyhedralOneCompletion
  refine Completion.induction_on y (isClosed_eq P.continuous.norm (continuous_infDist_pt _)) ?_
  intro u
  rw [A.projectRelativePolyhedralOneCompletion_coe, Completion.norm_coe, infDist_closure,
    infDist_image Completion.coe_isometry]
  exact QuotientAddGroup.norm_mk u

/-- A completed ambient torus chain projects to zero exactly when it is
a flat limit of finite relative relations. -/
theorem projectRelativeCompletion_eq_zero_iff_mem_closure_relations (y : TorusAmbientFlatChains basis) :
    A.projectRelativePolyhedralOneCompletion y = 0 ↔ y ∈
      closure (((↑) : TorusPolyhedralOneChainsModTwo basis → TorusAmbientFlatChains basis) ''
        (A.relativePolyhedralOneRelations : Set (TorusPolyhedralOneChainsModTwo basis))) := by
  have hNE : (((↑) : TorusPolyhedralOneChainsModTwo basis → TorusAmbientFlatChains basis) ''
      (A.relativePolyhedralOneRelations : Set (TorusPolyhedralOneChainsModTwo basis))).Nonempty :=
    ⟨(↑(0 : TorusPolyhedralOneChainsModTwo basis)), mem_image_of_mem _ A.relativePolyhedralOneRelations.zero_mem⟩
  rw [mem_closure_iff_infDist_zero hNE, ← infDist_closure,
    ← A.norm_projectRelativeCompletion_eq_infDist_relations, norm_eq_zero]

end MinMax.FlatTorus.AffineTorusAction
