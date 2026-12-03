import Mathlib.Analysis.Normed.Group.HomCompletion
import Mathlib.Analysis.Normed.Group.Quotient

/-! # Norm-controlled lifts through a completed group quotient -/

namespace MinMax

open Metric Set Topology UniformSpace

/-- Completing an additive quotient preserves the existence of lifts with
norm arbitrarily close to the quotient norm. -/
theorem exists_normControlled_lift_completed_quotient {M : Type*} [SeminormedAddCommGroup M]
    (S : AddSubgroup M) (x : Completion (M ⧸ S)) {ε : ℝ} (hε : 0 < ε) :
    ∃ y : Completion M, S.normedMk.completion y = x ∧ ‖y‖ < ‖x‖ + ε := by
  let i : M →+ Completion M := Completion.toCompl
  let T := (S.map i).topologicalClosure
  let _ : IsClosed (T : Set (Completion M)) := (S.map i).isClosed_topologicalClosure
  let q := T.normedMk
  have hZero (m : M) (hm : m ∈ S) : (q.toAddMonoidHom.comp i) m = 0 := by
    change (i m : Completion M ⧸ T) = 0
    apply (QuotientAddGroup.eq_zero_iff _).mpr
    exact (S.map i).le_topologicalClosure ⟨m, hm, rfl⟩
  let f : M ⧸ S →+ Completion M ⧸ T := QuotientAddGroup.lift S (q.toAddMonoidHom.comp i) hZero
  have hF (m : M) : f (m : M ⧸ S) = q (m : Completion M) := rfl
  have hNorm (z : M ⧸ S) : ‖f z‖ = ‖z‖ := by
    obtain ⟨m, rfl⟩ := QuotientAddGroup.mk_surjective z
    rw [hF]
    change ‖((m : Completion M) : Completion M ⧸ T)‖ = ‖(m : M ⧸ S)‖
    rw [QuotientAddGroup.norm_mk, QuotientAddGroup.norm_mk]
    change infDist (m : Completion M) (closure ((fun v : M => (v : Completion M)) '' (S : Set M))) = _
    rw [infDist_closure, infDist_image Completion.coe_isometry]
  have hIso : Isometry f := (AddMonoidHomClass.isometry_iff_norm f).mpr hNorm
  let F := Completion.extension f
  have hI : Isometry F := hIso.completion_extension
  have hLift (y : Completion M) : F (S.normedMk.completion y) = q y := by
    refine Completion.induction_on y (isClosed_eq (hI.continuous.comp S.normedMk.completion.continuous) q.continuous) ?_
    intro m
    rw [NormedAddGroupHom.completion_coe]
    exact (Completion.extension_coe hIso.uniformContinuous (S.normedMk m)).trans (hF m)
  have hNormF (z : Completion (M ⧸ S)) : ‖F z‖ = ‖z‖ := by
    refine Completion.induction_on z (isClosed_eq hI.continuous.norm continuous_norm) ?_
    intro a
    change ‖Completion.extension f (a : Completion (M ⧸ S))‖ = _
    rw [Completion.extension_coe hIso.uniformContinuous, Completion.norm_coe, hNorm]
  obtain ⟨y, hy, hNormY⟩ := QuotientAddGroup.exists_norm_mk_lt (F x) hε
  exact ⟨y, hI.injective ((hLift y).trans hy), by rwa [hNormF] at hNormY⟩

end MinMax
