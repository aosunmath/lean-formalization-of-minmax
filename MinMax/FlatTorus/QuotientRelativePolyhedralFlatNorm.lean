import MinMax.FlatTorus.QuotientRelativePolyhedralChains
import Mathlib.Analysis.Normed.Group.Quotient

/-! # The quotient flat seminorm and its lift bound -/

namespace MinMax.FlatTorus.AffineTorusAction

open MeasureTheory Set

variable {G : Type*} [Group G] {basis : LatticeBasis} (A : AffineTorusAction G basis)

attribute [local instance] torusAmbientPolyhedralFlatGroup

/-- The lifts of a relative flat decomposition, measured by residual length
and filling area on the torus. -/
def relativePolyhedralFlatCosts (x : A.RelativePolyhedralOneChains) : Set ℝ :=
  {r | ∃ (U : torusPolyhedralOneChains basis) (v : torusPolyhedralDensities basis),
    x = A.projectRelativePolyhedralOne (torusPolyhedralOneChainModTwo basis U) +
      A.relativePolyhedralBoundaryTwo (A.projectRelativePolyhedralTwo v) ∧
    r = U.val.variation.real univ + ‖v.val‖}

private theorem projectRelativePolyhedralOne_residual_add_boundary
    (U : torusPolyhedralOneChains basis) (v : torusPolyhedralDensities basis) :
    A.projectRelativePolyhedralOne (torusPolyhedralOneChainModTwo basis (U + torusPolyhedralBoundary basis v)) =
      A.projectRelativePolyhedralOne (torusPolyhedralOneChainModTwo basis U) +
        A.relativePolyhedralBoundaryTwo (A.projectRelativePolyhedralTwo v) := by
  rw [A.relativePolyhedralBoundaryTwo_project, map_add, map_add]

private theorem relativePolyhedralFlatCosts_nonempty (x : A.RelativePolyhedralOneChains) :
    (A.relativePolyhedralFlatCosts x).Nonempty := by
  obtain ⟨u, rfl⟩ := QuotientAddGroup.mk_surjective x
  obtain ⟨U, rfl⟩ := QuotientAddGroup.mk_surjective u
  change (A.relativePolyhedralFlatCosts
    (A.projectRelativePolyhedralOne (torusPolyhedralOneChainModTwo basis U))).Nonempty
  exact ⟨_, U, 0, by simp, rfl⟩

private theorem relativePolyhedralFlatCosts_bddBelow (x : A.RelativePolyhedralOneChains) :
    BddBelow (A.relativePolyhedralFlatCosts x) :=
  ⟨0, by rintro _ ⟨U, v, _, rfl⟩; exact add_nonneg ENNReal.toReal_nonneg (norm_nonneg _)⟩

private theorem torusFlatCosts_subset_relative (u : TorusPolyhedralOneChainsModTwo basis) :
    torusPolyhedralOneChainFlatCosts u ⊆ A.relativePolyhedralFlatCosts (A.projectRelativePolyhedralOne u) := by
  rintro _ ⟨U, v, he, rfl⟩
  exact ⟨U, v, (congrArg A.projectRelativePolyhedralOne he).trans
    (A.projectRelativePolyhedralOne_residual_add_boundary U v), rfl⟩

/-- The quotient seminorm equals the infimum over relative flat
decompositions measured on chosen torus lifts. -/
theorem norm_relativePolyhedralOne_eq_sInf_flatCosts (x : A.RelativePolyhedralOneChains) :
    ‖x‖ = sInf (A.relativePolyhedralFlatCosts x) := by
  apply eq_of_forall_le_iff
  intro r
  rw [QuotientAddGroup.le_norm_iff, le_csInf_iff (A.relativePolyhedralFlatCosts_bddBelow x)
    (A.relativePolyhedralFlatCosts_nonempty x)]
  constructor
  · rintro h _ ⟨U, v, he, rfl⟩
    let z := torusPolyhedralOneChainModTwo basis (U + torusPolyhedralBoundary basis v)
    have hz : A.projectRelativePolyhedralOne z = x :=
      (A.projectRelativePolyhedralOne_residual_add_boundary U v).trans he.symm
    have hB := (A.relativePolyhedralFlatCosts_bddBelow _).mono (A.torusFlatCosts_subset_relative z)
    exact (h z hz).trans (csInf_le hB ⟨U, v, rfl, rfl⟩)
  · intro h u hu
    change r ≤ sInf (torusPolyhedralOneChainFlatCosts u)
    have hN : (torusPolyhedralOneChainFlatCosts u).Nonempty := by
      obtain ⟨U, rfl⟩ := QuotientAddGroup.mk_surjective u
      refine ⟨_, U, 0, ?_, rfl⟩
      rw [map_zero, add_zero]
      rfl
    refine le_csInf hN fun t ht => h t ?_
    change A.projectRelativePolyhedralOne u = x at hu
    rw [← hu]
    exact A.torusFlatCosts_subset_relative u ht

theorem norm_relativePolyhedralOne_le_flatCost (x : A.RelativePolyhedralOneChains) {r : ℝ}
    (hr : r ∈ A.relativePolyhedralFlatCosts x) : ‖x‖ ≤ r := by
  rw [A.norm_relativePolyhedralOne_eq_sInf_flatCosts]
  exact csInf_le (A.relativePolyhedralFlatCosts_bddBelow x) hr

variable [Fintype G]

private theorem norm_orbitPolyhedralTransfer_le (u : TorusPolyhedralOneChainsModTwo basis) :
    ‖A.orbitPolyhedralTransfer u‖ ≤ (Fintype.card G : ℝ) * ‖u‖ := by
  unfold orbitPolyhedralTransfer
  refine (norm_sum_le _ _).trans_eq ?_
  simp only [A.norm_pushPolyhedralOneChainModTwo, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

/-- Affine transfer is bounded in flat norm by the degree times the relative
quotient flat seminorm. -/
theorem norm_relativePolyhedralTransferOne_le (x : A.RelativePolyhedralOneChains) :
    ‖A.relativePolyhedralTransferOne x‖ ≤ (Fintype.card G : ℝ) * ‖x‖ := by
  have hG : 0 < (Fintype.card G : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  rw [mul_comm]
  apply (div_le_iff₀ hG).mp
  apply QuotientAddGroup.le_norm_iff.mpr
  intro u hu
  change A.projectRelativePolyhedralOne u = x at hu
  rw [← hu, A.relativePolyhedralTransferOne_project]
  apply (div_le_iff₀ hG).mpr
  rw [mul_comm]
  exact A.norm_orbitPolyhedralTransfer_le u

/-- The affine transfer extends continuously to the relative flat completion. -/
noncomputable def relativePolyhedralTransferOneCompletion :
    NormedAddGroupHom (UniformSpace.Completion A.RelativePolyhedralOneChains) (TorusAmbientFlatChains basis) :=
  (A.relativePolyhedralTransferOne.mkNormedAddGroupHom (Fintype.card G)
    A.norm_relativePolyhedralTransferOne_le).completion

end MinMax.FlatTorus.AffineTorusAction
