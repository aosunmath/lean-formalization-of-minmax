import MinMax.FlatTorus.TorusAmbientEndpointCompletion

/-! # The polyhedral endpoint flat norm as an infimum of transportation masses -/

namespace MinMax.FlatTorus

open MeasureTheory Set

variable {basis : LatticeBasis}

/-- Equality in the polyhedral endpoint group is equality of mod-two endpoint chains. -/
theorem torusPolyhedralEndpointQuotient_eq_iff (x y : TorusPolyhedralOneChainsModTwo basis) :
    letI := torusAmbientPolyhedralFlatGroup basis
    torusPolyhedralEndpointQuotientNormed basis x = torusPolyhedralEndpointQuotientNormed basis y ↔
      torusPolyhedralEndpointModTwo basis x = torusPolyhedralEndpointModTwo basis y := by
  let _ := torusAmbientPolyhedralFlatGroup basis
  change (x : TorusPolyhedralEndpointGroup basis) = (y : TorusPolyhedralEndpointGroup basis) ↔ _
  rw [QuotientAddGroup.eq_iff_sub_mem, AddMonoidHom.mem_ker, map_sub, sub_eq_zero]

/-- The masses of segment chains whose mod-two endpoint multiplicities are the given endpoint chain. -/
noncomputable def torusPolyhedralEndpointMassCosts (q : TorusPolyhedralEndpointGroup basis) : Set ℝ :=
  {r | ∃ U : torusPolyhedralOneChains basis,
    (torusPolyhedralOneChainModTwo basis U : TorusPolyhedralEndpointGroup basis) = q ∧
    r = U.val.variation.real univ}

private theorem torusPolyhedralEndpointMassCosts_nonempty (q : TorusPolyhedralEndpointGroup basis) :
    (torusPolyhedralEndpointMassCosts q).Nonempty := by
  obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective q
  obtain ⟨U, rfl⟩ := QuotientAddGroup.mk_surjective x
  exact ⟨_, U, rfl, rfl⟩

private theorem torusPolyhedralEndpointMassCosts_bddBelow (q : TorusPolyhedralEndpointGroup basis) :
    BddBelow (torusPolyhedralEndpointMassCosts q) := ⟨0, by rintro _ ⟨_, _, rfl⟩; positivity⟩

/-- The endpoint flat norm is the infimum of the masses of segment chains
joining the prescribed mod-two endpoints. -/
theorem norm_torusPolyhedralEndpointGroup_eq_inf_mass (q : TorusPolyhedralEndpointGroup basis) :
    letI := torusAmbientPolyhedralFlatGroup basis
    ‖q‖ = sInf (torusPolyhedralEndpointMassCosts q) := by
  let _ := torusAmbientPolyhedralFlatGroup basis
  let B := torusPolyhedralBoundary basis
  let F := torusPolyhedralOneChainModTwo basis
  let Q := torusPolyhedralEndpointQuotientNormed basis
  have hBound (y : TorusPolyhedralOneChainsModTwo basis) : BddBelow (torusPolyhedralOneChainFlatCosts y) :=
    ⟨0, by rintro _ ⟨U, v, _, rfl⟩; exact add_nonneg ENNReal.toReal_nonneg (norm_nonneg _)⟩
  have hPure (U : torusPolyhedralOneChains basis) : U.val.variation.real univ ∈ torusPolyhedralOneChainFlatCosts (F U) := by
    refine ⟨U, 0, by rw [map_zero, add_zero], ?_⟩
    change _ = _ + ‖(0 : Lp ℝ 1 (latticeArea basis))‖
    rw [norm_zero, add_zero]
  apply le_antisymm
  · apply le_csInf (torusPolyhedralEndpointMassCosts_nonempty q)
    rintro _ ⟨U, hU, rfl⟩
    have hQ : ‖Q (F U)‖ ≤ ‖F U‖ := QuotientAddGroup.norm_mk_le_norm
    change Q (F U) = q at hU
    rw [hU] at hQ
    exact hQ.trans (csInf_le (hBound (F U)) (hPure U))
  · apply QuotientAddGroup.le_norm_iff.mpr
    intro y hy
    change Q y = q at hy
    change _ ≤ sInf (torusPolyhedralOneChainFlatCosts y)
    have hN : (torusPolyhedralOneChainFlatCosts y).Nonempty := by
      obtain ⟨U, rfl⟩ := QuotientAddGroup.mk_surjective y
      exact ⟨_, hPure U⟩
    apply le_csInf hN
    rintro _ ⟨U, v, hV, rfl⟩
    have hBd : torusPolyhedralEndpointModTwo basis (F (B v)) = 0 := by
      rw [← torusPolyhedralBoundaryInclusion_boundaryModTwo]
      exact torusPolyhedralEndpointModTwo_boundaryInclusion _
    have hEq : Q (F U) = q := by
      rw [← hy, hV]
      apply (torusPolyhedralEndpointQuotient_eq_iff _ _).mpr
      rw [map_add, map_add, hBd, add_zero]
    exact (csInf_le (torusPolyhedralEndpointMassCosts_bddBelow q) ⟨U, hEq, rfl⟩).trans
      (le_add_of_nonneg_right (norm_nonneg _))

end MinMax.FlatTorus
