import MinMax.FlatTorus.QuotientRelativeEndpointCompletion

/-! # Endpoint correction by relative polyhedral residuals -/

namespace MinMax.FlatTorus.AffineTorusAction

open MeasureTheory Metric Set Topology UniformSpace
open scoped ENNReal

variable {G : Type*} [Group G] {basis : LatticeBasis} (A : AffineTorusAction G basis)

attribute [local instance] torusAmbientPolyhedralFlatGroup

/-- The masses of torus lifts with the prescribed mod-two relative endpoints. -/
def relativePolyhedralEndpointMassCosts (q : A.RelativePolyhedralEndpointGroup) : Set ℝ :=
  {r | ∃ U : torusPolyhedralOneChains basis,
    A.relativePolyhedralEndpointNormed (A.projectRelativePolyhedralOne (torusPolyhedralOneChainModTwo basis U)) = q ∧
    r = U.val.variation.real univ}

private theorem relativePolyhedralEndpointMassCosts_nonempty (q : A.RelativePolyhedralEndpointGroup) :
    (A.relativePolyhedralEndpointMassCosts q).Nonempty := by
  let _ := A.torusMulAction
  obtain ⟨u, rfl⟩ := QuotientAddGroup.mk_surjective q
  obtain ⟨v, rfl⟩ := QuotientAddGroup.mk_surjective u
  obtain ⟨U, rfl⟩ := QuotientAddGroup.mk_surjective v
  exact ⟨_, U, rfl, rfl⟩

private theorem relativePolyhedralEndpointMassCosts_bddBelow (q : A.RelativePolyhedralEndpointGroup) :
    BddBelow (A.relativePolyhedralEndpointMassCosts q) := ⟨0, by rintro _ ⟨_, _, rfl⟩; positivity⟩

/-- The relative endpoint norm is the least mass cost of a segment chain
joining those endpoints. Boundaries of fillings drop out of the infimum. -/
theorem norm_relativePolyhedralEndpointGroup_eq_sInf_mass (q : A.RelativePolyhedralEndpointGroup) :
    ‖q‖ = sInf (A.relativePolyhedralEndpointMassCosts q) := by
  let _ := A.torusMulAction
  let F := A.projectRelativePolyhedralOne.comp (torusPolyhedralOneChainModTwo basis)
  let E := A.relativePolyhedralEndpointNormed
  apply le_antisymm
  · apply le_csInf (A.relativePolyhedralEndpointMassCosts_nonempty q)
    rintro _ ⟨U, hU, rfl⟩
    have hQ : ‖E (F U)‖ ≤ ‖F U‖ := QuotientAddGroup.norm_mk_le_norm
    rw [show E (F U) = q from hU] at hQ
    apply hQ.trans
    apply A.norm_relativePolyhedralOne_le_flatCost
    refine ⟨U, 0, by simp [F], ?_⟩
    change _ = _ + ‖(0 : Lp ℝ 1 (latticeArea basis))‖
    rw [norm_zero, add_zero]
  · apply QuotientAddGroup.le_norm_iff.mpr
    intro u hu
    change E u = q at hu
    rw [A.norm_relativePolyhedralOne_eq_sInf_flatCosts]
    apply le_csInf (A.relativePolyhedralFlatCosts_nonempty u)
    rintro _ ⟨U, v, hU, rfl⟩
    have hEq : E (F U) = q := by
      rw [← hu, hU]
      apply (A.relativePolyhedralEndpointNormed_eq_iff _ _).mpr
      change A.relativePolyhedralBoundaryOne (F U) =
        A.relativePolyhedralBoundaryOne (F U + A.relativePolyhedralBoundaryTwo (A.projectRelativePolyhedralTwo v))
      rw [map_add, A.relativePolyhedralBoundaryOne_boundaryTwo, add_zero]
    exact (csInf_le (A.relativePolyhedralEndpointMassCosts_bddBelow q) ⟨U, hEq, rfl⟩).trans
      (le_add_of_nonneg_right (norm_nonneg _))

private theorem variation_sub_real_univ_le (U V : torusPolyhedralOneChains basis) :
    (U - V).val.variation.real univ ≤ U.val.variation.real univ + V.val.variation.real univ := by
  change (U.val - V.val).variation.real univ ≤ _
  have h := ENNReal.toReal_mono (measure_ne_top (U.val.variation + V.val.variation) univ)
    (VectorMeasure.variation_sub_le (μ := U.val) (ν := V.val) univ)
  rwa [Measure.add_apply, ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _)] at h

/-- A relative polyhedral approximation of a completed cycle can be
corrected to have zero endpoints with additional mass at most its flat error,
up to any positive tolerance. -/
theorem exists_relativeCycle_approximation_with_zero_endpoints (x : Completion A.RelativePolyhedralOneChains)
    (hx : A.relativeEndpointCompletion x = 0) (U : torusPolyhedralOneChains basis) {ε : ℝ} (hε : 0 < ε) :
    letI := A.torusMulAction
    let F := A.projectRelativePolyhedralOne.comp (torusPolyhedralOneChainModTwo basis)
    let d := dist (F U : Completion A.RelativePolyhedralOneChains) x
    ∃ V : torusPolyhedralOneChains basis, A.relativePolyhedralBoundaryOne (F V) = 0 ∧
      dist (F V : Completion A.RelativePolyhedralOneChains) x < 2 * d + ε ∧
      V.val.variation.real univ < U.val.variation.real univ + d + ε := by
  let _ := A.torusMulAction
  dsimp only
  let F := A.projectRelativePolyhedralOne.comp (torusPolyhedralOneChainModTwo basis)
  let E := A.relativePolyhedralEndpointNormed
  let d := dist (F U : Completion A.RelativePolyhedralOneChains) x
  have hX := (A.relativeEndpointCompletion_eq_zero_iff x).mp hx
  have hE : ‖E (F U)‖ ≤ d := by
    have h := A.norm_relativeEndpointCompletion_eq_infDist (F U : Completion A.RelativePolyhedralOneChains)
    rw [A.relativeEndpointCompletion_coe, Completion.norm_coe] at h
    change ‖E (F U)‖ = _ at h
    rw [h, ← infDist_closure]
    exact infDist_le_dist_of_mem hX
  let T := A.relativePolyhedralEndpointMassCosts (E (F U))
  have hT : sInf T < d + ε := by
    rw [show sInf T = ‖E (F U)‖ from (A.norm_relativePolyhedralEndpointGroup_eq_sInf_mass _).symm]
    exact hE.trans_lt (lt_add_of_pos_right _ hε)
  obtain ⟨_, ⟨W, hW, rfl⟩, hMass⟩ := exists_lt_of_csInf_lt
    (A.relativePolyhedralEndpointMassCosts_nonempty _) hT
  have hAgree := (A.relativePolyhedralEndpointNormed_eq_iff (F W) (F U)).mp hW
  let V := U - W
  have hV : A.relativePolyhedralBoundaryOne (F V) = 0 := by
    change A.relativePolyhedralBoundaryOne (F (U - W)) = 0
    rw [map_sub, map_sub, hAgree, sub_self]
  have hFlat : dist (F V : Completion A.RelativePolyhedralOneChains)
      (F U : Completion A.RelativePolyhedralOneChains) ≤ W.val.variation.real univ := by
    have hDiff : F V - F U = -F W := by
      change F (U - W) - F U = -F W
      rw [map_sub]
      abel
    rw [Completion.dist_eq, dist_eq_norm, hDiff, norm_neg]
    apply A.norm_relativePolyhedralOne_le_flatCost
    refine ⟨W, 0, by simp [F], ?_⟩
    change _ = _ + ‖(0 : Lp ℝ 1 (latticeArea basis))‖
    rw [norm_zero, add_zero]
  have hTri := dist_triangle (F V : Completion A.RelativePolyhedralOneChains)
    (F U : Completion A.RelativePolyhedralOneChains) x
  change _ ≤ _ + d at hTri
  refine ⟨V, hV, by linarith only [hTri, hFlat, hMass], ?_⟩
  have hVar := variation_sub_real_univ_le U W
  exact hVar.trans_lt (by linarith only [hMass])

end MinMax.FlatTorus.AffineTorusAction
