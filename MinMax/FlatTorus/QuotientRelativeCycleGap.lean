import MinMax.FlatTorus.QuotientRegularArcMass
import MinMax.FlatTorus.QuotientRelativePolyhedralFlatNorm
import MinMax.FlatTorus.QuotientRelativeTransferInjective
import MinMax.FlatTorus.QuotientSmallRelativeCycle

/-! # Nonboundary relative cycles have a positive flat gap -/

namespace MinMax.FlatTorus.AffineTorusAction

open MeasureTheory Set
open scoped ENNReal

variable {G : Type*} [Group G] [Fintype G] {basis : LatticeBasis} (A : AffineTorusAction G basis)

attribute [local instance] torusAmbientPolyhedralFlatGroup

/-- A reduced segment family represents a relative polyhedral chain with
total length bounded by the mass of every oriented lift. -/
theorem exists_relativePolyhedralSegment_family_length_le_lift
    (hEffective : ∀ g : G, A.linear g = 1 → A.translation g = 0 → g = 1)
    (U : torusPolyhedralOneChains basis) :
    ∃ s : Finset (ShortTorusSegment basis),
      A.projectRelativePolyhedralOne (torusPolyhedralOneChainModTwo basis U) =
        ∑ P ∈ s, A.relativePolyhedralSegment P.start P.finish ∧
      (∑ P ∈ s, ‖P.finish - P.start‖) ≤ U.val.variation.real univ := by
  let x := A.projectRelativePolyhedralOne (torusPolyhedralOneChainModTwo basis U)
  obtain ⟨s, hX, _, hLength, hVar⟩ := A.exists_relativePolyhedralLift_normalForm_and_variation hEffective x
  refine ⟨s, hX, ?_⟩
  rw [hLength] at hVar
  have hLift : torusPolyhedralOneChainModTwo basis (A.orbitPolyhedralLift U) =
      A.relativePolyhedralTransferOne x := by
    dsimp only [x]
    rw [A.relativePolyhedralTransferOne_project, A.orbitPolyhedralTransfer_mk]
  have hM := torusPolyhedralModTwoVariation_le _ _ hLift
  have hTotal := hM univ
  rw [hVar] at hTotal
  have hReal := ENNReal.toReal_mono (measure_ne_top _ _) hTotal
  rw [ENNReal.toReal_mul, ENNReal.toReal_natCast,
    ENNReal.toReal_ofReal (Finset.sum_nonneg fun _ _ => norm_nonneg _)] at hReal
  exact le_of_mul_le_mul_left (hReal.trans (A.mass_orbitPolyhedralLift_le U)) (Nat.cast_pos.mpr Fintype.card_pos)

/-- Every relative polyhedral cycle of sufficiently small flat norm is a
polyhedral boundary. Its small residual is itself a cycle and can be filled
inside the local cone balls. -/
theorem exists_pos_relativePolyhedralCycle_flatGap
    (hEffective : ∀ g : G, A.linear g = 1 → A.translation g = 0 → g = 1) :
    letI := A.torusMulAction
    ∃ δ > (0 : ℝ), ∀ x : A.RelativePolyhedralOneChains,
      A.relativePolyhedralBoundaryOne x = 0 → ‖x‖ < δ → x ∈ range A.relativePolyhedralBoundaryTwo := by
  let _ := A.torusMulAction
  let _ := A.orbitMetric
  obtain ⟨δ, hδ, hFill⟩ := A.exists_relativePolyhedralFilling_of_shortSegments hEffective
  refine ⟨δ, hδ, fun x hx hD => ?_⟩
  rw [A.norm_relativePolyhedralOne_eq_sInf_flatCosts] at hD
  obtain ⟨_, ⟨U, v, hDecomp, rfl⟩, hCost⟩ := exists_lt_of_csInf_lt (A.relativePolyhedralFlatCosts_nonempty x) hD
  let R := A.projectRelativePolyhedralOne (torusPolyhedralOneChainModTwo basis U)
  have hR : A.relativePolyhedralBoundaryOne R = 0 := by
    rw [hDecomp, map_add, A.relativePolyhedralBoundaryOne_boundaryTwo, add_zero] at hx
    exact hx
  have hMass : U.val.variation.real univ < δ :=
    (le_add_of_nonneg_right (norm_nonneg v.val)).trans_lt hCost
  obtain ⟨s, hs, hL⟩ := A.exists_relativePolyhedralSegment_family_length_le_lift hEffective U
  rw [show R = _ from hs] at hR
  obtain ⟨w, hw⟩ := hFill s ShortTorusSegment.start ShortTorusSegment.finish (hL.trans_lt hMass) hR
  refine ⟨w + A.projectRelativePolyhedralTwo v, ?_⟩
  rw [map_add, hw, ← hs, ← hDecomp]

end MinMax.FlatTorus.AffineTorusAction
