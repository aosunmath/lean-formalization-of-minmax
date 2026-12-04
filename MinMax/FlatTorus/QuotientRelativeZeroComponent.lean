import MinMax.FlatTorus.QuotientFinitePerimeterPaths
import MinMax.FlatTorus.QuotientRelativeBoundaryIsometry
import MinMax.FlatTorus.QuotientRelativeCycleGap
import MinMax.FlatTorus.QuotientRelativeEndpointCompletion
import Mathlib.Topology.Connected.Clopen

/-! # The zero component of completed relative cycles -/

namespace MinMax.FlatTorus.AffineTorusAction

open Metric Set Topology UniformSpace

variable {G : Type*} [Group G] [Fintype G] {basis : LatticeBasis} (A : AffineTorusAction G basis)

attribute [local instance] torusAmbientPolyhedralFlatGroup

/-- The completed relative chain classes with zero relative endpoint. -/
def completedRelativeCycles : Set (Completion A.RelativePolyhedralOneChains) :=
  {x | A.relativeEndpointCompletion x = 0}

/-- The closed subgroup of completed relative polyhedral boundaries. -/
noncomputable def completedRelativeBoundarySubgroup : AddSubgroup (Completion A.RelativePolyhedralOneChains) :=
  (Completion.toCompl.comp A.relativePolyhedralBoundaryTwo).range.topologicalClosure

omit [Fintype G] in
theorem coe_completedRelativeBoundarySubgroup :
    (A.completedRelativeBoundarySubgroup : Set (Completion A.RelativePolyhedralOneChains)) =
      A.completedRelativePolyhedralBoundaries := rfl

/-- The polyhedral flat gap persists in the completed relative cycle space. -/
theorem exists_pos_relativeCompletedCycle_flatGap
    (hEffective : ∀ g : G, A.linear g = 1 → A.translation g = 0 → g = 1) :
    ∃ δ > (0 : ℝ), ∀ x ∈ A.completedRelativeCycles, ‖x‖ < δ → x ∈ A.completedRelativePolyhedralBoundaries := by
  let _ := A.torusMulAction
  obtain ⟨δ, hδ, hFill⟩ := A.exists_pos_relativePolyhedralCycle_flatGap hEffective
  refine ⟨δ, hδ, fun x hx hN => ?_⟩
  have hX := (A.relativeEndpointCompletion_eq_zero_iff x).mp hx
  apply Metric.mem_closure_iff.mpr
  intro ε hε
  let r := min ε (δ - ‖x‖)
  have hr : 0 < r := lt_min hε (sub_pos.mpr hN)
  obtain ⟨_, ⟨u, hu, rfl⟩, hD⟩ := (Metric.mem_closure_iff.mp hX) r hr
  have hT := dist_triangle (u : Completion A.RelativePolyhedralOneChains) x 0
  rw [dist_zero_right, dist_zero_right, Completion.norm_coe,
    dist_comm (u : Completion A.RelativePolyhedralOneChains) x] at hT
  have hU : ‖u‖ < δ := by
    have hClose := hD.trans_le (min_le_right ε (δ - ‖x‖))
    linarith only [hT, hClose]
  obtain ⟨w, rfl⟩ := hFill u hu hU
  exact ⟨_, mem_range_self w, hD.trans_le (min_le_left _ _)⟩

/-- A flat ball of uniform radius about any completed relative boundary
contains only boundaries among the completed relative cycles. -/
theorem exists_pos_relativeCompletedCycle_boundaryNeighborhood
    (hEffective : ∀ g : G, A.linear g = 1 → A.translation g = 0 → g = 1) :
    ∃ δ > (0 : ℝ), ∀ x ∈ A.completedRelativePolyhedralBoundaries,
      ∀ y ∈ A.completedRelativeCycles, dist y x < δ → y ∈ A.completedRelativePolyhedralBoundaries := by
  obtain ⟨δ, hδ, hFill⟩ := A.exists_pos_relativeCompletedCycle_flatGap hEffective
  refine ⟨δ, hδ, fun x hx y hy hD => ?_⟩
  have hC : y - x ∈ A.completedRelativeCycles := by
    change A.relativeEndpointCompletion (y - x) = 0
    rw [map_sub, (show A.relativeEndpointCompletion y = 0 from hy),
      A.relativeEndpointCompletion_eq_zero_of_mem_completedBoundaries hx, sub_zero]
  have hB := hFill (y - x) hC ((dist_eq_norm y x) ▸ hD)
  change y - x ∈ A.completedRelativeBoundarySubgroup at hB
  change x ∈ A.completedRelativeBoundarySubgroup at hx
  change y ∈ A.completedRelativeBoundarySubgroup
  simpa only [sub_add_cancel] using A.completedRelativeBoundarySubgroup.add_mem hB hx

/-- Every completed relative cycle differs from a finite polyhedral
relative cycle by a completed relative boundary. -/
theorem exists_polyhedralCycle_sub_mem_completedRelativeBoundaries
    (hEffective : ∀ g : G, A.linear g = 1 → A.translation g = 0 → g = 1)
    (x : Completion A.RelativePolyhedralOneChains) (hx : x ∈ A.completedRelativeCycles) :
    ∃ u : A.RelativePolyhedralOneChains, A.relativePolyhedralBoundaryOne u = 0 ∧
      x - (u : Completion A.RelativePolyhedralOneChains) ∈ A.completedRelativePolyhedralBoundaries := by
  obtain ⟨δ, hδ, hFill⟩ := A.exists_pos_relativeCompletedCycle_flatGap hEffective
  obtain ⟨_, ⟨u, hu, rfl⟩, hDist⟩ :=
    (Metric.mem_closure_iff.mp ((A.relativeEndpointCompletion_eq_zero_iff x).mp hx)) δ hδ
  have hU : A.relativeEndpointCompletion (u : Completion A.RelativePolyhedralOneChains) = 0 := by
    exact (A.relativeEndpointCompletion_eq_zero_iff _).mpr (subset_closure ⟨u, hu, rfl⟩)
  refine ⟨u, hu, hFill _ ?_ ?_⟩
  · change A.relativeEndpointCompletion (x - (u : Completion A.RelativePolyhedralOneChains)) = 0
    rw [map_sub, (show A.relativeEndpointCompletion x = 0 from hx), hU, sub_zero]
  · rw [← dist_eq_norm]
    exact hDist

private theorem subset_completedRelativeBoundaries_of_preconnected
    (hEffective : ∀ g : G, A.linear g = 1 → A.translation g = 0 → g = 1)
    (S : Set (Completion A.RelativePolyhedralOneChains)) (hS : IsPreconnected S)
    (hZero : 0 ∈ S) (hCycles : S ⊆ A.completedRelativeCycles) :
    S ⊆ A.completedRelativePolyhedralBoundaries := by
  obtain ⟨δ, hδ, hSmall⟩ := A.exists_pos_relativeCompletedCycle_boundaryNeighborhood hEffective
  let B := A.completedRelativePolyhedralBoundaries
  let W := {x | x ∈ A.completedRelativeCycles ∧ δ ≤ infDist x B}
  have hW : IsClosed W := (isClosed_eq A.relativeEndpointCompletion.continuous continuous_const).inter
    (isClosed_le continuous_const (continuous_infDist_pt B))
  have hD : Disjoint B W := by
    refine disjoint_left.mpr fun x hx hw => ?_
    exact hδ.not_ge (hw.2.trans_eq (infDist_zero_of_mem hx))
  have hCov : A.completedRelativeCycles ⊆ B ∪ W := by
    intro x hx
    by_cases h : x ∈ B
    · exact Or.inl h
    · refine Or.inr ⟨hx, (le_infDist (s := B) ?_).2 ?_⟩
      · exact ⟨0, A.completedRelativeBoundarySubgroup.zero_mem⟩
      · intro y hy
        exact le_of_not_gt fun hD => h (hSmall y hy x hx hD)
  have he : S ∩ (B ∩ W) = ∅ := by rw [disjoint_iff_inter_eq_empty.mp hD, inter_empty]
  rcases (isPreconnected_iff_subset_of_disjoint_closed.mp hS) B W isClosed_closure hW (hCycles.trans hCov) he with h | h
  · exact h
  · exact (disjoint_left.mp hD (show 0 ∈ B from A.completedRelativeBoundarySubgroup.zero_mem) (h hZero)).elim

/-- The completed relative boundary space is path connected. -/
theorem isPathConnected_completedRelativePolyhedralBoundaries
    (hEffective : ∀ g : G, A.linear g = 1 → A.translation g = 0 → g = 1) :
    IsPathConnected A.completedRelativePolyhedralBoundaries := by
  let _ := A.torusMulAction
  let _ := quotientLiftedIndicatorFlatMetric (G := G) (basis := basis)
  let _ := A.pathConnectedSpace_quotientIndicatorClasses
  let e := A.relativePolyhedralBoundaryCompletionIsometry hEffective
  let F := fun q => (e.symm q).val
  have hR : range F = A.completedRelativePolyhedralBoundaries := by
    ext x
    constructor
    · rintro ⟨q, rfl⟩
      exact (e.symm q).property
    · intro hx
      exact ⟨e ⟨x, hx⟩, congrArg Subtype.val (e.symm_apply_apply ⟨x, hx⟩)⟩
  rw [← hR]
  exact isPathConnected_range (continuous_subtype_val.comp e.symm.continuous)

/-- The zero connected component of the completed relative cycles is
exactly the completed relative polyhedral boundary space. -/
theorem connectedComponentIn_completedRelativeCycles_zero
    (hEffective : ∀ g : G, A.linear g = 1 → A.translation g = 0 → g = 1) :
    connectedComponentIn A.completedRelativeCycles 0 = A.completedRelativePolyhedralBoundaries := by
  have hZero : 0 ∈ A.completedRelativePolyhedralBoundaries := A.completedRelativeBoundarySubgroup.zero_mem
  have hSub : A.completedRelativePolyhedralBoundaries ⊆ A.completedRelativeCycles :=
    fun _ h => A.relativeEndpointCompletion_eq_zero_of_mem_completedBoundaries h
  exact Subset.antisymm
    (A.subset_completedRelativeBoundaries_of_preconnected hEffective _ isPreconnected_connectedComponentIn
      (mem_connectedComponentIn (hSub hZero)) (connectedComponentIn_subset _ _))
    (IsPreconnected.subset_connectedComponentIn
      (A.isPathConnected_completedRelativePolyhedralBoundaries hEffective).isConnected.isPreconnected hZero hSub)

/-- The zero path component is the same relative boundary space. -/
theorem pathComponentIn_completedRelativeCycles_zero
    (hEffective : ∀ g : G, A.linear g = 1 → A.translation g = 0 → g = 1) :
    pathComponentIn A.completedRelativeCycles 0 = A.completedRelativePolyhedralBoundaries := by
  have hZero : 0 ∈ A.completedRelativePolyhedralBoundaries := A.completedRelativeBoundarySubgroup.zero_mem
  have hSub : A.completedRelativePolyhedralBoundaries ⊆ A.completedRelativeCycles :=
    fun _ h => A.relativeEndpointCompletion_eq_zero_of_mem_completedBoundaries h
  exact Subset.antisymm
    (A.subset_completedRelativeBoundaries_of_preconnected hEffective _
      (isPathConnected_pathComponentIn (hSub hZero)).isConnected.isPreconnected
      (mem_pathComponentIn_self (hSub hZero)) pathComponentIn_subset)
    ((A.isPathConnected_completedRelativePolyhedralBoundaries hEffective).subset_pathComponentIn hZero hSub)

end MinMax.FlatTorus.AffineTorusAction
