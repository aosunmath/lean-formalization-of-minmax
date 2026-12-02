import MinMax.FlatTorus.QuotientRelativeBoundaryFlatComparison
import MinMax.VolumeSpectrum.ScaledDistanceClosure

/-! # Identification of the relative boundary completion with quotient fillings -/

namespace MinMax.FlatTorus.AffineTorusAction

open Function Set Topology UniformSpace

variable {G : Type*} [Group G] [Fintype G] {basis : LatticeBasis} (A : AffineTorusAction G basis)

attribute [local instance] torusAmbientPolyhedralFlatGroup

private theorem dist_relativePolyhedralTransferOneCompletion_on_polyhedralBoundaries
    (hEffective : ∀ g : G, A.linear g = 1 → A.translation g = 0 → g = 1) :
    ∀ ⦃x⦄, x ∈ range (fun v : A.RelativePolyhedralTwoChains =>
      (A.relativePolyhedralBoundaryTwo v : Completion A.RelativePolyhedralOneChains)) →
    ∀ ⦃y⦄, y ∈ range (fun v : A.RelativePolyhedralTwoChains =>
      (A.relativePolyhedralBoundaryTwo v : Completion A.RelativePolyhedralOneChains)) →
    dist (A.relativePolyhedralTransferOneCompletion x) (A.relativePolyhedralTransferOneCompletion y) =
      (Fintype.card G : ℝ) * dist x y := by
  rintro _ ⟨v, rfl⟩ _ ⟨w, rfl⟩
  rw [A.relativePolyhedralTransferOneCompletion_coe, A.relativePolyhedralTransferOneCompletion_coe,
    Completion.dist_eq, Completion.dist_eq, dist_eq_norm, dist_eq_norm, ← map_sub, ← map_sub]
  exact A.norm_relativePolyhedralTransferOne_boundaryTwo_eq_card_mul hEffective (v - w)

/-- Transfer multiplies distances on the closed relative boundary space by
the affine covering degree. -/
theorem dist_relativePolyhedralTransferOneCompletion_eq_card_mul
    (hEffective : ∀ g : G, A.linear g = 1 → A.translation g = 0 → g = 1)
    {x y : Completion A.RelativePolyhedralOneChains}
    (hx : x ∈ A.completedRelativePolyhedralBoundaries) (hy : y ∈ A.completedRelativePolyhedralBoundaries) :
    dist (A.relativePolyhedralTransferOneCompletion x) (A.relativePolyhedralTransferOneCompletion y) =
      (Fintype.card G : ℝ) * dist x y :=
  MinMax.dist_eq_mul_dist_on_closure A.relativePolyhedralTransferOneCompletion.continuous
    (A.dist_relativePolyhedralTransferOneCompletion_on_polyhedralBoundaries hEffective) hx hy

/-- The transfer of the closed relative boundary space is a closed embedding. -/
theorem isClosedEmbedding_relativePolyhedralBoundaryTransfer
    (hEffective : ∀ g : G, A.linear g = 1 → A.translation g = 0 → g = 1) :
    IsClosedEmbedding (fun x : A.completedRelativePolyhedralBoundaries => A.relativePolyhedralTransferOneCompletion x.val) :=
  MinMax.isClosedEmbedding_restrict_closure_of_dist_eq_mul
    A.relativePolyhedralTransferOneCompletion.continuous (Nat.cast_pos.mpr Fintype.card_pos)
    (A.dist_relativePolyhedralTransferOneCompletion_on_polyhedralBoundaries hEffective)

/-- The range of completed relative boundary transfer is the lifted quotient
indicator boundary space. -/
theorem image_completedRelativePolyhedralBoundaries_eq_range_quotientAmbientBoundary
    (hEffective : ∀ g : G, A.linear g = 1 → A.translation g = 0 → g = 1) :
    letI := A.torusMulAction
    A.relativePolyhedralTransferOneCompletion '' A.completedRelativePolyhedralBoundaries =
      range A.quotientAmbientBoundary := by
  let _ := A.torusMulAction
  let W := A.relativePolyhedralTransferOneCompletion '' A.completedRelativePolyhedralBoundaries
  have hW : IsClosed W := by
    rw [show W = range (fun x : A.completedRelativePolyhedralBoundaries =>
        A.relativePolyhedralTransferOneCompletion x.val) by
      ext y
      constructor
      · rintro ⟨x, hx, rfl⟩
        exact ⟨⟨x, hx⟩, rfl⟩
      · rintro ⟨x, rfl⟩
        exact ⟨x.val, x.property, rfl⟩]
    exact (A.isClosedEmbedding_relativePolyhedralBoundaryTransfer hEffective).isClosed_range
  change W = range A.quotientAmbientBoundary
  exact hW.closure_eq ▸ A.closure_image_completedRelativePolyhedralBoundaries_eq_range_quotientAmbientBoundary hEffective

end MinMax.FlatTorus.AffineTorusAction
