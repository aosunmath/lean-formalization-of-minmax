import MinMax.FlatTorus.QuotientRelativeBoundaryCompletionComparison

/-! # The relative boundary completion in the lifted quotient flat metric -/

namespace MinMax.FlatTorus.AffineTorusAction

open Function Set Topology UniformSpace

variable {G : Type*} [Group G] [Fintype G] {basis : LatticeBasis} (A : AffineTorusAction G basis)

attribute [local instance] torusAmbientPolyhedralFlatGroup

/-- The completed relative polyhedral boundary space is isometric to the
quotient indicator filling classes with their lifted flat metric. -/
private noncomputable def relativePolyhedralBoundaryCompletionIsometryWithEval
    (hEffective : ∀ g : G, A.linear g = 1 → A.translation g = 0 → g = 1) :
    letI := A.torusMulAction
    letI := quotientLiftedIndicatorFlatMetric (G := G) (basis := basis)
    {e : A.completedRelativePolyhedralBoundaries ≃ᵢ IndicatorFilling.ComplementQuotient (torusOrbitArea G basis) //
      ∀ x : A.completedRelativePolyhedralBoundaries,
        A.quotientAmbientBoundary (e x) = A.relativePolyhedralTransferOneCompletion x.val} := by
  let _ := A.torusMulAction
  let _ := quotientLiftedIndicatorFlatMetric (G := G) (basis := basis)
  let T := A.relativePolyhedralTransferOneCompletion
  let Q := A.quotientAmbientBoundary
  have hRange : T '' A.completedRelativePolyhedralBoundaries = range Q :=
    A.image_completedRelativePolyhedralBoundaries_eq_range_quotientAmbientBoundary hEffective
  let F (x : A.completedRelativePolyhedralBoundaries) : range Q :=
    ⟨T x.val, hRange ▸ mem_image_of_mem T x.property⟩
  let J (q : IndicatorFilling.ComplementQuotient (torusOrbitArea G basis)) : range Q :=
    ⟨Q q, mem_range_self _⟩
  have hF : Bijective F := by
    refine ⟨?_, ?_⟩
    · intro x y h
      exact (A.isClosedEmbedding_relativePolyhedralBoundaryTransfer hEffective).injective
        (congrArg Subtype.val h)
    · intro z
      have hz : z.val ∈ T '' A.completedRelativePolyhedralBoundaries := by
        rw [hRange]
        exact z.property
      obtain ⟨x, hx, hz⟩ := hz
      exact ⟨⟨x, hx⟩, Subtype.ext hz⟩
  have hJ : Bijective J := by
    refine ⟨?_, ?_⟩
    · intro x y h
      exact A.isClosedEmbedding_quotientAmbientBoundary.injective (congrArg Subtype.val h)
    · intro z
      obtain ⟨q, hq⟩ := z.property
      exact ⟨q, Subtype.ext hq⟩
  let eQ := Equiv.ofBijective J hJ
  let e := (Equiv.ofBijective F hF).trans eQ.symm
  have hEval (x : A.completedRelativePolyhedralBoundaries) : Q (e x) = T x.val :=
    congrArg Subtype.val (eQ.apply_symm_apply (F x))
  refine ⟨⟨e, Isometry.of_dist_eq ?_⟩, hEval⟩
  intro x y
  have hQ := A.dist_quotientAmbientBoundary (e x) (e y)
  change dist (Q (e x)) (Q (e y)) = (Nat.card G : ℝ) * dist (e x) (e y) at hQ
  rw [hEval, hEval, Nat.card_eq_fintype_card] at hQ
  have hT := A.dist_relativePolyhedralTransferOneCompletion_eq_card_mul hEffective x.property y.property
  exact mul_left_cancel₀ (by exact_mod_cast Fintype.card_ne_zero) (hQ.symm.trans hT)

/-- Completion identifies relative boundaries with the quotient flat filling classes. -/
noncomputable def relativePolyhedralBoundaryCompletionIsometry
    (hEffective : ∀ g : G, A.linear g = 1 → A.translation g = 0 → g = 1) :
    letI := A.torusMulAction
    letI := quotientLiftedIndicatorFlatMetric (G := G) (basis := basis)
    A.completedRelativePolyhedralBoundaries ≃ᵢ IndicatorFilling.ComplementQuotient (torusOrbitArea G basis) :=
  (A.relativePolyhedralBoundaryCompletionIsometryWithEval hEffective).val

/-- In the relative boundary isometry, the underlying ambient class is the torus transfer. -/
theorem quotientAmbientBoundary_relativePolyhedralBoundaryCompletionIsometry
    (hEffective : ∀ g : G, A.linear g = 1 → A.translation g = 0 → g = 1)
    (x : A.completedRelativePolyhedralBoundaries) :
    letI := A.torusMulAction
    letI := quotientLiftedIndicatorFlatMetric (G := G) (basis := basis)
    A.quotientAmbientBoundary (A.relativePolyhedralBoundaryCompletionIsometry hEffective x) =
      A.relativePolyhedralTransferOneCompletion x.val :=
  (A.relativePolyhedralBoundaryCompletionIsometryWithEval hEffective).property x

end MinMax.FlatTorus.AffineTorusAction
