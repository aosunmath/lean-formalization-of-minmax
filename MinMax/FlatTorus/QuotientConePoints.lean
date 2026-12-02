import MinMax.FlatTorus.QuotientRegularCovering
import MinMax.FlatTorus.QuotientRelativePolyhedralEndpoints

/-! # Finiteness and isolation of interior cone orbits -/

namespace MinMax.FlatTorus.AffineTorusAction

open Set Topology

variable {G : Type*} [Group G] [Finite G] {basis : LatticeBasis} (A : AffineTorusAction G basis)

/-- The interior singular orbits of the affine quotient. A singular orbit
on a mirror is excluded from this set. -/
def quotientConeLocus : letI := A.torusMulAction; Set (TorusOrbit G basis) :=
  letI := A.torusMulAction
  A.regularOrbitLocusᶜ \ A.quotientMirrorLocus

/-- The quotient mirror locus is closed. -/
theorem isClosed_quotientMirrorLocus : letI := A.torusMulAction; IsClosed A.quotientMirrorLocus := by
  let _ := A.torusMulAction
  let _ := A.orbitMetric
  exact (A.isClosed_reversingFixedPoints.isCompact.image (continuous_torusOrbitProjection G basis)).isClosed

/-- For an effective finite affine action there are finitely many interior cone orbits. -/
theorem finite_quotientConeLocus
    (hEff : ∀ g : G, A.linear g = 1 → A.translation g = 0 → g = 1) :
    letI := A.torusMulAction
    A.quotientConeLocus.Finite := by
  let _ := A.torusMulAction
  let q := torusOrbitProjection G basis
  let H := {g : G // g ≠ 1 ∧ 0 < LinearMap.det (A.linear g).toLinearMap}
  let S (g : H) : Set (TorusOrbit G basis) := q '' {x | A.smulHomeomorph g.val x = x}
  have hS : (⋃ g : H, S g).Finite :=
    finite_iUnion fun g => (A.finite_fixedSet_of_det_pos_of_effective hEff g.val g.property.1 g.property.2).image q
  apply hS.subset
  intro y hy
  obtain ⟨x, rfl⟩ := Quotient.mk''_surjective y
  have hSing : q x ∉ A.regularOrbitLocus := hy.1
  have hStab : ∃ g : G, g ≠ 1 ∧ A.smulHomeomorph g x = x := by
    by_contra hn
    push Not at hn
    have hx : MulAction.stabilizer G x = ⊥ := by
      apply le_antisymm _ bot_le
      intro g hg
      rw [Subgroup.mem_bot]
      by_contra hne
      exact hn g hne hg
    exact hSing (mem_image_of_mem q hx)
  obtain ⟨g, hne, hFix⟩ := hStab
  rcases det_isometry_eq_one_or_neg_one (A.linear g) with hDet | hDet
  · have hPos : 0 < LinearMap.det (A.linear g).toLinearMap := by rw [hDet]; exact one_pos
    exact mem_iUnion.mpr ⟨⟨g, hne, hPos⟩, x, hFix, rfl⟩
  · have hNeg : LinearMap.det (A.linear g).toLinearMap < 0 := by rw [hDet]; norm_num
    exact (hy.2 (mem_image_of_mem q ⟨g, hNeg, hFix⟩)).elim

/-- Every interior cone orbit has an open neighborhood containing no
other singular orbit, including mirror orbits. -/
theorem exists_regular_punctured_neighborhood_of_quotientConeLocus
    (hEff : ∀ g : G, A.linear g = 1 → A.translation g = 0 → g = 1) :
    letI := A.torusMulAction
    ∀ y ∈ A.quotientConeLocus, ∃ U : Set (TorusOrbit G basis), IsOpen U ∧ y ∈ U ∧
      U \ {y} ⊆ A.regularOrbitLocus := by
  let _ := A.torusMulAction
  let _ := A.orbitMetric
  intro y hy
  let S := A.quotientMirrorLocus ∪ (A.quotientConeLocus \ {y})
  have hS : IsClosed S := A.isClosed_quotientMirrorLocus.union
    ((A.finite_quotientConeLocus hEff).subset sdiff_subset).isClosed
  refine ⟨Sᶜ, hS.isOpen_compl, ?_, ?_⟩
  · exact fun h => h.elim hy.2 fun h' => h'.2 (mem_singleton y)
  · intro z hz
    by_contra hReg
    by_cases hMir : z ∈ A.quotientMirrorLocus
    · exact hz.1 (Or.inl hMir)
    · exact hz.1 (Or.inr ⟨⟨hReg, hMir⟩, hz.2⟩)

end MinMax.FlatTorus.AffineTorusAction
