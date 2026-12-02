import MinMax.FlatTorus.TorusPolyhedralReducedChains

/-! # The intrinsic length measure of polyhedral mod-two torus chains -/

namespace MinMax.FlatTorus

open MeasureTheory Set
open scoped ENNReal

variable {basis : LatticeBasis}

/-- The minimum variation measure among the oriented representatives of a
mod-two polyhedral chain. -/
noncomputable def torusPolyhedralModTwoVariation (x : TorusPolyhedralOneChainsModTwo basis) :
    Measure (Torus basis) :=
  (exists_polyhedralOneChain_leastVariation x).choose.val.variation

theorem exists_torusPolyhedralModTwoVariation_realization (x : TorusPolyhedralOneChainsModTwo basis) :
    ∃ U : torusPolyhedralOneChains basis, torusPolyhedralOneChainModTwo basis U = x ∧
      U.val.variation = torusPolyhedralModTwoVariation x :=
  ⟨_, (exists_polyhedralOneChain_leastVariation x).choose_spec.choose_spec.1, rfl⟩

theorem torusPolyhedralModTwoVariation_le (x : TorusPolyhedralOneChainsModTwo basis)
    (U : torusPolyhedralOneChains basis) (hU : torusPolyhedralOneChainModTwo basis U = x) :
    torusPolyhedralModTwoVariation x ≤ U.val.variation :=
  (exists_polyhedralOneChain_leastVariation x).choose_spec.choose_spec.2.2 U hU

theorem torusPolyhedralModTwoVariation_eq_of_least (x : TorusPolyhedralOneChainsModTwo basis)
    (U : torusPolyhedralOneChains basis) (hU : torusPolyhedralOneChainModTwo basis U = x)
    (hMin : ∀ V : torusPolyhedralOneChains basis, torusPolyhedralOneChainModTwo basis V = x →
      U.val.variation ≤ V.val.variation) :
    torusPolyhedralModTwoVariation x = U.val.variation := by
  obtain ⟨V, hV, hVar⟩ := exists_torusPolyhedralModTwoVariation_realization x
  exact le_antisymm (torusPolyhedralModTwoVariation_le x U hU) (hVar ▸ hMin V hV)

theorem torusPolyhedralModTwoVariation_reduced (s : Finset (ShortTorusSegment basis))
    (h : (s : Set (ShortTorusSegment basis)).Pairwise fun P Q =>
      AEDisjoint (μH[1] : Measure (Torus basis)) P.carrier Q.carrier) :
    torusPolyhedralModTwoVariation
      (∑ P ∈ s, torusPolyhedralOneChainModTwo basis ⟨P.vectorMeasure, P.vectorMeasure_mem_polyhedral⟩) =
        shortTorusSegmentCarrierMeasure s := by
  let U : torusPolyhedralOneChains basis := ∑ P ∈ s, ⟨P.vectorMeasure, P.vectorMeasure_mem_polyhedral⟩
  have hU : U.val.variation = shortTorusSegmentCarrierMeasure s := by
    change ((torusPolyhedralOneChains basis).subtype U).variation = _
    simpa only [U, map_sum, AddSubgroup.subtype_apply] using
      variation_sum_aeDisjoint_shortTorusSegments s h
  rw [← hU]
  refine torusPolyhedralModTwoVariation_eq_of_least _ U (map_sum _ _ _) ?_
  intro V hV
  rw [hU]
  exact variation_le_of_reduced_shortTorusSegment_family s h V hV

instance instIsFiniteMeasureTorusPolyhedralModTwoVariation (x : TorusPolyhedralOneChainsModTwo basis) :
    IsFiniteMeasure (torusPolyhedralModTwoVariation x) := by
  obtain ⟨U, _, hU⟩ := exists_torusPolyhedralModTwoVariation_realization x
  rw [← hU]
  infer_instance

@[simp] theorem torusPolyhedralModTwoVariation_zero :
    torusPolyhedralModTwoVariation (0 : TorusPolyhedralOneChainsModTwo basis) = 0 := by
  have h := torusPolyhedralModTwoVariation_le 0 (0 : torusPolyhedralOneChains basis) (map_zero _)
  exact le_antisymm (by simpa using h) (Measure.le_iff.mpr fun S _ => by simp)

@[simp] theorem torusPolyhedralModTwoVariation_eq_zero (x : TorusPolyhedralOneChainsModTwo basis) :
    torusPolyhedralModTwoVariation x = 0 ↔ x = 0 := by
  constructor
  · intro hx
    obtain ⟨U, hU, hVar⟩ := exists_torusPolyhedralModTwoVariation_realization x
    have hZero : U.val = 0 := VectorMeasure.variation_eq_zero.mp (hVar.trans hx)
    rw [← hU, show U = 0 from Subtype.ext hZero, map_zero]
  · rintro rfl
    exact torusPolyhedralModTwoVariation_zero

theorem torusPolyhedralModTwoVariation_add_le (x y : TorusPolyhedralOneChainsModTwo basis) :
    torusPolyhedralModTwoVariation (x + y) ≤ torusPolyhedralModTwoVariation x + torusPolyhedralModTwoVariation y := by
  obtain ⟨U, hU, hU'⟩ := exists_torusPolyhedralModTwoVariation_realization x
  obtain ⟨V, hV, hV'⟩ := exists_torusPolyhedralModTwoVariation_realization y
  have hUV : torusPolyhedralOneChainModTwo basis (U + V) = x + y := by rw [map_add, hU, hV]
  apply (torusPolyhedralModTwoVariation_le _ _ hUV).trans
  rw [← hU', ← hV']
  change (U.val + V.val).variation ≤ U.val.variation + V.val.variation
  exact Measure.le_iff.mpr fun S _ => VectorMeasure.variation_add_le (μ := U.val) (ν := V.val) S

/-- Affine isometries transport the least variation measure of a mod-two
chain by ordinary measure pushforward. -/
theorem AffineTorusAction.torusPolyhedralModTwoVariation_push {G : Type*} [Group G]
    (A : AffineTorusAction G basis) (g : G) (x : TorusPolyhedralOneChainsModTwo basis) :
    torusPolyhedralModTwoVariation (A.pushPolyhedralOneChainModTwo g x) =
      (torusPolyhedralModTwoVariation x).map (A.smulHomeomorph g) := by
  obtain ⟨U, hU, hU'⟩ := exists_torusPolyhedralModTwoVariation_realization x
  rw [← hU', ← A.variation_pushPolyhedralOneChain]
  refine torusPolyhedralModTwoVariation_eq_of_least _ _ ?_ ?_
  · rw [← A.pushPolyhedralOneChainModTwo_mk, hU]
  · intro V hV
    have hBack : torusPolyhedralOneChainModTwo basis (A.pushPolyhedralOneChain g⁻¹ V) = x := by
      rw [← A.pushPolyhedralOneChainModTwo_mk, hV, ← A.pushPolyhedralOneChainModTwo_mul,
        inv_mul_cancel, A.pushPolyhedralOneChainModTwo_one]
    have hLe := Measure.map_mono (torusPolyhedralModTwoVariation_le _ _ hBack)
      (A.smulHomeomorph g).continuous.measurable
    rw [← hU', ← A.variation_pushPolyhedralOneChain, ← A.variation_pushPolyhedralOneChain,
      ← A.pushPolyhedralOneChain_mul, mul_inv_cancel, A.pushPolyhedralOneChain_one] at hLe
    exact hLe

/-- Every affine-invariant mod-two polyhedral chain has invariant length measure. -/
theorem AffineTorusAction.torusPolyhedralModTwoVariation_invariant {G : Type*} [Group G]
    (A : AffineTorusAction G basis) {x : TorusPolyhedralOneChainsModTwo basis}
    (hx : ∀ g : G, A.pushPolyhedralOneChainModTwo g x = x) (g : G) :
    (torusPolyhedralModTwoVariation x).map (A.smulHomeomorph g) = torusPolyhedralModTwoVariation x := by
  rw [← A.torusPolyhedralModTwoVariation_push, hx]

end MinMax.FlatTorus
