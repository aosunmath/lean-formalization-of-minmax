import MinMax.FlatTorus.QuotientRegularSegmentSheetRigidity
import MinMax.FlatTorus.QuotientRelativeSegmentNormalForm
import MinMax.FlatTorus.QuotientRelativeSegmentTransferMass
import MinMax.FlatTorus.TorusAmbientArcMass

/-! # Mass-preserving certificates and injectivity of relative transfer -/

namespace MinMax.FlatTorus.AffineTorusAction

open Function MeasureTheory Set
open scoped ENNReal

variable {G : Type*} [Group G] [Fintype G] {basis : LatticeBasis} (A : AffineTorusAction G basis)

omit [Fintype G] in
theorem eq_one_of_regularSegment_carrier_fixed (P : ShortTorusSegment basis)
    (hShort : P.StronglyShort) (hRegular : A.regularSegmentInterior P) (g : G)
    (hCarrier : (A.smulHomeomorph g) '' P.carrier = P.carrier) : g = 1 := by
  let _ := A.torusMulAction
  let t := ShortTorusSegment.midpointParameter
  have ht : t ∈ Ioo (0 : unitInterval) 1 := by
    change (0 : ℝ) < (t : ℝ) ∧ (t : ℝ) < 1
    norm_num [t, ShortTorusSegment.midpointParameter]
  have h := (A.mem_regularOrbitLocus_torusOrbitProjection_iff _).mp (hRegular t ht)
  exact h g (A.smul_midpoint_eq_of_carrier_eq P hShort g hCarrier)

omit [Fintype G] in
/-- The lifted carriers of a reduced regular segment family are distinct
and pairwise disjoint up to length zero. -/
theorem regularNormalForm_lifts_injective_and_aeDisjoint (s : Finset (ShortTorusSegment basis))
    (hRegular : ∀ P ∈ s, P.StronglyShort ∧ A.regularSegmentInterior P)
    (hOrbit : (s : Set (ShortTorusSegment basis)).Pairwise fun P Q =>
      ∀ g : G, (A.smulHomeomorph g) '' P.carrier ≠ Q.carrier)
    (hOverlap : ∀ P ∈ s, ∀ Q ∈ s, ∀ g k : G,
      (A.smulHomeomorph g) '' P.carrier = (A.smulHomeomorph k) '' Q.carrier ∨
        AEDisjoint (μH[1] : Measure (Torus basis))
          ((A.smulHomeomorph g) '' P.carrier) ((A.smulHomeomorph k) '' Q.carrier)) :
    (Injective fun i : s × G => (A.smulHomeomorph i.2) '' i.1.val.carrier) ∧
      Pairwise fun i j : s × G => AEDisjoint (μH[1] : Measure (Torus basis))
        ((A.smulHomeomorph i.2) '' i.1.val.carrier) ((A.smulHomeomorph j.2) '' j.1.val.carrier) := by
  have hInj := A.injective_relativeSegmentCarrier_lifts s hOrbit (fun P hP g hg =>
    A.eq_one_of_regularSegment_carrier_fixed P (hRegular P hP).1 (hRegular P hP).2 g hg)
  exact ⟨hInj, fun i j hne => (hOverlap i.1.val i.1.property j.1.val j.1.property i.2 j.2).resolve_left
    (fun h => hne (hInj h))⟩

/-- A relative chain has a reduced finite segment representative whose
total length is its variation and whose transferred variation scales by the degree. -/
theorem exists_relativePolyhedralLift_normalForm_and_variation
    (hEffective : ∀ g : G, A.linear g = 1 → A.translation g = 0 → g = 1)
    (x : A.RelativePolyhedralOneChains) :
    ∃ s : Finset (ShortTorusSegment basis), x = ∑ P ∈ s, A.relativeShortSegmentChain P ∧
      let U : torusPolyhedralOneChains basis := ∑ P ∈ s, ⟨P.vectorMeasure, P.vectorMeasure_mem_polyhedral⟩
      A.projectRelativePolyhedralOne (torusPolyhedralOneChainModTwo basis U) = x ∧
      U.val.variation univ = ENNReal.ofReal (∑ P ∈ s, ‖P.finish - P.start‖) ∧
      torusPolyhedralModTwoVariation (A.relativePolyhedralTransferOne x) univ =
        (Fintype.card G : ℝ≥0∞) * U.val.variation univ := by
  classical
  let _ := A.torusMulAction
  obtain ⟨s, hRegular, hOrbit, hOverlap, hx⟩ := A.exists_relativePolyhedralOne_regular_normalForm hEffective x
  obtain ⟨hInj, hDis⟩ := A.regularNormalForm_lifts_injective_and_aeDisjoint s hRegular hOrbit hOverlap
  have hOne (S : Set (Torus basis)) : (A.smulHomeomorph (1 : G)) '' S = S := by
    have he : (⇑(A.smulHomeomorph (1 : G)) : Torus basis → Torus basis) = id := funext (one_smul G)
    rw [he, image_id]
  have hSegmentDis : (s : Set (ShortTorusSegment basis)).Pairwise fun P Q =>
      AEDisjoint (μH[1] : Measure (Torus basis)) P.carrier Q.carrier := by
    intro P hP Q hQ hne
    let i : s × G := (⟨P, hP⟩, 1)
    let j : s × G := (⟨Q, hQ⟩, 1)
    have hij : i ≠ j := fun he => hne (congrArg (fun z : s × G => z.1.val) he)
    have h := hDis hij
    change AEDisjoint _ ((A.smulHomeomorph (1 : G)) '' P.carrier)
      ((A.smulHomeomorph (1 : G)) '' Q.carrier) at h
    rwa [hOne, hOne] at h
  let U : torusPolyhedralOneChains basis := ∑ P ∈ s, ⟨P.vectorMeasure, P.vectorMeasure_mem_polyhedral⟩
  have hU : U.val.variation = shortTorusSegmentCarrierMeasure s := by
    change ((torusPolyhedralOneChains basis).subtype U).variation = _
    simpa only [U, map_sum, AddSubgroup.subtype_apply] using
      variation_sum_aeDisjoint_shortTorusSegments s hSegmentDis
  have hU' : U.val.variation univ = ∑ P ∈ s, (μH[1] : Measure (Torus basis)) P.carrier := by
    rw [hU, shortTorusSegmentCarrierMeasure, Measure.restrict_apply_univ,
      measure_biUnion_finset₀ hSegmentDis (fun P _ => P.measurableSet_carrier.nullMeasurableSet)]
  refine ⟨s, hx, ?_, ?_, ?_⟩
  · rw [hx]
    simp only [map_sum, relativeShortSegmentChain]
  · change U.val.variation univ = _
    rw [hU', ENNReal.ofReal_sum_of_nonneg (fun _ _ => norm_nonneg _)]
    apply Finset.sum_congr rfl
    intro P _
    rw [← Measure.restrict_apply_univ,
      show (μH[1] : Measure (Torus basis)).restrict P.carrier = P.vectorMeasure.variation from
        (variation_torusSegmentVectorMeasure_of_length_lt_systole _ _ P.start_ne_finish P.short).symm]
    exact variation_torusSegmentVectorMeasure_univ _ _
  · change _ = (Fintype.card G : ℝ≥0∞) * U.val.variation univ
    rw [hx, A.torusPolyhedralModTwoVariation_relativeTransfer_sum_univ_of_aeDisjoint s hInj hDis, hU']

/-- A relative chain has an oriented torus representative whose mass times
the group order is the minimum torus mass of its transfer. -/
theorem exists_relativePolyhedralLift_variation_mul_card
    (hEffective : ∀ g : G, A.linear g = 1 → A.translation g = 0 → g = 1)
    (x : A.RelativePolyhedralOneChains) :
    ∃ U : torusPolyhedralOneChains basis,
      A.projectRelativePolyhedralOne (torusPolyhedralOneChainModTwo basis U) = x ∧
      torusPolyhedralModTwoVariation (A.relativePolyhedralTransferOne x) univ =
        (Fintype.card G : ℝ≥0∞) * U.val.variation univ := by
  obtain ⟨s, _, hU, _, hMass⟩ := A.exists_relativePolyhedralLift_normalForm_and_variation hEffective x
  exact ⟨∑ P ∈ s, ⟨P.vectorMeasure, P.vectorMeasure_mem_polyhedral⟩, hU, hMass⟩

/-- Relative transfer on polyhedral one-chains is injective for an effective
affine action. -/
theorem relativePolyhedralTransferOne_injective
    (hEffective : ∀ g : G, A.linear g = 1 → A.translation g = 0 → g = 1) :
    Injective A.relativePolyhedralTransferOne := by
  apply (injective_iff_map_eq_zero _).mpr
  intro x hZero
  obtain ⟨U, hx, hMass⟩ := A.exists_relativePolyhedralLift_variation_mul_card hEffective x
  rw [hZero, torusPolyhedralModTwoVariation_zero, Measure.coe_zero, Pi.zero_apply] at hMass
  have hUniv : U.val.variation univ = 0 :=
    (mul_eq_zero.mp hMass.symm).resolve_left (by exact_mod_cast Fintype.card_ne_zero)
  have hU : U = 0 := Subtype.ext (VectorMeasure.variation_eq_zero.mp (Measure.measure_univ_eq_zero.mp hUniv))
  rw [← hx, hU, map_zero, map_zero]

end MinMax.FlatTorus.AffineTorusAction
