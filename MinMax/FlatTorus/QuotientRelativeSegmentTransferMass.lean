import MinMax.FlatTorus.QuotientRelativeSegmentReduction
import MinMax.FlatTorus.TorusPolyhedralModTwoVariation

/-! # Variation of a full finite family of regular sheets -/

namespace MinMax.FlatTorus.AffineTorusAction

open Function MeasureTheory Set
open scoped ENNReal Pointwise

variable {G : Type*} [Group G] [Fintype G] {basis : LatticeBasis} (A : AffineTorusAction G basis)

/-- If all the lifted carriers in a finite family are distinct and meet
only in length-null sets, their transfer has the Hausdorff length measure
of their union. -/
theorem torusPolyhedralModTwoVariation_relativeTransfer_sum_of_aeDisjoint
    (s : Finset (ShortTorusSegment basis))
    (hInjective : Injective fun i : s × G => (A.smulHomeomorph i.2) '' i.1.val.carrier)
    (hDis : Pairwise fun i j : s × G => AEDisjoint (μH[1] : Measure (Torus basis))
      ((A.smulHomeomorph i.2) '' i.1.val.carrier) ((A.smulHomeomorph j.2) '' j.1.val.carrier)) :
    torusPolyhedralModTwoVariation (A.relativePolyhedralTransferOne
      (∑ P ∈ s, A.relativeShortSegmentChain P)) =
      (μH[1] : Measure (Torus basis)).restrict (⋃ P ∈ s, ⋃ g : G, (A.smulHomeomorph g) '' P.carrier) := by
  classical
  let atom (i : s × G) := A.mappedShortTorusSegment i.2 i.1.val
  let t := Finset.univ.image atom
  let chain (P : ShortTorusSegment basis) :=
    torusPolyhedralOneChainModTwo basis ⟨P.vectorMeasure, P.vectorMeasure_mem_polyhedral⟩
  have hCarrier (i : s × G) : (atom i).carrier = (A.smulHomeomorph i.2) '' i.1.val.carrier :=
    A.carrier_mappedShortTorusSegment i.2 i.1.val
  have hAtom : Injective atom := by
    intro i j h
    apply hInjective
    change (A.smulHomeomorph i.2) '' i.1.val.carrier = (A.smulHomeomorph j.2) '' j.1.val.carrier
    rw [← hCarrier i, ← hCarrier j, h]
  have hPair : (t : Set (ShortTorusSegment basis)).Pairwise fun P Q =>
      AEDisjoint (μH[1] : Measure (Torus basis)) P.carrier Q.carrier := by
    intro P hP Q hQ hne
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hP
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hQ
    rw [hCarrier, hCarrier]
    exact hDis (ne_of_apply_ne atom hne)
  have hImage (g : G) (P : ShortTorusSegment basis) :
      A.pushPolyhedralOneChainModTwo g (chain P) = chain (A.mappedShortTorusSegment g P) := by
    unfold chain
    rw [A.pushPolyhedralOneChainModTwo_mk]
    apply congrArg (torusPolyhedralOneChainModTwo basis)
    exact Subtype.ext (A.vectorMeasure_mappedShortTorusSegment g P).symm
  have hEq : A.relativePolyhedralTransferOne (∑ P ∈ s, A.relativeShortSegmentChain P) =
      ∑ q ∈ t, chain q := by
    simp only [map_sum, relativeShortSegmentChain, A.relativePolyhedralTransferOne_project, orbitPolyhedralTransfer]
    change (∑ P ∈ s, ∑ g : G, A.pushPolyhedralOneChainModTwo g (chain P)) = _
    calc
      _ = ∑ P ∈ s, ∑ g : G, chain (A.mappedShortTorusSegment g P) := by
        apply Finset.sum_congr rfl
        intro P _
        exact Finset.sum_congr rfl fun g _ => hImage g P
      _ = ∑ i : s × G, chain (atom i) := by
        rw [Fintype.sum_prod_type]
        exact (Finset.sum_coe_sort s (fun P => ∑ g : G, chain (A.mappedShortTorusSegment g P))).symm
      _ = _ := (Finset.sum_image hAtom.injOn).symm
  have hUnion : (⋃ P ∈ t, P.carrier) = ⋃ P ∈ s, ⋃ g : G, (A.smulHomeomorph g) '' P.carrier := by
    ext q
    simp only [mem_iUnion]
    constructor
    · rintro ⟨P, hP, hq⟩
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hP
      exact ⟨i.1.val, i.1.property, i.2, hCarrier i ▸ hq⟩
    · rintro ⟨P, hP, g, hq⟩
      let i : s × G := (⟨P, hP⟩, g)
      exact ⟨atom i, Finset.mem_image_of_mem atom (Finset.mem_univ i), (hCarrier i).symm ▸ hq⟩
  rw [hEq, torusPolyhedralModTwoVariation_reduced t hPair, shortTorusSegmentCarrierMeasure, hUnion]

omit [Fintype G] in
/-- Distinct carrier orbits with trivial setwise stabilizers give distinct
carriers for all pairs of a representative and a group element. -/
theorem injective_relativeSegmentCarrier_lifts
    (s : Finset (ShortTorusSegment basis))
    (hOrbit : (s : Set (ShortTorusSegment basis)).Pairwise fun P Q =>
      ∀ g : G, (A.smulHomeomorph g) '' P.carrier ≠ Q.carrier)
    (hFix : ∀ P ∈ s, ∀ g : G, (A.smulHomeomorph g) '' P.carrier = P.carrier → g = 1) :
    Injective fun i : s × G => (A.smulHomeomorph i.2) '' i.1.val.carrier := by
  let _ := A.torusMulAction
  intro i j h
  let P := i.1.val
  let Q := j.1.val
  let g := i.2
  let k := j.2
  change g • P.carrier = k • Q.carrier at h
  have hMove : (k⁻¹ * g) • P.carrier = Q.carrier := by
    rw [mul_smul, h, inv_smul_smul]
  have hPQ : P = Q := by
    by_contra hne
    exact hOrbit i.1.property j.1.property hne _ hMove
  have hk : k⁻¹ * g = 1 := hFix P i.1.property (k⁻¹ * g) (hMove.trans (congrArg ShortTorusSegment.carrier hPQ).symm)
  refine Prod.ext (Subtype.ext hPQ) ?_
  have hkg := congrArg (fun z : G => k * z) hk
  simpa only [← mul_assoc, mul_inv_cancel, one_mul, mul_one] using hkg

/-- The total lifted variation of a disjoint regular sheet family is the
sum of the segment lengths multiplied by the group order. -/
theorem torusPolyhedralModTwoVariation_relativeTransfer_sum_univ_of_aeDisjoint
    (s : Finset (ShortTorusSegment basis))
    (hInjective : Injective fun i : s × G => (A.smulHomeomorph i.2) '' i.1.val.carrier)
    (hDis : Pairwise fun i j : s × G => AEDisjoint (μH[1] : Measure (Torus basis))
      ((A.smulHomeomorph i.2) '' i.1.val.carrier) ((A.smulHomeomorph j.2) '' j.1.val.carrier)) :
    torusPolyhedralModTwoVariation (A.relativePolyhedralTransferOne (∑ P ∈ s, A.relativeShortSegmentChain P)) univ =
      (Fintype.card G : ℝ≥0∞) * ∑ P ∈ s, (μH[1] : Measure (Torus basis)) P.carrier := by
  let C (i : s × G) := (A.smulHomeomorph i.2) '' i.1.val.carrier
  have hUnion : (⋃ P ∈ s, ⋃ g : G, (A.smulHomeomorph g) '' P.carrier) = ⋃ i : s × G, C i := by
    ext q
    simp only [mem_iUnion]
    constructor
    · rintro ⟨P, hP, g, hq⟩
      exact ⟨(⟨P, hP⟩, g), hq⟩
    · rintro ⟨i, hi⟩
      exact ⟨i.1.val, i.1.property, i.2, hi⟩
  have hMeas (i : s × G) : MeasurableSet (C i) := by
    rw [show C i = (A.mappedShortTorusSegment i.2 i.1.val).carrier from
      (A.carrier_mappedShortTorusSegment i.2 i.1.val).symm]
    exact ShortTorusSegment.measurableSet_carrier _
  rw [A.torusPolyhedralModTwoVariation_relativeTransfer_sum_of_aeDisjoint s hInjective hDis,
    Measure.restrict_apply_univ, hUnion, measure_iUnion₀ hDis (fun i => (hMeas i).nullMeasurableSet),
    tsum_fintype, Fintype.sum_prod_type]
  have hLength (P : s) (g : G) : (μH[1] : Measure (Torus basis)) (C (P, g)) =
      (μH[1] : Measure (Torus basis)) P.val.carrier :=
    (A.isometry_smul g).hausdorffMeasure_image (Or.inl zero_le_one) _
  change (∑ P : s, ∑ g : G, (μH[1] : Measure (Torus basis)) (C (P, g))) = _
  simp only [hLength, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  rw [← Finset.mul_sum, Finset.sum_coe_sort s (fun P : ShortTorusSegment basis => (μH[1] : Measure (Torus basis)) P.carrier)]

end MinMax.FlatTorus.AffineTorusAction
