import MinMax.FlatTorus.TorusDisjointWeightedSegmentMass
import MinMax.FlatTorus.TorusOrientedPolygonalCycles
import MinMax.FlatTorus.TorusPolyhedralReducedChains

/-! # Mass-exact normal forms for oriented polyhedral torus chains -/

namespace MinMax.FlatTorus

open MeasureTheory Set
open scoped ENNReal

variable {basis : LatticeBasis}

/-- Group a finite family by equal carriers, correcting each orientation sign. -/
theorem exists_signed_carrier_representatives
    (s : Finset (ShortTorusSegment basis)) (c : ShortTorusSegment basis → ℤ)
    (h : (s : Set (ShortTorusSegment basis)).Pairwise fun P Q =>
      P.carrier = Q.carrier ∨ AEDisjoint (μH[1] : Measure (Torus basis)) P.carrier Q.carrier) :
    ∃ t ⊆ s, ∃ k : ShortTorusSegment basis → ℤ,
      ((t : Set (ShortTorusSegment basis)).Pairwise fun P Q =>
        AEDisjoint (μH[1] : Measure (Torus basis)) P.carrier Q.carrier) ∧
      (∑ P ∈ t, k P • P.vectorMeasure) = ∑ P ∈ s, c P • P.vectorMeasure := by
  classical
  let values := s.image ShortTorusSegment.carrier
  have hRep (S : values) : ∃ P ∈ s, P.carrier = S.val := Finset.mem_image.mp S.property
  choose rep hRepMem hRepKey using hRep
  have hRepInj : Function.Injective rep := by
    intro S T he
    apply Subtype.ext
    rw [← hRepKey S, ← hRepKey T, he]
  let value (P : s) : values := ⟨P.val.carrier, Finset.mem_image_of_mem _ P.property⟩
  let sign (P : s) : ℤ := if P.val.vectorMeasure = (rep (value P)).vectorMeasure then 1 else -1
  have hOrient (P : s) : P.val.vectorMeasure = sign P • (rep (value P)).vectorMeasure := by
    have hCar : P.val.carrier = (rep (value P)).carrier := by
      rw [hRepKey]
    rcases (rep (value P)).vectorMeasure_eq_or_neg_of_carrier_eq P.val hCar with he | he
    · simp [sign, he]
    · simp [sign, he]
  let weight (S : values) : ℤ := ∑ P : s with value P = S, c P.val * sign P
  let t := Finset.univ.image rep
  let k (P : ShortTorusSegment basis) : ℤ :=
    ∑ S : values, if rep S = P then weight S else 0
  have hk (S : values) : k (rep S) = weight S := by
    simp only [k]
    rw [Finset.sum_eq_single S]
    · simp
    · intro T _ hTS
      have hne : rep T ≠ rep S := fun he => hTS (hRepInj he)
      simp [hne]
    · simp
  refine ⟨t, ?_, k, ?_, ?_⟩
  · intro P hP
    obtain ⟨S, _, rfl⟩ := Finset.mem_image.mp hP
    exact hRepMem S
  · intro P hP Q hQ hne
    obtain ⟨S, _, rfl⟩ := Finset.mem_image.mp hP
    obtain ⟨T, _, rfl⟩ := Finset.mem_image.mp hQ
    exact (h (hRepMem S) (hRepMem T) hne).resolve_left fun he => by
      have hST : S = T := Subtype.ext ((hRepKey S).symm.trans (he.trans (hRepKey T)))
      exact hne (congrArg rep hST)
  · calc
      _ = ∑ S : values, weight S • (rep S).vectorMeasure := by
        rw [Finset.sum_image hRepInj.injOn]
        apply Finset.sum_congr rfl
        intro S _
        rw [hk]
      _ = ∑ S : values, ∑ P : s with value P = S, c P.val • P.val.vectorMeasure := by
        apply Finset.sum_congr rfl
        intro S _
        let fiber : Finset s := Finset.univ.filter fun P => value P = S
        have hSmul (u : Finset s) : (∑ P ∈ u, c P.val * sign P) •
            (rep S).vectorMeasure =
            ∑ P ∈ u, (c P.val * sign P) • (rep S).vectorMeasure := by
          induction u using Finset.induction_on with
          | empty => simp
          | @insert P u hPu ih =>
            simp only [Finset.sum_insert hPu, add_zsmul, ih]
        change (∑ P ∈ fiber, c P.val * sign P) • (rep S).vectorMeasure =
          ∑ P ∈ fiber, c P.val • P.val.vectorMeasure
        rw [hSmul fiber]
        apply Finset.sum_congr rfl
        intro P hP
        have hPS : value P = S := (Finset.mem_filter.mp hP).2
        have hrep : rep S = rep (value P) := congrArg rep hPS.symm
        rw [mul_zsmul, hrep, ← hOrient P]
      _ = ∑ P : s, c P.val • P.val.vectorMeasure := Finset.sum_fiberwise_of_maps_to (by simp) _
      _ = _ := Finset.sum_coe_sort s (fun P => c P • P.vectorMeasure)

/-- Every oriented polyhedral torus chain admits a weighted short-segment
representation with pairwise length-null overlaps and exactly the original mass. -/
theorem exists_oriented_polyhedral_shortTorusSegment_normalForm (U : torusPolyhedralOneChains basis) :
    ∃ (s : Finset (ShortTorusSegment basis)) (k : ShortTorusSegment basis → ℤ),
      ((s : Set (ShortTorusSegment basis)).Pairwise fun P Q =>
        AEDisjoint (μH[1] : Measure (Torus basis)) P.carrier Q.carrier) ∧
      U.val = ∑ P ∈ s, k P • P.vectorMeasure ∧
      U.val.variation.real univ = ∑ P ∈ s, |(k P : ℝ)| * P.vectorMeasure.variation.real univ := by
  obtain ⟨a, hOverlap, hU⟩ := exists_refined_polyhedral_shortTorusSegment_coefficients U
  obtain ⟨s, _, k, hNull, hSum⟩ := exists_signed_carrier_representatives a.support a hOverlap
  have hEq : U.val = ∑ P ∈ s, k P • P.vectorMeasure := by
    rw [hSum, hU]
    change (torusPolyhedralOneChains basis).subtype (∑ P ∈ a.support, a P •
      (⟨P.vectorMeasure, P.vectorMeasure_mem_polyhedral⟩ : torusPolyhedralOneChains basis)) = _
    simp only [map_sum, map_zsmul, AddSubgroup.subtype_apply]
  refine ⟨s, k, hNull, hEq, ?_⟩
  rw [hEq]
  exact variation_real_sum_weighted_aeDisjoint_shortTorusSegments s k hNull

/-- An oriented endpoint-zero polyhedral torus chain decomposes into
finitely many polygonal loops with total length equal to its mass. -/
theorem exists_polyhedral_cycle_polygonalLoops (U : torusPolyhedralOneChains basis)
    (hEnd : torusPolyhedralEndpoint basis U = 0) :
    ∃ (J : Type) (_ : Fintype J) (P : J → TorusPolygonalLoop basis),
      (∑ j, (P j).vectorMeasure) = U.val ∧ (∑ j, (P j).length) = U.val.variation.real univ := by
  obtain ⟨s, k, _, hRep, hMass⟩ := exists_oriented_polyhedral_shortTorusSegment_normalForm U
  exact exists_polygonalLoop_decomposition_of_mass_exact_segments U hEnd s k hRep hMass

end MinMax.FlatTorus
