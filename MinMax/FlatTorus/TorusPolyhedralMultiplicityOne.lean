import MinMax.FlatTorus.TorusDisjointSegmentMass
import MinMax.FlatTorus.TorusShortSegmentParity

/-! # Multiplicity-one representatives of refined mod-two segment chains -/

namespace MinMax.FlatTorus

open MeasureTheory Set
open scoped ENNReal

variable {basis : LatticeBasis}

private theorem int_smul_torusPolyhedralOneChainsModTwo (n : ℤ)
    (x : TorusPolyhedralOneChainsModTwo basis) :
    n • x = if n % 2 ≠ 0 then x else 0 := by
  have hTwo : (2 : ℤ) • x = 0 := by
    rw [two_zsmul, add_self_torusPolyhedralOneChainsModTwo]
  calc
    n • x = (n % 2 + (n / 2) * 2) • x := by
      congr 1
      omega
    _ = (n % 2) • x := by rw [add_zsmul, mul_zsmul, hTwo, smul_zero, add_zero]
    _ = _ := by
      have h : n % 2 = 0 ∨ n % 2 = 1 := by omega
      rcases h with h | h <;> simp [h]

/-- Grouping equal carriers and retaining one segment from each odd group
gives a representative with length-null overlaps. -/
theorem exists_reduced_shortTorusSegment_family (s : Finset (ShortTorusSegment basis))
    (c : ShortTorusSegment basis → ℤ)
    (h : (s : Set (ShortTorusSegment basis)).Pairwise fun P Q =>
      P.carrier = Q.carrier ∨ AEDisjoint (μH[1] : Measure (Torus basis)) P.carrier Q.carrier) :
    ∃ t ⊆ s, ((t : Set (ShortTorusSegment basis)).Pairwise fun P Q =>
        AEDisjoint (μH[1] : Measure (Torus basis)) P.carrier Q.carrier) ∧
      (∑ P ∈ t, torusPolyhedralOneChainModTwo basis ⟨P.vectorMeasure, P.vectorMeasure_mem_polyhedral⟩) =
      ∑ P ∈ s, c P • torusPolyhedralOneChainModTwo basis ⟨P.vectorMeasure, P.vectorMeasure_mem_polyhedral⟩ := by
  classical
  let carriers := s.image ShortTorusSegment.carrier
  have hRep (S : carriers) : ∃ P ∈ s, P.carrier = S.val := Finset.mem_image.mp S.property
  choose rep hRepMem hRepCarrier using hRep
  let key (P : s) : carriers := ⟨P.val.carrier, Finset.mem_image_of_mem _ P.property⟩
  let weight (S : carriers) : ℤ := ∑ P : s with key P = S, c P.val
  let odd : Finset carriers := Finset.univ.filter fun S => weight S % 2 ≠ 0
  let chain (P : ShortTorusSegment basis) :=
    torusPolyhedralOneChainModTwo basis ⟨P.vectorMeasure, P.vectorMeasure_mem_polyhedral⟩
  have hRepInj : Function.Injective rep := by
    intro S T he
    apply Subtype.ext
    rw [← hRepCarrier S, ← hRepCarrier T, he]
  refine ⟨odd.image rep, ?_, ?_, ?_⟩
  · intro P hP
    obtain ⟨S, _, rfl⟩ := Finset.mem_image.mp hP
    exact hRepMem S
  · intro P hP Q hQ hne
    obtain ⟨S, _, rfl⟩ := Finset.mem_image.mp hP
    obtain ⟨T, _, rfl⟩ := Finset.mem_image.mp hQ
    refine (h (hRepMem S) (hRepMem T) hne).resolve_left ?_
    intro he
    apply hne
    congr 1
    apply Subtype.ext
    rw [← hRepCarrier S, ← hRepCarrier T, he]
  change ∑ P ∈ odd.image rep, chain P = ∑ P ∈ s, c P • chain P
  calc
    _ = ∑ S ∈ odd, chain (rep S) := Finset.sum_image hRepInj.injOn
    _ = ∑ S : carriers, weight S • chain (rep S) := by
      simp only [odd, Finset.sum_filter, int_smul_torusPolyhedralOneChainsModTwo]
    _ = ∑ S : carriers, ∑ P : s with key P = S, c P.val • chain P.val := by
      apply Finset.sum_congr rfl
      intro S _
      let fiber : Finset s := Finset.univ.filter fun P => key P = S
      change (∑ P ∈ fiber, c P.val) • chain (rep S) = _
      have hSmul (u : Finset s) : (∑ P ∈ u, c P.val) • chain (rep S) =
          ∑ P ∈ u, c P.val • chain (rep S) := by
        induction u using Finset.induction_on with
        | empty => simp
        | insert P u hP ih => rw [Finset.sum_insert hP, Finset.sum_insert hP, add_zsmul, ih]
      rw [hSmul fiber]
      apply Finset.sum_congr rfl
      intro P hP
      have he : P.val.carrier = (rep S).carrier :=
        (congrArg Subtype.val (Finset.mem_filter.mp (show P ∈ fiber from hP)).2).trans
          (hRepCarrier S).symm
      rw [show chain P.val = chain (rep S) from (rep S).modTwoChain_eq_of_carrier_eq P.val he]
    _ = ∑ P : s, c P.val • chain P.val :=
      Finset.sum_fiberwise_of_maps_to (by simp) _
    _ = _ := Finset.sum_coe_sort s (fun P => c P • chain P)

/-- A sum of distinct reduced segments attains the minimum oriented variation
in its mod-two polyhedral class. Its variation is length on the union. -/
theorem variation_le_of_reduced_shortTorusSegment_family
    (s : Finset (ShortTorusSegment basis))
    (h : (s : Set (ShortTorusSegment basis)).Pairwise fun P Q =>
      AEDisjoint (μH[1] : Measure (Torus basis)) P.carrier Q.carrier)
    (U : torusPolyhedralOneChains basis)
    (hU : torusPolyhedralOneChainModTwo basis U =
      ∑ P ∈ s, torusPolyhedralOneChainModTwo basis ⟨P.vectorMeasure, P.vectorMeasure_mem_polyhedral⟩) :
    shortTorusSegmentCarrierMeasure s ≤ U.val.variation := by
  let P : torusPolyhedralOneChains basis :=
    ∑ Q ∈ s, ⟨Q.vectorMeasure, Q.vectorMeasure_mem_polyhedral⟩
  have hP : P.val.variation = shortTorusSegmentCarrierMeasure s := by
    change (((torusPolyhedralOneChains basis).subtype P).variation) = _
    simpa only [P, map_sum, AddSubgroup.subtype_apply] using
      variation_sum_aeDisjoint_shortTorusSegments s h
  have hEq : torusPolyhedralOneChainModTwo basis U = torusPolyhedralOneChainModTwo basis P := by
    simpa only [P, map_sum] using hU
  obtain ⟨W, hW⟩ := (torusPolyhedralOneChainModTwo_eq_iff U P).mp hEq
  have he : U = P + W + W := by rw [sub_eq_iff_eq_add.mp hW]; abel
  rw [← hP]
  exact variation_torusPolyhedralOneChain_le_of_restrict_hausdorff_and_even_difference P U W _
    (measurableSet_shortTorusSegmentCarrierUnion s) hP he

end MinMax.FlatTorus
