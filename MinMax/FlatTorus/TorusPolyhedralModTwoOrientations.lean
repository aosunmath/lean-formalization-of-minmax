import MinMax.FlatTorus.TorusDisjointWeightedSegmentMass
import MinMax.FlatTorus.TorusPolyhedralModTwoVariation
import MinMax.FlatTorus.TorusStrictPolyhedralApproximation
import MinMax.VolumeSpectrum.AlmostBalancedEdgeOrientation

/-! # Orienting multiplicity-one torus segment families -/

namespace MinMax.FlatTorus

open MeasureTheory Set
open scoped ENNReal

variable {basis : LatticeBasis}

/-- Count the labels in a finite segment family assigned to a given vertex. -/
noncomputable def segmentEndpointCount (s : Finset (ShortTorusSegment basis))
    (f : s → Torus basis) (q : Torus basis) : ℕ := by
  classical
  exact (Finset.univ.filter fun P => f P = q).card

private theorem endpointCoeff_segment_sum (s : Finset (ShortTorusSegment basis)) (q : Torus basis) :
    (torusPolyhedralEndpointModTwo basis
      (∑ P : s, torusPolyhedralOneChainModTwo basis (torusPolyhedralSegment basis P.val.start P.val.finish))) q =
        (segmentEndpointCount s (fun P => P.val.finish) q : ZMod 2) -
          (segmentEndpointCount s (fun P => P.val.start) q : ZMod 2) := by
  classical
  have h (a b : Plane) : torusPolyhedralEndpointModTwo basis
      (torusPolyhedralOneChainModTwo basis (torusPolyhedralSegment basis a b)) =
        Finsupp.single (b : Torus basis) (1 : ZMod 2) - Finsupp.single (a : Torus basis) 1 := by
    rw [torusPolyhedralEndpointModTwo_mk, torusPolyhedralSegment, torusPolyhedralEndpoint_segment]
    change Finsupp.mapRange.addMonoidHom (Int.castAddHom (ZMod 2)) _ = _
    simp only [map_sub, Finsupp.mapRange.addMonoidHom_apply, Finsupp.mapRange_single,
      Int.coe_castAddHom, Int.cast_one]
  simp only [map_sum, h, Finsupp.finsetSum_apply, Finsupp.sub_apply, Finsupp.single_apply,
    Finset.sum_sub_distrib, segmentEndpointCount, Finset.sum_boole]

/-- Every vertex of a multiplicity-one segment family representing a
mod-two cycle has an even number of incidences. -/
theorem even_segment_incidence_of_modTwo_boundary_eq_zero
    (s : Finset (ShortTorusSegment basis)) (q : Torus basis)
    (h : torusPolyhedralEndpointModTwo basis
      (∑ P : s, torusPolyhedralOneChainModTwo basis (torusPolyhedralSegment basis P.val.start P.val.finish)) = 0) :
    Even (segmentEndpointCount s (fun P => P.val.finish) q +
      segmentEndpointCount s (fun P => P.val.start) q) := by
  have hc := congrArg (fun D : Torus basis →₀ ZMod 2 => D q) h
  rw [endpointCoeff_segment_sum, Finsupp.zero_apply, sub_eq_zero] at hc
  apply ZMod.natCast_eq_zero_iff_even.mp
  rw [Nat.cast_add, hc]
  rw [← two_mul, show (2 : ZMod 2) = 0 by decide, zero_mul]

/-- Orienting a reduced segment family preserves its least mass and turns
the signed endpoint at each vertex into the incidence imbalance. -/
theorem exists_massExact_orientation_with_terminals
    (s : Finset (ShortTorusSegment basis))
    (hDis : (s : Set (ShortTorusSegment basis)).Pairwise fun P Q =>
      AEDisjoint (μH[1] : Measure (Torus basis)) P.carrier Q.carrier)
    (t : s → Torus basis) (ht : ∀ P, t P = (P.val.start : Torus basis) ∨ t P = (P.val.finish : Torus basis)) :
    let x := ∑ P : s, torusPolyhedralOneChainModTwo basis (torusPolyhedralSegment basis P.val.start P.val.finish)
    ∃ U : torusPolyhedralOneChains basis,
      (∀ q, torusPolyhedralEndpoint basis U q = 2 * (segmentEndpointCount s t q : ℤ) -
        ((segmentEndpointCount s (fun P => P.val.start) q : ℤ) +
          (segmentEndpointCount s (fun P => P.val.finish) q : ℤ))) ∧
      torusPolyhedralOneChainModTwo basis U = x ∧
      U.val.variation.real univ = (torusPolyhedralModTwoVariation x).real univ := by
  classical
  intro x
  let k (P : s) : ℤ := if t P = (P.val.finish : Torus basis) then 1 else -1
  let Q (P : s) := torusPolyhedralSegment basis P.val.start P.val.finish
  let U := ∑ P : s, k P • Q P
  have hClass : torusPolyhedralOneChainModTwo basis U = x := by
    change torusPolyhedralOneChainModTwo basis (∑ P : s, k P • Q P) = _
    rw [map_sum]
    apply Finset.sum_congr rfl
    intro P _
    rw [map_zsmul]
    by_cases h : t P = (P.val.finish : Torus basis)
    · simp only [k, ite_eq_left h, one_zsmul, Q]
    · simp only [k, ite_eq_right h, neg_one_zsmul, Q]
      exact neg_eq_iff_add_eq_zero.mpr (add_self_torusPolyhedralOneChainsModTwo _)
  have hEnd (q : Torus basis) : torusPolyhedralEndpoint basis U q = 2 * (segmentEndpointCount s t q : ℤ) -
      ((segmentEndpointCount s (fun P => P.val.start) q : ℤ) +
        (segmentEndpointCount s (fun P => P.val.finish) q : ℤ)) := by
    let I (u : Torus basis) : ℤ := if u = q then 1 else 0
    have hCount (f : s → Torus basis) : (∑ P, I (f P)) = (segmentEndpointCount s f q : ℤ) := by
      simp [I, segmentEndpointCount]
    have hEq (P : s) : (torusPolyhedralEndpoint basis (k P • Q P)) q =
        2 * I (t P) - I (P.val.finish : Torus basis) - I (P.val.start : Torus basis) := by
      rw [map_zsmul, show Q P = ⟨torusSegmentVectorMeasure basis P.val.start P.val.finish,
        torusSegmentVectorMeasure_mem_oneChains _ _⟩ from rfl, torusPolyhedralEndpoint_segment,
        Finsupp.smul_apply, Finsupp.sub_apply]
      simp only [smul_eq_mul, Finsupp.single_apply]
      change k P * (I (P.val.finish : Torus basis) - I (P.val.start : Torus basis)) = _
      by_cases h : t P = (P.val.finish : Torus basis)
      · simp only [k, ite_eq_left h, h, one_mul]
        ring
      · have h' := (ht P).resolve_right h
        simp only [k, ite_eq_right h, h']
        ring
    change (torusPolyhedralEndpoint basis (∑ P : s, k P • Q P)) q = _
    rw [map_sum, Finsupp.finsetSum_apply]
    simp only [hEq, Finset.sum_sub_distrib, ← Finset.mul_sum, hCount]
    ring
  refine ⟨U, hEnd, hClass, ?_⟩
  let c (P : ShortTorusSegment basis) : ℤ := if h : P ∈ s then k ⟨P, h⟩ else 0
  have hSigned : U.val = ∑ P ∈ s, c P • P.vectorMeasure := by
    rw [← Finset.sum_coe_sort s (fun P => c P • P.vectorMeasure)]
    change (torusPolyhedralOneChains basis).subtype (∑ P : s, k P • Q P) = _
    simp only [map_sum, map_zsmul, AddSubgroup.subtype_apply]
    apply Finset.sum_congr rfl
    intro P _
    simp [c, P.property, Q, ShortTorusSegment.vectorMeasure, torusPolyhedralSegment]
  have hAbs (P : ShortTorusSegment basis) (hP : P ∈ s) : |(c P : ℝ)| = 1 := by
    simp only [c, dite_eq_left hP, k]
    split <;> norm_num
  have hUnsigned (P : ShortTorusSegment basis) : |((1 : ℤ) : ℝ)| * P.vectorMeasure.variation.real univ =
      P.vectorMeasure.variation.real univ := by norm_num
  rw [hSigned, variation_real_sum_weighted_aeDisjoint_shortTorusSegments s c hDis,
    show x = ∑ P ∈ s, torusPolyhedralOneChainModTwo basis ⟨P.vectorMeasure, P.vectorMeasure_mem_polyhedral⟩ from
      Finset.sum_coe_sort s (fun P => torusPolyhedralOneChainModTwo basis ⟨P.vectorMeasure, P.vectorMeasure_mem_polyhedral⟩),
    torusPolyhedralModTwoVariation_reduced s hDis, ← variation_sum_aeDisjoint_shortTorusSegments s hDis]
  have hUnit := variation_real_sum_weighted_aeDisjoint_shortTorusSegments s (fun _ => 1) hDis
  simp only [one_zsmul, hUnsigned] at hUnit
  rw [hUnit]
  exact Finset.sum_congr rfl fun P hP => by rw [hAbs P hP, one_mul]

/-- Choosing exactly half of a vertex's incidences as terminal edges
gives a closed oriented chain with the same mod-two class and least mass. -/
theorem exists_massExact_oriented_cycle_of_balanced_terminals
    (s : Finset (ShortTorusSegment basis))
    (hDis : (s : Set (ShortTorusSegment basis)).Pairwise fun P Q =>
      AEDisjoint (μH[1] : Measure (Torus basis)) P.carrier Q.carrier)
    (t : s → Torus basis) (ht : ∀ P, t P = (P.val.start : Torus basis) ∨ t P = (P.val.finish : Torus basis))
    (hBal : ∀ q : Torus basis, 2 * segmentEndpointCount s t q =
      segmentEndpointCount s (fun P => P.val.finish) q + segmentEndpointCount s (fun P => P.val.start) q) :
    let x := ∑ P : s, torusPolyhedralOneChainModTwo basis (torusPolyhedralSegment basis P.val.start P.val.finish)
    ∃ U : torusPolyhedralOneChains basis, torusPolyhedralEndpoint basis U = 0 ∧
      torusPolyhedralOneChainModTwo basis U = x ∧
      U.val.variation.real univ = (torusPolyhedralModTwoVariation x).real univ := by
  intro x
  obtain ⟨U, hEnd, hU, hMass⟩ := exists_massExact_orientation_with_terminals s hDis t ht
  refine ⟨U, Finsupp.ext fun q => ?_, hU, hMass⟩
  have h : 2 * (segmentEndpointCount s t q : ℤ) =
      (segmentEndpointCount s (fun P => P.val.finish) q : ℤ) +
        (segmentEndpointCount s (fun P => P.val.start) q : ℤ) := by exact_mod_cast (hBal q)
  rw [hEnd, h, add_comm, sub_self, Finsupp.zero_apply]

/-- A polyhedral mod-two chain has a least-mass orientation whose finite
signed endpoint coefficients belong to `{0, 1, -1}`. -/
theorem exists_polyhedral_reorientation_le_mass_with_unit_endpoints
    (U : torusPolyhedralOneChains basis) :
    ∃ V : torusPolyhedralOneChains basis,
      torusPolyhedralOneChainModTwo basis V = torusPolyhedralOneChainModTwo basis U ∧
      V.val.variation.real univ ≤ U.val.variation.real univ ∧
      ∀ q, torusPolyhedralEndpoint basis V q = 0 ∨
        torusPolyhedralEndpoint basis V q = 1 ∨ torusPolyhedralEndpoint basis V q = -1 := by
  classical
  let x := torusPolyhedralOneChainModTwo basis U
  obtain ⟨s, hDis, hReduced⟩ := exists_reduced_polyhedral_shortTorusSegment_family x
  have hClass : x = ∑ P : s,
      torusPolyhedralOneChainModTwo basis (torusPolyhedralSegment basis P.val.start P.val.finish) := by
    exact hReduced.trans (Finset.sum_coe_sort s
      (fun P => torusPolyhedralOneChainModTwo basis ⟨P.vectorMeasure, P.vectorMeasure_mem_polyhedral⟩)).symm
  let start (P : ShortTorusSegment basis) : Torus basis := P.start
  let finish (P : ShortTorusSegment basis) : Torus basis := P.finish
  let W := s.image start ∪ s.image finish
  let a (P : s) : W := ⟨start P, Finset.mem_union_left _ (Finset.mem_image_of_mem start P.property)⟩
  let b (P : s) : W := ⟨finish P, Finset.mem_union_right _ (Finset.mem_image_of_mem finish P.property)⟩
  have hCount (f : s → W) (v : W) : (Finset.univ.filter fun e => f e = v).card =
      segmentEndpointCount s (fun e => (f e).val) v.val := by
    unfold segmentEndpointCount
    congr 1
    exact Finset.filter_congr fun e _ => Subtype.ext_iff
  obtain ⟨t, ht, hBalance⟩ := MinMax.exists_almost_balanced_orientation a b
  have htW (P : s) : (t P).val = (P.val.start : Torus basis) ∨ (t P).val = (P.val.finish : Torus basis) :=
    (ht P).imp (congrArg Subtype.val) (congrArg Subtype.val)
  obtain ⟨V, hEnd, hVclass, hMass⟩ := exists_massExact_orientation_with_terminals s hDis
    (fun P => (t P).val) htW
  rw [← hClass] at hVclass hMass
  refine ⟨V, hVclass, hMass.le.trans
    (ENNReal.toReal_mono (measure_ne_top _ _) (torusPolyhedralModTwoVariation_le x U rfl _)), ?_⟩
  intro q
  by_cases hq : q ∈ W
  · let v : W := ⟨q, hq⟩
    have hImbalance : torusPolyhedralEndpoint basis V q = MinMax.edgeImbalance a b t v := by
      rw [hEnd, MinMax.edgeImbalance, MinMax.edgeDegree, hCount, hCount, hCount, Nat.cast_add]
    rw [hImbalance]
    rcases Nat.even_or_odd (MinMax.edgeDegree a b v) with hEven | hOdd
    · exact Or.inl ((hBalance v).1 hEven)
    · exact Or.inr ((hBalance v).2 hOdd)
  · have hZero (f : s → W) : segmentEndpointCount s (fun e => (f e).val) q = 0 := by
      unfold segmentEndpointCount
      apply Finset.card_eq_zero.mpr
      apply Finset.filter_eq_empty_iff.mpr
      intro e _ he
      exact hq (he ▸ (f e).property)
    left
    rw [hEnd]
    change 2 * (segmentEndpointCount s (fun P => (t P).val) q : ℤ) -
      ((segmentEndpointCount s (fun P => (a P).val) q : ℤ) +
        (segmentEndpointCount s (fun P => (b P).val) q : ℤ)) = 0
    simp [hZero]

/-- A polyhedral mod-two cycle admits a closed oriented representative of no greater mass. -/
theorem exists_closed_polyhedral_reorientation_le_mass
    (U : torusPolyhedralOneChains basis)
    (hU : torusPolyhedralEndpointModTwo basis (torusPolyhedralOneChainModTwo basis U) = 0) :
    ∃ V : torusPolyhedralOneChains basis, torusPolyhedralEndpoint basis V = 0 ∧
      torusPolyhedralOneChainModTwo basis V = torusPolyhedralOneChainModTwo basis U ∧
      V.val.variation.real univ ≤ U.val.variation.real univ := by
  obtain ⟨V, hClass, hMass, hUnit⟩ := exists_polyhedral_reorientation_le_mass_with_unit_endpoints U
  refine ⟨V, Finsupp.ext fun q => ?_, hClass, hMass⟩
  have hV : torusPolyhedralEndpointModTwo basis (torusPolyhedralOneChainModTwo basis V) = 0 :=
    hClass.symm ▸ hU
  have hCoeff : (torusPolyhedralEndpoint basis V q : ZMod 2) = 0 :=
    congrArg (fun d : Torus basis →₀ ZMod 2 => d q) hV
  rw [Finsupp.zero_apply]
  rcases hUnit q with hZero | hOne | hNeg
  · exact hZero
  · rw [hOne] at hCoeff
    exact False.elim ((by decide : ((1 : ℤ) : ZMod 2) ≠ 0) hCoeff)
  · rw [hNeg] at hCoeff
    exact False.elim ((by decide : ((-1 : ℤ) : ZMod 2) ≠ 0) hCoeff)

end MinMax.FlatTorus
