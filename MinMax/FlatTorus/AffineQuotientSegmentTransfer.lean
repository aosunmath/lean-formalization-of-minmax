import MinMax.FlatTorus.AffineAmbientPolyhedralFlatAction
import MinMax.FlatTorus.TorusDisjointSegmentMass

/-! # Transfer of short segments across affine quotient sheets -/

namespace MinMax.FlatTorus.AffineTorusAction

open Function MeasureTheory Set
open scoped ENNReal

variable {G : Type*} [Group G] {basis : LatticeBasis} (A : AffineTorusAction G basis)

private noncomputable def affineShortTorusSegment (g : G) (P : ShortTorusSegment basis) : ShortTorusSegment basis := by
  let t := (QuotientAddGroup.mk_surjective (A.translation g)).choose
  let a := A.linear g P.start + t
  let b := A.linear g P.finish + t
  have hNorm : ‖b - a‖ = ‖P.finish - P.start‖ := by
    rw [show b - a = A.linear g (P.finish - P.start) by dsimp [a, b]; rw [map_sub]; abel]
    exact (A.linear g).norm_map _
  refine ⟨a, b, ?_, by rw [hNorm]; exact P.short⟩
  intro he
  have h := norm_ne_zero_iff.mpr (sub_ne_zero.mpr P.start_ne_finish.symm)
  rw [← hNorm, he, sub_self, norm_zero] at h
  exact h rfl

private theorem vectorMeasure_affineShortTorusSegment (g : G) (P : ShortTorusSegment basis) :
    (A.affineShortTorusSegment g P).vectorMeasure = A.pushVectorMeasure g P.vectorMeasure :=
  (A.pushVectorMeasure_torusSegment g _ (QuotientAddGroup.mk_surjective (A.translation g)).choose_spec _ _).symm

private theorem carrier_affineShortTorusSegment (g : G) (P : ShortTorusSegment basis) :
    (A.affineShortTorusSegment g P).carrier = (A.smulHomeomorph g) '' P.carrier := by
  let t := (QuotientAddGroup.mk_surjective (A.translation g)).choose
  have ht : (t : Torus basis) = A.translation g := (QuotientAddGroup.mk_surjective _).choose_spec
  let Q := A.affineShortTorusSegment g P
  have hp (r : unitInterval) : torusSegmentPath basis Q.start Q.finish r =
      A.smulHomeomorph g (torusSegmentPath basis P.start P.finish r) := by
    change ((Path.segment (A.linear g P.start + t) (A.linear g P.finish + t) r : Plane) : Torus basis) =
      A.smulHomeomorph g ((Path.segment P.start P.finish r : Plane) : Torus basis)
    rw [A.smul_homeomorph_lift g t ht]
    apply congrArg (fun x : Plane => (x : Torus basis))
    simp only [Path.segment_apply, AffineMap.lineMap_apply_module', map_add, map_smul, map_sub]
    rw [show A.linear g P.finish + t - (A.linear g P.start + t) = A.linear g P.finish - A.linear g P.start by abel]
    abel
  change range (torusSegmentPath basis Q.start Q.finish) =
    (A.smulHomeomorph g) '' range (torusSegmentPath basis P.start P.finish)
  rw [← range_comp]
  exact congrArg range (funext hp)

variable [Fintype G]

/-- Transfer an oriented chain by summing its affine images over the quotient group. -/
noncomputable def orbitPolyhedralLift (U : torusPolyhedralOneChains basis) : torusPolyhedralOneChains basis :=
  ∑ g : G, A.pushPolyhedralOneChain g U

/-- Transfer of an unoriented polyhedral chain over the quotient sheets. -/
noncomputable def orbitPolyhedralTransfer (x : TorusPolyhedralOneChainsModTwo basis) :
    TorusPolyhedralOneChainsModTwo basis :=
  ∑ g : G, A.pushPolyhedralOneChainModTwo g x

theorem orbitPolyhedralTransfer_mk (U : torusPolyhedralOneChains basis) :
    A.orbitPolyhedralTransfer (torusPolyhedralOneChainModTwo basis U) =
      torusPolyhedralOneChainModTwo basis (A.orbitPolyhedralLift U) := by
  simp only [orbitPolyhedralTransfer, orbitPolyhedralLift, map_sum, A.pushPolyhedralOneChainModTwo_mk]

theorem pushPolyhedralOneChainModTwo_orbitPolyhedralTransfer (h : G) (x : TorusPolyhedralOneChainsModTwo basis) :
    A.pushPolyhedralOneChainModTwo h (A.orbitPolyhedralTransfer x) = A.orbitPolyhedralTransfer x := by
  simp only [orbitPolyhedralTransfer, map_sum, ← A.pushPolyhedralOneChainModTwo_mul]
  exact Equiv.sum_comp (Equiv.mulLeft h) (fun g : G => A.pushPolyhedralOneChainModTwo g x)

private theorem add_self_torusPolyhedralOneChainsModTwo (x : TorusPolyhedralOneChainsModTwo basis) : x + x = 0 := by
  obtain ⟨U, rfl⟩ := QuotientAddGroup.mk_surjective x
  let F := torusPolyhedralOneChainModTwo basis
  change F U + F U = 0
  rw [← map_add, ← F.map_zero]
  exact (torusPolyhedralOneChainModTwo_eq_iff _ _).mpr ⟨U, sub_zero _⟩

/-- A chain fixed by a nonidentity mirror involution has zero transfer
modulo two, pairing the two identical contributions from its orbit. -/
theorem orbitPolyhedralTransfer_eq_zero_of_fixed_involution (h : G) (hNe : h ≠ 1) (hh : h * h = 1)
    (x : TorusPolyhedralOneChainsModTwo basis) (hx : A.pushPolyhedralOneChainModTwo h x = x) :
    A.orbitPolyhedralTransfer x = 0 := by
  classical
  unfold orbitPolyhedralTransfer
  apply Finset.sum_ninvolution (s := Finset.univ) (f := fun g : G => A.pushPolyhedralOneChainModTwo g x)
    (fun g => g * h)
  · intro g
    rw [A.pushPolyhedralOneChainModTwo_mul, hx]
    exact add_self_torusPolyhedralOneChainsModTwo _
  · intro g _ he
    exact hNe (mul_left_cancel (he.trans (mul_one g).symm))
  · exact fun _ => Finset.mem_univ _
  · intro g
    rw [mul_assoc, hh, mul_one]

/-- A sufficiently short segment with endpoints fixed by a mirror
involution has zero transfer in the relative mod-two construction. -/
theorem orbitPolyhedralTransfer_eq_zero_of_mirror_segment (h : G) (hNe : h ≠ 1) (hh : h * h = 1)
    (a b : Plane) (ha : A.smulHomeomorph h (a : Torus basis) = (a : Torus basis))
    (hb : A.smulHomeomorph h (b : Torus basis) = (b : Torus basis))
    (hshort : ENNReal.ofReal (2 * ‖b - a‖) < latticeSystole basis) :
    A.orbitPolyhedralTransfer (torusPolyhedralOneChainModTwo basis (torusPolyhedralSegment basis a b)) = 0 := by
  obtain ⟨t, ht⟩ := QuotientAddGroup.mk_surjective (A.translation h)
  rw [A.smul_homeomorph_lift h t ht] at ha hb
  let u : lattice basis := ⟨A.linear h a + t - a, QuotientAddGroup.eq_iff_sub_mem.mp ha⟩
  let v : lattice basis := ⟨A.linear h b + t - b, QuotientAddGroup.eq_iff_sub_mem.mp hb⟩
  let w := v - u
  have hW : (w : Plane) = A.linear h (b - a) - (b - a) := by
    change (A.linear h b + t - b) - (A.linear h a + t - a) = _
    rw [map_sub]
    abel
  have hNorm : ‖(w : Plane)‖ ≤ 2 * ‖b - a‖ := by
    rw [hW, two_mul]
    exact (norm_sub_le _ _).trans_eq (by rw [(A.linear h).norm_map])
  have h0 : w = 0 := by
    by_contra hw
    exact (not_le_of_gt hshort) ((latticeSystole_le_norm hw).trans (ENNReal.ofReal_le_ofReal hNorm))
  have hEq : v = u := sub_eq_zero.mp h0
  let t' := t - (u : Plane)
  have ht' : (t' : Torus basis) = A.translation h := by
    have hu : ((u : Plane) : Torus basis) = 0 := (QuotientAddGroup.eq_zero_iff _).mpr u.property
    change ((t - (u : Plane) : Plane) : Torus basis) = _
    rw [QuotientAddGroup.mk_sub, ht, hu, sub_zero]
  have hA : A.linear h a + t' = a := by
    change A.linear h a + (t - (A.linear h a + t - a)) = a
    abel
  have hB : A.linear h b + t' = b := by
    have he := congrArg (fun z : lattice basis => (z : Plane)) hEq
    change A.linear h b + t - b = A.linear h a + t - a at he
    change A.linear h b + (t - (A.linear h a + t - a)) = b
    rw [← he]
    abel
  apply A.orbitPolyhedralTransfer_eq_zero_of_fixed_involution h hNe hh
  rw [A.pushPolyhedralOneChainModTwo_mk]
  apply congrArg (torusPolyhedralOneChainModTwo basis)
  apply Subtype.ext
  change A.pushVectorMeasure h (torusSegmentVectorMeasure basis a b) = torusSegmentVectorMeasure basis a b
  rw [A.pushVectorMeasure_torusSegment h t' ht', hA, hB]

private theorem measure_carrier_pos (P : ShortTorusSegment basis) : (0 : ℝ≥0∞) <
    (μH[1] : Measure (Torus basis)) P.carrier := by
  apply bot_lt_iff_ne_bot.mpr
  intro h
  change (μH[1] : Measure (Torus basis)) P.carrier = 0 at h
  have hV := torusSegmentVectorMeasure_apply_unitTangent P.start P.finish P.start_ne_finish P.short MeasurableSet.univ
  change torusSegmentVectorMeasure basis P.start P.finish univ =
    ((μH[1] : Measure (Torus basis)).restrict P.carrier).real univ • P.tangent at hV
  rw [Measure.real_def, Measure.restrict_apply_univ, h, ENNReal.toReal_zero, zero_smul,
    torusSegmentVectorMeasure_univ] at hV
  exact P.start_ne_finish (sub_eq_zero.mp hV).symm

/-- When overlaps have zero length, the orbit lift has exactly the length
measure of all the lifted segments, with multiplicity one. -/
theorem variation_orbitPolyhedralLift_shortSegment_of_aeDisjoint (P : ShortTorusSegment basis)
    (h : Pairwise fun g k : G => AEDisjoint (μH[1] : Measure (Torus basis))
      ((A.smulHomeomorph g) '' P.carrier) ((A.smulHomeomorph k) '' P.carrier)) :
    (A.orbitPolyhedralLift ⟨P.vectorMeasure, P.vectorMeasure_mem_polyhedral⟩).val.variation =
      (μH[1] : Measure (Torus basis)).restrict (⋃ g : G, (A.smulHomeomorph g) '' P.carrier) := by
  classical
  let Q (g : G) := A.affineShortTorusSegment g P
  let s := Finset.univ.image Q
  have hCar (g : G) : (Q g).carrier = (A.smulHomeomorph g) '' P.carrier := A.carrier_affineShortTorusSegment g P
  have hDis (g k : G) (hne : g ≠ k) : AEDisjoint (μH[1] : Measure (Torus basis)) (Q g).carrier (Q k).carrier := by
    rw [hCar, hCar]
    exact h hne
  have hQ : Injective Q := by
    intro g k he
    by_contra hn
    have hD := hDis g k hn
    have hμ := hD.eq
    rw [he, inter_self] at hμ
    exact (measure_carrier_pos (Q k)).ne' hμ
  have hS : (s : Set (ShortTorusSegment basis)).Pairwise fun p q =>
      AEDisjoint (μH[1] : Measure (Torus basis)) p.carrier q.carrier := by
    intro p hp q hq hne
    obtain ⟨g, _, rfl⟩ := Finset.mem_image.mp hp
    obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hq
    exact hDis g k (ne_of_apply_ne _ hne)
  have hUnion : (⋃ q ∈ s, q.carrier) = ⋃ g : G, (A.smulHomeomorph g) '' P.carrier := by
    ext z
    simp only [mem_iUnion]
    constructor
    · rintro ⟨q, hq, hz⟩
      obtain ⟨g, _, rfl⟩ := Finset.mem_image.mp hq
      exact ⟨g, hCar g ▸ hz⟩
    · rintro ⟨g, hz⟩
      exact ⟨Q g, Finset.mem_image_of_mem _ (Finset.mem_univ g), (hCar g).symm ▸ hz⟩
  have hSum : (A.orbitPolyhedralLift ⟨P.vectorMeasure, P.vectorMeasure_mem_polyhedral⟩).val =
      ∑ q ∈ s, q.vectorMeasure := by
    unfold orbitPolyhedralLift
    rw [show (↑(∑ g : G, A.pushPolyhedralOneChain g ⟨P.vectorMeasure, P.vectorMeasure_mem_polyhedral⟩) :
        VectorMeasure (Torus basis) Plane) = ∑ g : G, A.pushVectorMeasure g P.vectorMeasure from
      map_sum (torusPolyhedralOneChains basis).subtype _ _]
    rw [show s = Finset.univ.image Q from rfl, Finset.sum_image (fun _ _ _ _ he => hQ he)]
    exact Finset.sum_congr rfl fun g _ => (A.vectorMeasure_affineShortTorusSegment g P).symm
  rw [hSum, variation_sum_aeDisjoint_shortTorusSegments s hS, shortTorusSegmentCarrierMeasure, hUnion]

/-- On disjoint regular sheets the orbit lift is multiplicity one. -/
theorem variation_orbitPolyhedralLift_shortSegment (P : ShortTorusSegment basis)
    (h : Pairwise fun g k : G => Disjoint ((A.smulHomeomorph g) '' P.carrier) ((A.smulHomeomorph k) '' P.carrier)) :
    (A.orbitPolyhedralLift ⟨P.vectorMeasure, P.vectorMeasure_mem_polyhedral⟩).val.variation =
      (μH[1] : Measure (Torus basis)).restrict (⋃ g : G, (A.smulHomeomorph g) '' P.carrier) :=
  A.variation_orbitPolyhedralLift_shortSegment_of_aeDisjoint P (fun {_ _} hg => (h hg).aedisjoint)

/-- When the sheet overlaps have zero length, the transfer is least-mass
and has total mass the segment length multiplied by the group order. -/
theorem exists_leastVariation_orbitPolyhedralTransfer_shortSegment_of_aeDisjoint (P : ShortTorusSegment basis)
    (h : Pairwise fun g k : G => AEDisjoint (μH[1] : Measure (Torus basis))
      ((A.smulHomeomorph g) '' P.carrier) ((A.smulHomeomorph k) '' P.carrier)) :
    ∃ U : torusPolyhedralOneChains basis,
      torusPolyhedralOneChainModTwo basis U = A.orbitPolyhedralTransfer
        (torusPolyhedralOneChainModTwo basis ⟨P.vectorMeasure, P.vectorMeasure_mem_polyhedral⟩) ∧
      U.val.variation univ = (Nat.card G : ℝ≥0∞) * (μH[1] : Measure (Torus basis)) P.carrier ∧
      ∀ V : torusPolyhedralOneChains basis, torusPolyhedralOneChainModTwo basis V = torusPolyhedralOneChainModTwo basis U →
        U.val.variation ≤ V.val.variation := by
  let W : torusPolyhedralOneChains basis := ⟨P.vectorMeasure, P.vectorMeasure_mem_polyhedral⟩
  let U := A.orbitPolyhedralLift W
  let C (g : G) := (A.smulHomeomorph g) '' P.carrier
  have hC (g : G) : MeasurableSet (C g) := by
    change MeasurableSet ((A.smulHomeomorph g) '' P.carrier)
    rw [← A.carrier_affineShortTorusSegment g P]
    exact (A.affineShortTorusSegment g P).measurableSet_carrier
  have hVol (g : G) : (μH[1] : Measure (Torus basis)) (C g) = (μH[1] : Measure (Torus basis)) P.carrier := by
    have hIso : Isometry (A.smulHomeomorph g) := A.isometry_smul g
    exact hIso.hausdorffMeasure_image (Or.inl zero_le_one) _
  have hVar : U.val.variation = (μH[1] : Measure (Torus basis)).restrict (⋃ g, C g) :=
    A.variation_orbitPolyhedralLift_shortSegment_of_aeDisjoint P h
  refine ⟨U, (A.orbitPolyhedralTransfer_mk W).symm, ?_, ?_⟩
  · rw [hVar, Measure.restrict_apply_univ, measure_iUnion₀ h (fun g => (hC g).nullMeasurableSet), tsum_fintype]
    change (∑ g : G, (μH[1] : Measure (Torus basis)) (C g)) = _
    simp only [hVol, Finset.sum_const, Finset.card_univ, Nat.card_eq_fintype_card, nsmul_eq_mul]
  · intro V hV
    obtain ⟨Z, hZ⟩ := (torusPolyhedralOneChainModTwo_eq_iff V U).mp hV
    have he : V = U + Z + Z := by rw [sub_eq_iff_eq_add.mp hZ]; abel
    exact variation_torusPolyhedralOneChain_le_of_restrict_hausdorff_and_even_difference U V Z _
      (MeasurableSet.iUnion hC) hVar he

/-- On disjoint regular sheets the transfer is a least-mass representative. -/
theorem exists_leastVariation_orbitPolyhedralTransfer_shortSegment (P : ShortTorusSegment basis)
    (h : Pairwise fun g k : G => Disjoint ((A.smulHomeomorph g) '' P.carrier) ((A.smulHomeomorph k) '' P.carrier)) :
    ∃ U : torusPolyhedralOneChains basis,
      torusPolyhedralOneChainModTwo basis U = A.orbitPolyhedralTransfer
        (torusPolyhedralOneChainModTwo basis ⟨P.vectorMeasure, P.vectorMeasure_mem_polyhedral⟩) ∧
      U.val.variation univ = (Nat.card G : ℝ≥0∞) * (μH[1] : Measure (Torus basis)) P.carrier ∧
      ∀ V : torusPolyhedralOneChains basis, torusPolyhedralOneChainModTwo basis V = torusPolyhedralOneChainModTwo basis U →
        U.val.variation ≤ V.val.variation :=
  A.exists_leastVariation_orbitPolyhedralTransfer_shortSegment_of_aeDisjoint P (fun {_ _} hg => (h hg).aedisjoint)

end MinMax.FlatTorus.AffineTorusAction
