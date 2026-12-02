import MinMax.FlatTorus.TorusPolyhedralIntersections
import MinMax.FlatTorus.TorusPolyhedralSubdivisions

/-! # Finite carriers and fixed tangent directions of polyhedral chains -/

namespace MinMax.FlatTorus

open Filter Function MeasureTheory Set
open scoped ENNReal

/-- A nonconstant straight segment with length below the torus systole. -/
structure ShortTorusSegment (basis : LatticeBasis) where
  start : Plane
  finish : Plane
  start_ne_finish : start ≠ finish
  short : ENNReal.ofReal ‖finish - start‖ < latticeSystole basis

namespace ShortTorusSegment

variable {basis : LatticeBasis}

noncomputable def vectorMeasure (P : ShortTorusSegment basis) : VectorMeasure (Torus basis) Plane :=
  torusSegmentVectorMeasure basis P.start P.finish

def carrier (P : ShortTorusSegment basis) : Set (Torus basis) :=
  range (torusSegmentPath basis P.start P.finish)

noncomputable def tangent (P : ShortTorusSegment basis) : Plane :=
  ‖P.finish - P.start‖⁻¹ • (P.finish - P.start)

theorem norm_tangent (P : ShortTorusSegment basis) : ‖P.tangent‖ = 1 := by
  have h : ‖P.finish - P.start‖ ≠ 0 := norm_ne_zero_iff.mpr (sub_ne_zero.mpr P.start_ne_finish.symm)
  rw [tangent, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_nonneg (norm_nonneg _), inv_mul_cancel₀ h]

theorem measurableSet_carrier (P : ShortTorusSegment basis) : MeasurableSet P.carrier :=
  (isCompact_range (torusSegmentPath basis P.start P.finish).continuous).isClosed.measurableSet

theorem measure_carrier_lt_top (P : ShortTorusSegment basis) : (μH[1] : Measure (Torus basis)) P.carrier < ∞ := by
  rw [← Measure.restrict_apply_univ]
  change ((μH[1] : Measure (Torus basis)).restrict (range (torusSegmentPath basis P.start P.finish))) univ < ∞
  rw [← variation_torusSegmentVectorMeasure_of_length_lt_systole _ _ P.start_ne_finish P.short]
  exact measure_lt_top _ _

theorem vectorMeasure_eq_withDensity_tangent (P : ShortTorusSegment basis) :
    P.vectorMeasure = ((μH[1] : Measure (Torus basis)).restrict P.carrier).withDensityᵥ (fun _ => P.tangent) := by
  let μ := (μH[1] : Measure (Torus basis)).restrict P.carrier
  let _ : IsFiniteMeasure μ := ⟨by
    change ((μH[1] : Measure (Torus basis)).restrict P.carrier) univ < ∞
    rw [Measure.restrict_apply_univ]
    exact P.measure_carrier_lt_top⟩
  apply VectorMeasure.ext
  intro s hs
  change P.vectorMeasure s = (μ.withDensityᵥ fun _ => P.tangent) s
  rw [withDensityᵥ_apply (integrable_const _) hs, integral_const, Measure.real_def, Measure.restrict_apply_univ]
  exact torusSegmentVectorMeasure_apply_unitTangent _ _ P.start_ne_finish P.short hs

theorem vectorMeasure_mem_polyhedral (P : ShortTorusSegment basis) :
    P.vectorMeasure ∈ torusPolyhedralOneChains basis :=
  torusSegmentVectorMeasure_mem_oneChains _ _

end ShortTorusSegment

variable {basis : LatticeBasis}

/-- Nonconstant segments shorter than the systole generate the entire
oriented projected polyhedral chain group. -/
theorem closure_range_shortTorusSegment_eq :
    AddSubgroup.closure (range (ShortTorusSegment.vectorMeasure (basis := basis))) = torusPolyhedralOneChains basis := by
  apply le_antisymm
  · apply (AddSubgroup.closure_le _).mpr
    rintro _ ⟨P, rfl⟩
    exact P.vectorMeasure_mem_polyhedral
  · apply (AddSubgroup.closure_le _).mpr
    rintro _ ⟨⟨a, b⟩, rfl⟩
    change torusSegmentVectorMeasure basis a b ∈ _
    obtain ⟨n, hn, hshort⟩ := exists_torusSegmentSubdivision_short (basis := basis) a b
    rw [torusSegmentVectorMeasure_eq_sum_subdivision a b hn]
    apply AddSubgroup.sum_mem
    intro j _
    let p := torusSegmentSubdivisionVertex a b n j
    let q := torusSegmentSubdivisionVertex a b n (j + 1)
    change torusSegmentVectorMeasure basis p q ∈ _
    by_cases hpq : p = q
    · rw [hpq, torusSegmentVectorMeasure_self]
      exact zero_mem _
    · exact AddSubgroup.subset_closure ⟨⟨p, q, hpq, hshort j⟩, rfl⟩

theorem exists_shortTorusSegment_coefficients (U : torusPolyhedralOneChains basis) :
    ∃ c : ShortTorusSegment basis →₀ ℤ, U.val = c.sum fun P k => k • P.vectorMeasure := by
  have hSpan : U.val ∈ Submodule.span ℤ (range (ShortTorusSegment.vectorMeasure (basis := basis))) := by
    change U.val ∈ (Submodule.span ℤ _).toAddSubgroup
    rw [Submodule.span_int_eq_addSubgroupClosure, closure_range_shortTorusSegment_eq]
    exact U.property
  obtain ⟨c, hc⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp hSpan
  exact ⟨c, hc.symm⟩

/-- A common Hausdorff measure carrier for a finite set of short segments. -/
noncomputable def shortTorusSegmentCarrierMeasure (s : Finset (ShortTorusSegment basis)) : Measure (Torus basis) :=
  (μH[1] : Measure (Torus basis)).restrict (⋃ P ∈ s, P.carrier)

instance (s : Finset (ShortTorusSegment basis)) : IsFiniteMeasure (shortTorusSegmentCarrierMeasure s) := by
  refine ⟨?_⟩
  rw [shortTorusSegmentCarrierMeasure, Measure.restrict_apply_univ]
  exact (measure_biUnion_finset_le s ShortTorusSegment.carrier).trans_lt
    (ENNReal.sum_lt_top.mpr fun P _ => P.measure_carrier_lt_top)

/-- At almost every point of a finite segment family, the segments passing
through the point have parallel displacements. -/
theorem ae_shortTorusSegment_displacements_parallel (s : Finset (ShortTorusSegment basis)) :
    ∀ᵐ x ∂shortTorusSegmentCarrierMeasure s, ∀ P ∈ s, ∀ Q ∈ s,
      x ∈ P.carrier → x ∈ Q.carrier → parallelogramDet (P.finish - P.start) (Q.finish - Q.start) = 0 := by
  let μ : Measure (Torus basis) := μH[1]
  let _ : NullSingletonClass μ := Measure.nullSingletonClass_hausdorff _ (by norm_num)
  apply ae_mono (Measure.restrict_le_self (μ := μ))
  classical
  apply (Filter.eventually_all_finset s).mpr
  intro P _
  apply (Filter.eventually_all_finset s).mpr
  intro Q _
  by_cases hd : parallelogramDet (P.finish - P.start) (Q.finish - Q.start) = 0
  · exact Eventually.of_forall fun _ _ _ => hd
  · have hf : (P.carrier ∩ Q.carrier).Finite := finite_inter_range_torusSegmentPath_of_det_ne_zero _ _ _ _ hd
    have hNull : μ (P.carrier ∩ Q.carrier) = 0 := hf.countable.measure_zero μ
    have hae : ∀ᵐ x ∂μ, x ∉ P.carrier ∩ Q.carrier := by
      apply ae_iff.mpr
      rw [show {x | ¬ x ∉ P.carrier ∩ Q.carrier} = P.carrier ∩ Q.carrier by ext x; simp]
      exact hNull
    exact hae.mono fun _ hx hP hQ => (hx ⟨hP, hQ⟩).elim

theorem exists_smul_of_parallelogramDet_eq_zero {u v : Plane} (hu : u ≠ 0)
    (h : parallelogramDet u v = 0) : ∃ r : ℝ, v = r • u := by
  change u 0 * v 1 - u 1 * v 0 = 0 at h
  by_cases h0 : u 0 = 0
  · have h1 : u 1 ≠ 0 := by
      intro h1
      apply hu
      ext i
      fin_cases i
      · exact h0
      · exact h1
    have hv0 : v 0 = 0 := by
      rw [h0, zero_mul, zero_sub, neg_eq_zero, mul_eq_zero] at h
      exact h.resolve_left h1
    refine ⟨v 1 / u 1, ?_⟩
    ext i
    fin_cases i
    · change v 0 = (v 1 / u 1) * u 0
      rw [hv0, h0, mul_zero]
    · change v 1 = (v 1 / u 1) * u 1
      rw [div_mul_cancel₀ _ h1]
  · refine ⟨v 0 / u 0, ?_⟩
    ext i
    fin_cases i
    · change v 0 = (v 0 / u 0) * u 0
      rw [div_mul_cancel₀ _ h0]
    · change v 1 = (v 0 / u 0) * u 1
      rw [div_mul_eq_mul_div]
      apply (eq_div_iff h0).mpr
      linear_combination h

private theorem eq_or_eq_neg_of_unit_of_parallelogramDet_eq_zero {u v : Plane}
    (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (h : parallelogramDet u v = 0) : v = u ∨ v = -u := by
  have hu' : u ≠ 0 := norm_ne_zero_iff.mp (hu.trans_ne one_ne_zero)
  obtain ⟨r, rfl⟩ := exists_smul_of_parallelogramDet_eq_zero hu' h
  rw [norm_smul, hu, mul_one, Real.norm_eq_abs] at hv
  rcases eq_or_eq_neg_of_abs_eq (hv.trans abs_one.symm) with hr | hr
  · exact Or.inl (by simp only [hr, abs_one, one_smul])
  · exact Or.inr (by simp only [hr, abs_one, neg_smul, one_smul])

namespace ShortTorusSegment

/-- The oriented measures of short torus segments with the same carrier
agree up to orientation. -/
theorem vectorMeasure_eq_or_neg_of_carrier_eq (P Q : ShortTorusSegment basis) (h : Q.carrier = P.carrier) :
    Q.vectorMeasure = P.vectorMeasure ∨ Q.vectorMeasure = -P.vectorMeasure := by
  have hDir : parallelogramDet (P.finish - P.start) (Q.finish - Q.start) = 0 := by
    by_contra hne
    have hFinite : (P.carrier ∩ Q.carrier).Finite :=
      finite_inter_range_torusSegmentPath_of_det_ne_zero _ _ _ _ hne
    rw [h, inter_self] at hFinite
    let μ : Measure (Torus basis) := μH[1]
    let _ : NullSingletonClass μ := Measure.nullSingletonClass_hausdorff _ (by norm_num)
    have hNull : μ P.carrier = 0 := hFinite.measure_zero μ
    have hZero : P.vectorMeasure univ = 0 := by
      rw [P.vectorMeasure_eq_withDensity_tangent,
        show μ.restrict P.carrier = 0 from Measure.restrict_eq_zero.mpr hNull,
        withDensityᵥ_apply (integrable_const _) MeasurableSet.univ,
        Measure.restrict_univ, integral_zero_measure]
    rw [show P.vectorMeasure univ = P.finish - P.start from torusSegmentVectorMeasure_univ _ _] at hZero
    exact P.start_ne_finish (sub_eq_zero.mp hZero).symm
  have hScaled : parallelogramDet P.tangent Q.tangent = 0 := by
    have he : parallelogramDet P.tangent Q.tangent =
        (‖P.finish - P.start‖⁻¹ * ‖Q.finish - Q.start‖⁻¹) *
          parallelogramDet (P.finish - P.start) (Q.finish - Q.start) := by
      simp only [tangent, parallelogramDet, PiLp.smul_apply, smul_eq_mul]
      ring
    rw [he, hDir, mul_zero]
  rcases eq_or_eq_neg_of_unit_of_parallelogramDet_eq_zero P.norm_tangent Q.norm_tangent hScaled with ht | ht
  · left
    rw [Q.vectorMeasure_eq_withDensity_tangent, P.vectorMeasure_eq_withDensity_tangent, h, ht]
  · right
    rw [Q.vectorMeasure_eq_withDensity_tangent, P.vectorMeasure_eq_withDensity_tangent, h, ht, withDensityᵥ_neg']

end ShortTorusSegment

/-- The explicit integer tangent density of a weighted finite segment family. -/
noncomputable def shortTorusSegmentDensity (s : Finset (ShortTorusSegment basis))
    (c : ShortTorusSegment basis → ℤ) (q : Torus basis) : Plane :=
  ∑ P ∈ s, (c P : ℝ) • P.carrier.indicator (fun _ => P.tangent) q

theorem integrable_shortTorusSegmentDensity (s : Finset (ShortTorusSegment basis))
    (c : ShortTorusSegment basis → ℤ) :
    Integrable (shortTorusSegmentDensity s c) (shortTorusSegmentCarrierMeasure s) := by
  unfold shortTorusSegmentDensity
  apply integrable_finsetSum
  intro P _
  exact ((integrable_const P.tangent).indicator P.measurableSet_carrier).smul (c P : ℝ)

private theorem withDensityᵥ_finset_sum {X ι : Type*} [MeasurableSpace X]
    (μ : Measure X) (s : Finset ι) (f : ι → X → Plane) (hf : ∀ i, Integrable (f i) μ) :
    μ.withDensityᵥ (fun x => ∑ i ∈ s, f i x) = ∑ i ∈ s, μ.withDensityᵥ (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact withDensityᵥ_zero
  | insert i s hi ih =>
    have hS : Integrable (fun x => ∑ j ∈ s, f j x) μ := integrable_finsetSum _ fun j _ => hf j
    simp only [Finset.sum_insert hi]
    change μ.withDensityᵥ (f i + fun x => ∑ j ∈ s, f j x) = _
    rw [withDensityᵥ_add (hf i) hS, ih]

/-- The oriented polyhedral sum is the vector measure with the corresponding
integer tangent density on the common finite Hausdorff carrier. -/
theorem withDensityᵥ_shortTorusSegmentDensity (s : Finset (ShortTorusSegment basis))
    (c : ShortTorusSegment basis → ℤ) :
    (shortTorusSegmentCarrierMeasure s).withDensityᵥ (shortTorusSegmentDensity s c) =
      ∑ P ∈ s, c P • P.vectorMeasure := by
  let μ := shortTorusSegmentCarrierMeasure s
  let g (P : ShortTorusSegment basis) := P.carrier.indicator (fun _ => P.tangent)
  let f (P : ShortTorusSegment basis) := (c P : ℝ) • g P
  have hInt (P : ShortTorusSegment basis) : Integrable (g P) μ :=
    (integrable_const _).indicator P.measurableSet_carrier
  change μ.withDensityᵥ (fun q => ∑ P ∈ s, f P q) = _
  rw [withDensityᵥ_finset_sum μ s f (fun P => (hInt P).smul _)]
  apply Finset.sum_congr rfl
  intro P hP
  have hRec : μ.withDensityᵥ (g P) = P.vectorMeasure := by
    have hμ : μ.restrict P.carrier = (μH[1] : Measure (Torus basis)).restrict P.carrier := by
      apply Measure.restrict_restrict_of_subset
      intro q hq
      exact mem_iUnion.mpr ⟨P, mem_iUnion.mpr ⟨hP, hq⟩⟩
    apply VectorMeasure.ext
    intro t ht
    rw [withDensityᵥ_apply (hInt P) ht, P.vectorMeasure_eq_withDensity_tangent, ← hμ]
    have hConst : Integrable (fun _ : Torus basis => P.tangent) (μ.restrict P.carrier) := integrable_const _
    rw [withDensityᵥ_apply hConst ht]
    change (∫ q in t, P.carrier.indicator (fun _ => P.tangent) q ∂μ) = _
    rw [integral_indicator P.measurableSet_carrier, Measure.restrict_restrict P.measurableSet_carrier,
      Measure.restrict_restrict ht, inter_comm]
  rw [show f P = (c P : ℝ) • g P from rfl, withDensityᵥ_smul, hRec, Int.cast_smul_eq_zsmul]

/-- Where the segments meeting a point are parallel, all integer-weighted
currents carried by them have an integer coefficient on a common unit vector. -/
theorem exists_unitTangent_shortTorusSegmentDensity (s : Finset (ShortTorusSegment basis)) (q : Torus basis)
    (h : ∀ P ∈ s, ∀ Q ∈ s, q ∈ P.carrier → q ∈ Q.carrier →
      parallelogramDet (P.finish - P.start) (Q.finish - Q.start) = 0) :
    ∃ e : Plane, ‖e‖ = 1 ∧ ∃ n : ShortTorusSegment basis → ℤ,
      ∀ c : ShortTorusSegment basis → ℤ, shortTorusSegmentDensity s c q =
        ((∑ P ∈ s, c P * n P : ℤ) : ℝ) • e := by
  classical
  have hDir : ∃ e : Plane, ‖e‖ = 1 ∧ ∀ P ∈ s, q ∈ P.carrier → P.tangent = e ∨ P.tangent = -e := by
    by_cases hIn : ∃ P ∈ s, q ∈ P.carrier
    · obtain ⟨P, hP, hqP⟩ := hIn
      refine ⟨P.tangent, P.norm_tangent, fun Q hQ hqQ => ?_⟩
      apply eq_or_eq_neg_of_unit_of_parallelogramDet_eq_zero P.norm_tangent Q.norm_tangent
      have he : parallelogramDet P.tangent Q.tangent =
          (‖P.finish - P.start‖⁻¹ * ‖Q.finish - Q.start‖⁻¹) *
            parallelogramDet (P.finish - P.start) (Q.finish - Q.start) := by
        simp only [ShortTorusSegment.tangent, parallelogramDet, PiLp.smul_apply, smul_eq_mul]
        ring
      rw [he, h P hP Q hQ hqP hqQ, mul_zero]
    · refine ⟨coordinateVector 0, by simp [coordinateVector, PiLp.norm_single], ?_⟩
      exact fun P hP hq => (hIn ⟨P, hP, hq⟩).elim
  obtain ⟨e, he, hE⟩ := hDir
  have hSingle (P : ShortTorusSegment basis) : ∃ n : ℤ, P ∈ s →
      P.carrier.indicator (fun _ => P.tangent) q = (n : ℝ) • e := by
    by_cases hP : P ∈ s
    · by_cases hq : q ∈ P.carrier
      · rcases hE P hP hq with hpos | hneg
        · exact ⟨1, fun _ => by rw [indicator_of_mem hq, hpos, Int.cast_one, one_smul]⟩
        · exact ⟨-1, fun _ => by rw [indicator_of_mem hq, hneg, Int.cast_neg, Int.cast_one, neg_smul, one_smul]⟩
      · exact ⟨0, fun _ => by rw [indicator_of_notMem hq, Int.cast_zero, zero_smul]⟩
    · exact ⟨0, fun hmem => (hP hmem).elim⟩
  choose n hn using hSingle
  refine ⟨e, he, n, fun c => ?_⟩
  rw [shortTorusSegmentDensity, Int.cast_sum, Finset.sum_smul]
  apply Finset.sum_congr rfl
  intro P hP
  rw [hn P hP, Int.cast_mul, smul_smul]

end MinMax.FlatTorus
