import MinMax.FlatTorus.TorusShortSegmentCoefficients

/-! # Arbitrarily fine segment representations of polyhedral torus chains -/

namespace MinMax.FlatTorus

open Function MeasureTheory Set
open scoped ENNReal

variable {basis : LatticeBasis}

private theorem exists_torusSegmentSubdivision_length_lt (a b : Plane) {r : ℝ} (hr : 0 < r) :
    ∃ n : ℕ, 0 < n ∧ ∀ j, ‖torusSegmentSubdivisionVertex a b n (j + 1) -
      torusSegmentSubdivisionVertex a b n j‖ < r := by
  obtain ⟨m, hm⟩ := exists_nat_gt (‖b - a‖ / r)
  let n := m + 1
  have hn : 0 < n := Nat.succ_pos _
  have hmn : (m : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr (Nat.le_succ _)
  refine ⟨n, hn, fun j => ?_⟩
  rw [norm_sub_torusSegmentSubdivisionVertex_succ a b hn j]
  refine (div_lt_iff₀ (Nat.cast_pos.mpr hn)).mpr ?_
  simpa only [mul_comm] using (div_lt_iff₀ hr).mp (hm.trans_le hmn)

/-- Segments shorter than any positive length bound generate the entire
oriented projected polyhedral chain group. -/
theorem closure_range_fineShortTorusSegment_eq {r : ℝ} (hr : 0 < r) :
    AddSubgroup.closure (range (fun P : {P : ShortTorusSegment basis // ‖P.finish - P.start‖ < r} =>
      P.val.vectorMeasure)) = torusPolyhedralOneChains basis := by
  apply le_antisymm
  · apply (AddSubgroup.closure_le _).mpr
    rintro _ ⟨P, rfl⟩
    exact P.val.vectorMeasure_mem_polyhedral
  · apply (AddSubgroup.closure_le _).mpr
    rintro _ ⟨⟨a, b⟩, rfl⟩
    change torusSegmentVectorMeasure basis a b ∈ _
    obtain ⟨z, hz, hS⟩ := exists_latticeSystole_eq basis
    have hZ : 0 < ‖(z : Plane)‖ := norm_pos_iff.mpr fun he => hz (Subtype.ext he)
    obtain ⟨n, hn, hshort⟩ := exists_torusSegmentSubdivision_length_lt a b (lt_min hr hZ)
    rw [torusSegmentVectorMeasure_eq_sum_subdivision a b hn]
    apply AddSubgroup.sum_mem
    intro j _
    let p := torusSegmentSubdivisionVertex a b n j
    let q := torusSegmentSubdivisionVertex a b n (j + 1)
    change torusSegmentVectorMeasure basis p q ∈ _
    by_cases hpq : p = q
    · rw [hpq, torusSegmentVectorMeasure_self]
      exact zero_mem _
    · have hδ : ‖q - p‖ < min r ‖(z : Plane)‖ := hshort j
      have hs : ENNReal.ofReal ‖q - p‖ < latticeSystole basis := by
        rw [hS]
        exact (ENNReal.ofReal_lt_ofReal_iff hZ).mpr (hδ.trans_le (min_le_right _ _))
      exact AddSubgroup.subset_closure ⟨⟨⟨p, q, hpq, hs⟩, hδ.trans_le (min_le_left _ _)⟩, rfl⟩

/-- Every oriented polyhedral chain has an integer segment representation
at any prescribed positive length scale. -/
theorem exists_fineShortTorusSegment_coefficients (U : torusPolyhedralOneChains basis)
    {r : ℝ} (hr : 0 < r) :
    ∃ c : ({P : ShortTorusSegment basis // ‖P.finish - P.start‖ < r} →₀ ℤ),
      U.val = c.sum fun P k => k • P.val.vectorMeasure := by
  let f (P : {P : ShortTorusSegment basis // ‖P.finish - P.start‖ < r}) := P.val.vectorMeasure
  have hSpan : U.val ∈ Submodule.span ℤ (range f) := by
    change U.val ∈ (Submodule.span ℤ (range f)).toAddSubgroup
    rw [Submodule.span_int_eq_addSubgroupClosure, closure_range_fineShortTorusSegment_eq hr]
    exact U.property
  obtain ⟨c, hc⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp hSpan
  exact ⟨c, hc.symm⟩

end MinMax.FlatTorus
