import MinMax.FlatTorus.QuotientRegularSegmentSheetRigidity
import MinMax.FlatTorus.QuotientRelativeSegmentCurrents

/-! # Dependence of short metric segments on their carriers -/

namespace MinMax.FlatTorus.ShortTorusSegment

open AffineMap Set
open scoped ENNReal

variable {basis : LatticeBasis}

private theorem unitInterval_dist_le_one (s t : unitInterval) : dist s t ≤ 1 := by
  rw [Subtype.dist_eq, Real.dist_eq, abs_le]
  exact ⟨by linarith [s.property.1, t.property.2], by linarith [s.property.2, t.property.1]⟩

private theorem unitInterval_endpoints_of_dist_eq_one (s t : unitInterval)
    (h : dist s t = 1) : (s = 0 ∧ t = 1) ∨ (s = 1 ∧ t = 0) := by
  rw [Subtype.dist_eq, Real.dist_eq, abs_eq (by norm_num)] at h
  rcases h with h | h
  · right
    have hs : (s : ℝ) = 1 := by linarith [s.property.2, t.property.1]
    have ht : (t : ℝ) = 0 := by linarith [s.property.2, t.property.1]
    exact ⟨Subtype.ext hs, Subtype.ext ht⟩
  · left
    have hs : (s : ℝ) = 0 := by linarith [s.property.1, t.property.2]
    have ht : (t : ℝ) = 1 := by linarith [s.property.1, t.property.2]
    exact ⟨Subtype.ext hs, Subtype.ext ht⟩

private theorem norm_diff_le_of_carrier_subset (P Q : ShortTorusSegment basis)
    (hP : P.StronglyShort) (hQ : Q.StronglyShort) (hPQ : P.carrier ⊆ Q.carrier) :
    ‖P.finish - P.start‖ ≤ ‖Q.finish - Q.start‖ := by
  let p := torusSegmentPath basis P.start P.finish
  let q := torusSegmentPath basis Q.start Q.finish
  obtain ⟨s, hs⟩ := hPQ (mem_range_self (0 : unitInterval))
  obtain ⟨t, ht⟩ := hPQ (mem_range_self (1 : unitInterval))
  change q s = p 0 at hs
  change q t = p 1 at ht
  calc
    ‖P.finish - P.start‖ = dist (p 0) (p 1) := by
      rw [P.dist_torusSegmentPath_eq_of_stronglyShort hP]
      norm_num [Subtype.dist_eq, Real.dist_eq]
    _ = dist (q s) (q t) := by rw [hs, ht]
    _ = dist s t * ‖Q.finish - Q.start‖ := Q.dist_torusSegmentPath_eq_of_stronglyShort hQ s t
    _ ≤ ‖Q.finish - Q.start‖ := mul_le_of_le_one_left (norm_nonneg _) (unitInterval_dist_le_one s t)

/-- Strongly short segments with the same projected carrier are simultaneous
lattice translates of one another, up to reversing the two endpoints. -/
theorem exists_latticeTranslate_or_reverse_of_carrier_eq (P Q : ShortTorusSegment basis)
    (hP : P.StronglyShort) (hQ : Q.StronglyShort) (hPQ : P.carrier = Q.carrier) :
    ∃ z : lattice basis, (P.start = Q.start + z ∧ P.finish = Q.finish + z) ∨
      (P.start = Q.finish + z ∧ P.finish = Q.start + z) := by
  let p := torusSegmentPath basis P.start P.finish
  let q := torusSegmentPath basis Q.start Q.finish
  have hs₀ : p 0 ∈ Q.carrier := hPQ.le (mem_range_self (f := p) (0 : unitInterval))
  have ht₁ : p 1 ∈ Q.carrier := hPQ.le (mem_range_self (f := p) (1 : unitInterval))
  obtain ⟨s, hs⟩ := hs₀
  obtain ⟨t, ht⟩ := ht₁
  have hLen := le_antisymm (norm_diff_le_of_carrier_subset P Q hP hQ hPQ.le)
    (norm_diff_le_of_carrier_subset Q P hQ hP hPQ.ge)
  have hDist : dist s t = 1 := by
    have he : dist s t * ‖Q.finish - Q.start‖ = 1 * ‖Q.finish - Q.start‖ := by
      change q s = p 0 at hs
      change q t = p 1 at ht
      rw [← Q.dist_torusSegmentPath_eq_of_stronglyShort hQ s t]
      rw [hs, ht, P.dist_torusSegmentPath_eq_of_stronglyShort hP, hLen]
      norm_num [Subtype.dist_eq, Real.dist_eq]
    exact mul_right_cancel₀ (norm_ne_zero_iff.mpr (sub_ne_zero.mpr Q.start_ne_finish.symm)) he
  have hStart : (((lineMap Q.start Q.finish (s : ℝ) : Plane) : Torus basis)) =
      (P.start : Torus basis) := by
    simpa [p, torusSegmentPath] using hs
  have hFinish : (((lineMap Q.start Q.finish (t : ℝ) : Plane) : Torus basis)) =
      (P.finish : Torus basis) := by
    simpa [p, torusSegmentPath] using ht
  let z₁ : lattice basis :=
    ⟨P.start - lineMap Q.start Q.finish (s : ℝ), QuotientAddGroup.eq_iff_sub_mem.mp hStart.symm⟩
  let z₂ : lattice basis :=
    ⟨P.finish - lineMap Q.start Q.finish (t : ℝ), QuotientAddGroup.eq_iff_sub_mem.mp hFinish.symm⟩
  have h₁ : (z₁ : Plane) + lineMap Q.start Q.finish (s : ℝ) = P.start := sub_add_cancel _ _
  have h₂ : (z₂ : Plane) + lineMap Q.start Q.finish (t : ℝ) = P.finish := sub_add_cancel _ _
  have hZero : ((0 : unitInterval) : ℝ) = 0 := rfl
  have hOne : ((1 : unitInterval) : ℝ) = 1 := rfl
  have hz : z₁ = z₂ := lattice_shifts_eq_of_short_segment_parameters P Q
    (P.sum_length_lt_systole_of_stronglyShort Q hP hQ) 0 1 s t z₁ z₂
    (by simpa only [hZero, lineMap_apply_zero] using h₁)
    (by simpa only [hOne, lineMap_apply_one] using h₂)
  rw [← hz] at h₂
  refine ⟨z₁, ?_⟩
  rcases unitInterval_endpoints_of_dist_eq_one s t hDist with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact Or.inl ⟨by simpa [hZero, add_comm] using h₁.symm, by simpa [hOne, add_comm] using h₂.symm⟩
  · exact Or.inr ⟨by simpa [hOne, add_comm] using h₁.symm, by simpa [hZero, add_comm] using h₂.symm⟩

end MinMax.FlatTorus.ShortTorusSegment

namespace MinMax.FlatTorus.AffineTorusAction

open MinMax.MetricCurrent

variable {basis : LatticeBasis} {G : Type*} [Group G] [Finite G] (A : AffineTorusAction G basis)

/-- Two strongly short lifts of the same torus carrier induce the same
metric action up to one common sign on all test pairs. -/
theorem quotientSegmentCurrentAction_eq_or_neg_of_carrier_eq
    (P Q : ShortTorusSegment basis) (hP : P.StronglyShort) (hQ : Q.StronglyShort)
    (hPQ : P.carrier = Q.carrier) :
    letI := A.torusMulAction
    letI := A.orbitMetric
    A.quotientSegmentCurrentAction P.start P.finish = A.quotientSegmentCurrentAction Q.start Q.finish ∨
    A.quotientSegmentCurrentAction P.start P.finish = -A.quotientSegmentCurrentAction Q.start Q.finish := by
  let _ := A.torusMulAction
  let _ := A.orbitMetric
  obtain ⟨z, ⟨hs, ht⟩ | ⟨hs, ht⟩⟩ := P.exists_latticeTranslate_or_reverse_of_carrier_eq Q hP hQ hPQ
  · left
    funext f π
    rw [hs, ht, A.quotientSegmentCurrentAction_latticeTranslate]
  · right
    funext f π
    rw [hs, ht, A.quotientSegmentCurrentAction_latticeTranslate, A.quotientSegmentCurrentAction_reverse]
    rfl

end MinMax.FlatTorus.AffineTorusAction
