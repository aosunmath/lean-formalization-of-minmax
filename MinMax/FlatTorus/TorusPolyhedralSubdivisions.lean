import MinMax.FlatTorus.TorusPolyhedralBoundaryKernel

/-! # Subdivision and reversal of projected straight segments -/

namespace MinMax.FlatTorus

open Function MeasureTheory Set
open scoped ENNReal

variable {basis : LatticeBasis}

@[simp] theorem torusSegmentVectorMeasure_self (a : Plane) :
    torusSegmentVectorMeasure basis a a = 0 := by
  apply torusVectorMeasure_ext_of_smooth_tests
  intro ω _
  rw [vectorMeasureOneFormEval_torusSegment, torusSegmentEval_self, vectorMeasureOneFormEval_zero]

/-- Dividing an oriented straight line into two collinear pieces preserves
the associated vector measure. The middle point may lie outside the segment. -/
theorem torusSegmentVectorMeasure_add_of_det_eq_zero (a c b : Plane)
    (h : parallelogramDet (c - a) (b - c) = 0) :
    torusSegmentVectorMeasure basis a c + torusSegmentVectorMeasure basis c b =
      torusSegmentVectorMeasure basis a b := by
  have hu : torusTriangleDensity basis a c b = 0 := by
    apply norm_le_zero_iff.mp
    simpa only [h, abs_zero, zero_div] using (norm_torusTriangleDensity_le (basis := basis) a c b)
  let _ : IsFiniteMeasure
      (torusSegmentVectorMeasure basis a c + torusSegmentVectorMeasure basis c b).variation :=
    isFiniteMeasure_of_le _ VectorMeasure.variation_add_le
  apply torusVectorMeasure_ext_of_smooth_tests
  intro ω hω
  rw [vectorMeasureOneFormEval_add _ _ ω.continuous.measurable ω.norm_coe_le_norm,
    vectorMeasureOneFormEval_torusSegment, vectorMeasureOneFormEval_torusSegment, vectorMeasureOneFormEval_torusSegment]
  have hb := areaDensityBoundary_torusTriangleDensity a c b ω hω
  rw [hu, map_zero] at hb
  exact sub_eq_zero.mp hb.symm

/-- Reversing a segment reverses its oriented vector measure. -/
theorem torusSegmentVectorMeasure_reverse (a b : Plane) :
    torusSegmentVectorMeasure basis b a = -torusSegmentVectorMeasure basis a b := by
  have h : parallelogramDet (b - a) (a - b) = 0 := by
    simp only [parallelogramDet, PiLp.sub_apply]
    ring
  have hAdd := torusSegmentVectorMeasure_add_of_det_eq_zero (basis := basis) a b a h
  rw [torusSegmentVectorMeasure_self] at hAdd
  exact eq_neg_of_add_eq_zero_right hAdd

/-- The equal subdivision vertices of a covering-plane segment. -/
noncomputable def torusSegmentSubdivisionVertex (a b : Plane) (n j : ℕ) : Plane :=
  a + ((j : ℝ) / (n : ℝ)) • (b - a)

@[simp] theorem torusSegmentSubdivisionVertex_zero (a b : Plane) (n : ℕ) :
    torusSegmentSubdivisionVertex a b n 0 = a := by simp [torusSegmentSubdivisionVertex]

theorem torusSegmentSubdivisionVertex_end (a b : Plane) {n : ℕ} (hn : 0 < n) :
    torusSegmentSubdivisionVertex a b n n = b := by
  have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  rw [torusSegmentSubdivisionVertex, div_self hn', one_smul]
  abel

private theorem det_between_points_on_line (a b : Plane) (s t : ℝ) :
    parallelogramDet ((a + s • (b - a)) - a) ((a + t • (b - a)) - (a + s • (b - a))) = 0 := by
  rw [add_sub_cancel_left, show (a + t • (b - a)) - (a + s • (b - a)) = (t - s) • (b - a) by
    rw [sub_smul]
    abel]
  simp only [parallelogramDet, PiLp.smul_apply, smul_eq_mul]
  ring

/-- The vector measure of a segment equals the sum of all the oriented
measures in any positive equal subdivision. -/
theorem torusSegmentVectorMeasure_eq_sum_subdivision (a b : Plane) {n : ℕ} (hn : 0 < n) :
    torusSegmentVectorMeasure basis a b =
      ∑ j ∈ Finset.range n,
        torusSegmentVectorMeasure basis (torusSegmentSubdivisionVertex a b n j)
          (torusSegmentSubdivisionVertex a b n (j + 1)) := by
  let q := torusSegmentSubdivisionVertex a b n
  have h (m : ℕ) : (∑ j ∈ Finset.range m, torusSegmentVectorMeasure basis (q j) (q (j + 1))) =
      torusSegmentVectorMeasure basis a (q m) := by
    induction m with
    | zero => simp [q]
    | succ m ih =>
      rw [Finset.sum_range_succ, ih]
      exact torusSegmentVectorMeasure_add_of_det_eq_zero a (q m) (q (m + 1))
        (det_between_points_on_line a b _ _)
  rw [h]
  change _ = torusSegmentVectorMeasure basis a (torusSegmentSubdivisionVertex a b n n)
  rw [torusSegmentSubdivisionVertex_end a b hn]

/-- Each piece of an equal subdivision has the original length divided
by the number of pieces. -/
theorem norm_sub_torusSegmentSubdivisionVertex_succ (a b : Plane) {n : ℕ} (hn : 0 < n) (j : ℕ) :
    ‖torusSegmentSubdivisionVertex a b n (j + 1) - torusSegmentSubdivisionVertex a b n j‖ =
      ‖b - a‖ / (n : ℝ) := by
  have hn' : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  unfold torusSegmentSubdivisionVertex
  have hDiff : (a + (((j + 1 : ℕ) : ℝ) / (n : ℝ)) • (b - a)) -
      (a + ((j : ℝ) / (n : ℝ)) • (b - a)) =
      ((((j + 1 : ℕ) : ℝ) / (n : ℝ)) - (j : ℝ) / (n : ℝ)) • (b - a) := by
    rw [sub_smul]
    abel
  rw [hDiff, ← sub_div, Nat.cast_add, Nat.cast_one, add_sub_cancel_left]
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (div_pos zero_lt_one hn'), one_div, div_eq_mul_inv, mul_comm]

/-- Every segment has a finite equal subdivision whose pieces are
shorter than the torus systole. -/
theorem exists_torusSegmentSubdivision_short (a b : Plane) :
    ∃ n : ℕ, 0 < n ∧ ∀ j, ENNReal.ofReal
      ‖torusSegmentSubdivisionVertex a b n (j + 1) - torusSegmentSubdivisionVertex a b n j‖ <
        latticeSystole basis := by
  obtain ⟨z, hz, hS⟩ := exists_latticeSystole_eq basis
  have hZ : 0 < ‖(z : Plane)‖ := norm_pos_iff.mpr fun he => hz (Subtype.ext he)
  obtain ⟨m, hm⟩ := exists_nat_gt (‖b - a‖ / ‖(z : Plane)‖)
  let n := m + 1
  have hn : 0 < n := Nat.succ_pos _
  have hmn : (m : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr (Nat.le_succ _)
  refine ⟨n, hn, fun j => ?_⟩
  rw [norm_sub_torusSegmentSubdivisionVertex_succ a b hn j, hS]
  refine (ENNReal.ofReal_lt_ofReal_iff hZ).mpr ((div_lt_iff₀ (Nat.cast_pos.mpr hn)).mpr ?_)
  simpa only [mul_comm] using (div_lt_iff₀ hZ).mp (hm.trans_le hmn)

/-- An oriented polyhedral one-chain can be represented by finitely
many segments shorter than the torus systole. -/
theorem exists_integer_shortSegment_combination (U : torusPolyhedralOneChains basis) :
    ∃ (c : (Plane × Plane) →₀ ℤ) (n : Plane × Plane → ℕ),
      (∀ v, 0 < n v ∧ ∀ j, ENNReal.ofReal
        ‖torusSegmentSubdivisionVertex v.1 v.2 (n v) (j + 1) -
          torusSegmentSubdivisionVertex v.1 v.2 (n v) j‖ < latticeSystole basis) ∧
      U.val = c.sum fun v k => k • (∑ j ∈ Finset.range (n v),
        torusSegmentVectorMeasure basis (torusSegmentSubdivisionVertex v.1 v.2 (n v) j)
          (torusSegmentSubdivisionVertex v.1 v.2 (n v) (j + 1))) := by
  obtain ⟨c, hc⟩ := exists_integer_segment_combination U
  choose n hn hshort using fun v : Plane × Plane => exists_torusSegmentSubdivision_short (basis := basis) v.1 v.2
  refine ⟨c, n, fun v => ⟨hn v, hshort v⟩, hc.trans ?_⟩
  apply congrArg (fun f : Plane × Plane → ℤ → VectorMeasure (Torus basis) Plane => c.sum f)
  funext v k
  exact congrArg (k • ·) (torusSegmentVectorMeasure_eq_sum_subdivision v.1 v.2 (hn v))

end MinMax.FlatTorus
