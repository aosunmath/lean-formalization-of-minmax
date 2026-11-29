import MinMax.FlatTorus.PlanarArcLengthParametrization

/-!
# Isoperimetry for closed polygonal paths

The signed polygon area is represented by a line integral of a form with
constant exterior derivative. The sharp planar loop bound controls it by
the square of the sum of the edge lengths.
-/

namespace MinMax.FlatTorus

open Filter MeasureTheory Set
open scoped ENNReal Interval NNReal

private noncomputable def polygonVertex (edge : ℕ → Plane) (i : ℕ) : Plane :=
  ∑ j ∈ Finset.range i, edge j

private noncomputable def polygonPath (n : ℕ) (edge : ℕ → Plane) (t : ℝ) : Plane :=
  ∑ j ∈ Finset.range n, min (max ((n : ℝ) * t - (j : ℝ)) 0) 1 • edge j

private theorem polygonPath_on_edge {n : ℕ} (hn : 0 < n) (edge : ℕ → Plane) {i : ℕ} (hi : i < n)
    {t : ℝ} (ht : t ∈ Icc ((i : ℝ) / n) ((↑(i + 1) : ℝ) / n)) :
    polygonPath n edge t = polygonVertex edge i + ((n : ℝ) * t - i) • edge i := by
  have hnR : 0 < (n : ℝ) := by exact_mod_cast hn
  have ht₁ : (i : ℝ) ≤ (n : ℝ) * t := by
    simpa only [mul_comm] using (div_le_iff₀ hnR).mp ht.1
  have ht₂ : (n : ℝ) * t ≤ (i : ℝ) + 1 := by
    simpa only [mul_comm, Nat.cast_add, Nat.cast_one] using (le_div_iff₀ hnR).mp ht.2
  unfold polygonPath polygonVertex
  rw [← Finset.sum_range_add_sum_Ico _ (Nat.succ_le_of_lt hi), Finset.sum_range_succ]
  have hLeft : ∑ j ∈ Finset.range i, min (max ((n : ℝ) * t - (j : ℝ)) 0) 1 • edge j =
      ∑ j ∈ Finset.range i, edge j := by
    refine Finset.sum_congr rfl fun j hj => ?_
    have hj' : (j : ℝ) + 1 ≤ (i : ℝ) := by
      exact_mod_cast Nat.succ_le_of_lt (Finset.mem_range.mp hj)
    have h : 1 ≤ (n : ℝ) * t - (j : ℝ) := by linarith
    rw [max_eq_left (by linarith), min_eq_right h, one_smul]
  have hRight : ∑ j ∈ Finset.Ico (i + 1) n, min (max ((n : ℝ) * t - (j : ℝ)) 0) 1 • edge j = 0 := by
    refine Finset.sum_eq_zero fun j hj => ?_
    have hj' : (i : ℝ) + 1 ≤ (j : ℝ) := by
      exact_mod_cast (Finset.mem_Ico.mp hj).1
    rw [max_eq_right (by linarith), min_eq_left zero_le_one, zero_smul]
  rw [hRight, add_zero, hLeft, max_eq_left (sub_nonneg.mpr ht₁), min_eq_left (by linarith)]

private theorem polygonPath_zero (n : ℕ) (edge : ℕ → Plane) : polygonPath n edge 0 = 0 := by
  apply Finset.sum_eq_zero
  intro j _
  rw [mul_zero, zero_sub, max_eq_right (neg_nonpos.mpr (Nat.cast_nonneg j)),
    min_eq_left zero_le_one, zero_smul]

private theorem polygonPath_one (n : ℕ) (edge : ℕ → Plane) : polygonPath n edge 1 = polygonVertex edge n := by
  apply Finset.sum_congr rfl
  intro j hj
  have h : (j : ℝ) + 1 ≤ (n : ℝ) := by
    exact_mod_cast Nat.succ_le_of_lt (Finset.mem_range.mp hj)
  rw [mul_one, max_eq_left (by linarith), min_eq_right (by linarith), one_smul]

private theorem exists_lipschitz_polygonPath (n : ℕ) (edge : ℕ → Plane) :
    ∃ K : ℝ≥0, LipschitzWith K (polygonPath n edge) := by
  have hRamp (j : ℕ) : LipschitzWith (n : ℝ≥0) (fun t : ℝ => min (max ((n : ℝ) * t - (j : ℝ)) 0) 1) := by
    have hBase : LipschitzWith (n : ℝ≥0) (fun t : ℝ => (n : ℝ) * t - (j : ℝ)) := by
      apply LipschitzWith.of_dist_le_mul
      intro x y
      rw [Real.dist_eq, Real.dist_eq, sub_sub_sub_cancel_right, ← mul_sub, abs_mul,
        abs_of_nonneg (Nat.cast_nonneg n)]
      rfl
    exact (hBase.max_const 0).min_const 1
  have hEdge (j : ℕ) : LipschitzWith ‖edge j‖₊ (fun u : ℝ => u • edge j) := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    rw [dist_eq_norm, ← sub_smul, norm_smul, Real.norm_eq_abs, Real.dist_eq, mul_comm]
    rfl
  unfold polygonPath
  generalize Finset.range n = s
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨0, by simpa only [Finset.sum_empty] using (LipschitzWith.const (α := ℝ) (0 : Plane))⟩
  | @insert j s hj ih =>
    obtain ⟨K, hK⟩ := ih
    refine ⟨‖edge j‖₊ * (n : ℝ≥0) + K, ?_⟩
    simpa only [Finset.sum_insert hj, Function.comp_apply] using ((hEdge j).comp (hRamp j)).add hK

private theorem hasDerivAt_polygonPath {n : ℕ} (hn : 0 < n) (edge : ℕ → Plane) {i : ℕ} (hi : i < n)
    {t : ℝ} (ht : t ∈ Ioo ((i : ℝ) / n) ((↑(i + 1) : ℝ) / n)) :
    HasDerivAt (polygonPath n edge) ((n : ℝ) • edge i) t := by
  have h : HasDerivAt (fun u : ℝ => polygonVertex edge i + ((n : ℝ) * u - (i : ℝ)) • edge i)
      ((n : ℝ) • edge i) t := by
    simpa only [id_eq, mul_one] using
      ((((hasDerivAt_id t).const_mul (n : ℝ)).sub_const (i : ℝ)).smul_const (edge i)).const_add
        (polygonVertex edge i)
  have hNear : ∀ᶠ u in nhds t, u ∈ Ioo ((i : ℝ) / n) ((↑(i + 1) : ℝ) / n) := isOpen_Ioo.mem_nhds ht
  exact h.congr_of_eventuallyEq (hNear.mono fun _ hu =>
    polygonPath_on_edge hn edge hi (Ioo_subset_Icc_self hu))

private theorem variation_polygonPath_le {n : ℕ} (hn : 0 < n) (edge : ℕ → Plane) :
    (eVariationOn (polygonPath n edge) (Icc 0 1)).toReal ≤ ∑ i ∈ Finset.range n, ‖edge i‖ := by
  let a (i : ℕ) : ℝ := (i : ℝ) / n
  have hnR : 0 < (n : ℝ) := by exact_mod_cast hn
  have ha : Monotone a := fun j k hjk => div_le_div_of_nonneg_right (by exact_mod_cast hjk) hnR.le
  have ha₀ : a 0 = 0 := by simp [a]
  have haₙ : a n = 1 := div_self hnR.ne'
  have hLocal (i : ℕ) (hi : i < n) : eVariationOn (polygonPath n edge) (Icc (a i) (a (i + 1))) ≤ ‖edge i‖ₑ := by
    let f (t : ℝ) := polygonVertex edge i + ((n : ℝ) * t - (i : ℝ)) • edge i
    have hLip : LipschitzWith ((n : ℝ≥0) * ‖edge i‖₊) f := by
      apply LipschitzWith.of_dist_le_mul
      intro x y
      dsimp only [f]
      rw [dist_eq_norm, add_sub_add_left_eq_sub, ← sub_smul, norm_smul, Real.norm_eq_abs,
        sub_sub_sub_cancel_right, ← mul_sub, abs_mul, abs_of_nonneg hnR.le, Real.dist_eq]
      simp only [NNReal.coe_mul, NNReal.coe_natCast, coe_nnnorm]
      ring_nf
      exact le_rfl

    rw [eVariationOn.congr (fun _ ht => polygonPath_on_edge hn edge hi ht)]
    have hComp := hLip.lipschitzOnWith.comp_eVariationOn_le (g := id)
      (s := Icc (a i) (a (i + 1))) (mapsTo_univ _ _)
    change eVariationOn f _ ≤ (((n : ℝ≥0) * ‖edge i‖₊ : ℝ≥0) : ℝ≥0∞) * eVariationOn id _ at hComp
    have hId : eVariationOn id (Icc (a i) (a (i + 1))) = ENNReal.ofReal (a (i + 1) - a i) := by
      simpa only [univ_inter, id_eq] using (monotone_id.monotoneOn (s := (univ : Set ℝ))).eVariationOn_eq
        (mem_univ (a i)) (mem_univ (a (i + 1)))
    have hStep : a (i + 1) - a i = (n : ℝ)⁻¹ := by
      simp only [a, Nat.cast_add, Nat.cast_one, ← sub_div]
      ring
    rw [hId, hStep] at hComp
    have hScale : (((n : ℝ≥0) * ‖edge i‖₊ : ℝ≥0) : ℝ≥0∞) * ENNReal.ofReal (n : ℝ)⁻¹ = ‖edge i‖ₑ := by
      rw [ENNReal.coe_mul, ← ENNReal.ofReal_coe_nnreal (p := (n : ℝ≥0)), NNReal.coe_natCast, mul_right_comm,
        ← ENNReal.ofReal_mul hnR.le, mul_inv_cancel₀ hnR.ne', ENNReal.ofReal_one, one_mul]
      rfl
    exact hComp.trans_eq hScale
  have hSum : eVariationOn (polygonPath n edge) (Icc 0 1) ≤ ∑ i ∈ Finset.range n, ‖edge i‖ₑ := by
    rw [← ha₀, ← haₙ, ← eVariationOn.sum' (polygonPath n edge) ha]
    exact Finset.sum_le_sum fun i hi => hLocal i (Finset.mem_range.mp hi)
  have hf : (∑ i ∈ Finset.range n, ‖edge i‖ₑ) ≠ ∞ := by simp
  simpa only [ENNReal.toReal_sum (fun _ _ => enorm_ne_top), toReal_enorm] using ENNReal.toReal_mono hf hSum

private noncomputable def polygonAreaForm : Plane →L[ℝ] (Plane →L[ℝ] ℝ) :=
  (1 / 2 : ℝ) • ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).smulRight (EuclideanSpace.proj 1) -
    (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).smulRight (EuclideanSpace.proj 0))

private theorem polygonAreaForm_apply (p v : Plane) :
    polygonAreaForm p v = (p 0 * v 1 - p 1 * v 0) / 2 := by
  change 1 / 2 * (p 0 * v 1 - p 1 * v 0) = _
  ring

private theorem polygonAreaForm_curl (p : Plane) : planarExteriorDerivativeCoefficient polygonAreaForm p = 1 := by
  rw [planarExteriorDerivativeCoefficient, polygonAreaForm.fderiv, polygonAreaForm_apply, polygonAreaForm_apply]
  norm_num [coordinateVector]

private theorem integral_polygonAreaForm {n : ℕ} (hn : 0 < n) (edge : ℕ → Plane) :
    (∫ t in (0 : ℝ)..1, polygonAreaForm (polygonPath n edge t) (deriv (polygonPath n edge) t)) =
      ∑ i ∈ Finset.range n, parallelogramDet (polygonVertex edge i) (edge i) / 2 := by
  let a (i : ℕ) : ℝ := (i : ℝ) / n
  let F (t : ℝ) : ℝ := polygonAreaForm (polygonPath n edge t) (deriv (polygonPath n edge) t)
  let c (i : ℕ) : ℝ := (n : ℝ) * (parallelogramDet (polygonVertex edge i) (edge i) / 2)
  have hnR : 0 < (n : ℝ) := by exact_mod_cast hn
  have ha : Monotone a := fun j k hjk => div_le_div_of_nonneg_right (by exact_mod_cast hjk) hnR.le
  have hLocal (i : ℕ) (hi : i < n) : ∀ᵐ t ∂(volume : Measure ℝ), t ∈ Ι (a i) (a (i + 1)) → c i = F t := by
    have hNe : ∀ᵐ t ∂(volume : Measure ℝ), t ≠ a (i + 1) := ae_iff.mpr (by simp)
    filter_upwards [hNe] with t ht₀ ht
    rw [uIoc_of_le (ha (Nat.le_succ i))] at ht
    have ht' : t ∈ Ioo (a i) (a (i + 1)) := ⟨ht.1, lt_of_le_of_ne ht.2 ht₀⟩
    dsimp only [F, c]
    rw [(hasDerivAt_polygonPath hn edge hi ht').deriv,
      polygonPath_on_edge hn edge hi (Ioo_subset_Icc_self ht'), polygonAreaForm_apply, parallelogramDet]
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    ring
  have hInt (i : ℕ) (hi : i < n) : IntervalIntegrable F volume (a i) (a (i + 1)) :=
    intervalIntegrable_const.congr_ae ((ae_restrict_iff' measurableSet_uIoc).mpr (hLocal i hi))
  have hEnd : a n = 1 := div_self hnR.ne'
  change (∫ t in (0 : ℝ)..1, F t) = _
  rw [← hEnd, ← show a 0 = 0 by simp [a], ← intervalIntegral.sum_integral_adjacent_intervals hInt]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [← intervalIntegral.integral_congr_ae (hLocal i (Finset.mem_range.mp hi)),
    intervalIntegral.integral_const, smul_eq_mul]
  have hStep : a (i + 1) - a i = (n : ℝ)⁻¹ := by
    simp only [a, Nat.cast_add, Nat.cast_one, ← sub_div]
    ring
  rw [hStep]
  exact (inv_mul_cancel_left₀ hnR.ne' _)

/-- The absolute signed area swept by a closed sequence of oriented edges
is bounded by the squared perimeter divided by `4π`. -/
theorem abs_polygonArea_le_sq_perimeter (edge : ℕ → Plane) (n : ℕ)
    (hclosed : ∑ i ∈ Finset.range n, edge i = 0) :
    |∑ i ∈ Finset.range n, parallelogramDet (∑ j ∈ Finset.range i, edge j) (edge i) / 2| ≤
      (∑ i ∈ Finset.range n, ‖edge i‖) ^ 2 / (4 * Real.pi) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  obtain ⟨K, hLip⟩ := exists_lipschitz_polygonPath n edge
  have hEnd : polygonPath n edge 0 = polygonPath n edge 1 := by
    rw [polygonPath_zero, polygonPath_one]
    exact hclosed.symm
  have hDeriv : ∀ᵐ t ∂(volume : Measure ℝ), HasDerivAt (polygonPath n edge) (deriv (polygonPath n edge) t) t :=
    (hLip.ae_differentiableAt (μ := volume)).mono fun _ ht => ht.hasDerivAt
  obtain ⟨U, _, hMass, _, hBoundary⟩ := exists_integral_planar_filling_of_closed_lipschitz_length hLip hEnd hDeriv
  have hEval := hBoundary polygonAreaForm polygonAreaForm.contDiff
  simp only [polygonAreaForm_curl, mul_one] at hEval
  rw [integral_polygonAreaForm hn edge] at hEval
  change |∑ i ∈ Finset.range n, parallelogramDet (polygonVertex edge i) (edge i) / 2| ≤ _
  rw [← hEval, ← Real.norm_eq_abs]
  calc
    _ ≤ ∫ p, ‖U p‖ := norm_integral_le_integral_norm _
    _ = ‖U‖ := by rw [← lpNorm_one_eq_integral_norm (Lp.aestronglyMeasurable U), lpNorm, Lp.norm_def]
    _ ≤ _ := hMass.trans (div_le_div_of_nonneg_right
      (pow_le_pow_left₀ ENNReal.toReal_nonneg (variation_polygonPath_le hn edge) 2) (by positivity))

/-- The oriented determinant sum over all pairs of edges, taken in list order. -/
noncomputable def orderedDetSum : List Plane → ℝ
  | [] => 0
  | v :: r => (r.map (parallelogramDet v)).sum + orderedDetSum r

private theorem parallelogramDet_add_left (a b c : Plane) :
    parallelogramDet (a + b) c = parallelogramDet a c + parallelogramDet b c := by
  simp only [parallelogramDet, PiLp.add_apply]
  ring

private theorem parallelogramDet_add_right (a b c : Plane) :
    parallelogramDet a (b + c) = parallelogramDet a b + parallelogramDet a c := by
  simp only [parallelogramDet, PiLp.add_apply]
  ring

private theorem sum_map_parallelogramDet (v : Plane) (r : List Plane) :
    (r.map (parallelogramDet v)).sum = parallelogramDet v r.sum := by
  induction r with
  | nil => simp [parallelogramDet]
  | cons w r ih => simp only [List.map_cons, List.sum_cons, ih, parallelogramDet_add_right]

private theorem orderedDetSum_append (r s : List Plane) :
    orderedDetSum (r ++ s) = orderedDetSum r + orderedDetSum s + parallelogramDet r.sum s.sum := by
  induction r with
  | nil => simp [orderedDetSum, parallelogramDet]
  | cons v r ih =>
    simp only [List.cons_append, orderedDetSum, List.map_append, List.sum_append, List.sum_cons, ih,
      parallelogramDet_add_left, sum_map_parallelogramDet]
    abel

private theorem orderedDetSum_map_neg (r : List Plane) : orderedDetSum (r.map Neg.neg) = orderedDetSum r := by
  induction r with
  | nil => rfl
  | cons v r ih =>
    have hMap : (parallelogramDet (-v)) ∘ Neg.neg = parallelogramDet v := by
      funext w
      simp [parallelogramDet]
    simp only [List.map_cons, orderedDetSum, List.map_map, hMap, ih]

private theorem sum_range_getElem?_take (r : List Plane) {n : ℕ} (hn : n ≤ r.length) :
    (∑ i ∈ Finset.range n, r[i]?.getD 0) = (r.take n).sum := by
  induction n with
  | zero => simp
  | succ i ih =>
    have hi : i < r.length := Nat.lt_of_succ_le hn
    rw [Finset.sum_range_succ, ih hi.le, List.take_succ_eq_append_getElem hi, List.sum_append,
      List.getElem?_eq_getElem hi]
    simp

private theorem orderedDetSum_take (r : List Plane) {n : ℕ} (hn : n ≤ r.length) :
    orderedDetSum (r.take n) = ∑ i ∈ Finset.range n, parallelogramDet (r.take i).sum (r[i]?.getD 0) := by
  induction n with
  | zero => simp [orderedDetSum]
  | succ i ih =>
    have hi : i < r.length := Nat.lt_of_succ_le hn
    rw [List.take_succ_eq_append_getElem hi, orderedDetSum_append, Finset.sum_range_succ,
      ih hi.le, List.getElem?_eq_getElem hi]
    simp [orderedDetSum]

private theorem abs_orderedDetSum_div_two_le (r : List Plane) (hclosed : r.sum = 0) :
    |orderedDetSum r / 2| ≤ (r.map norm).sum ^ 2 / (4 * Real.pi) := by
  let edge (i : ℕ) : Plane := r[i]?.getD 0
  have hSum : ∑ i ∈ Finset.range r.length, edge i = 0 := by
    simpa using (sum_range_getElem?_take r le_rfl).trans (by simpa using hclosed)
  have hCost : ∑ i ∈ Finset.range r.length, ‖edge i‖ = (r.map norm).sum := by
    rw [← Fin.sum_univ_eq_sum_range, ← List.sum_ofFn]
    congr 1
    rw [← List.ofFn_getElem_eq_map r norm]
    congr 1
    funext i
    simp [edge]
  have hArea : ∑ i ∈ Finset.range r.length,
      parallelogramDet (∑ j ∈ Finset.range i, edge j) (edge i) / 2 = orderedDetSum r / 2 := by
    have hTake := orderedDetSum_take r (n := r.length) le_rfl
    rw [List.take_length] at hTake
    rw [← Finset.sum_div, hTake]
    congr 1
    exact Finset.sum_congr rfl fun i hi => congrArg (fun p => parallelogramDet p (edge i))
      (sum_range_getElem?_take r (Finset.mem_range.mp hi).le)
  simpa only [hArea, hCost] using abs_polygonArea_le_sq_perimeter edge r.length hSum

/-- Traversing the given edges and then their negatives in the same order
gives a closed polygon with twice the sum of their lengths. Its signed area
is the original ordered determinant sum. -/
theorem abs_orderedDetSum_le_sq_length (r : List Plane) :
    |orderedDetSum r| ≤ (r.map norm).sum ^ 2 / Real.pi := by
  have hNeg : (r.map Neg.neg).sum = -r.sum := by
    induction r with
    | nil => simp
    | cons v r ih => simp [ih, add_comm]
  have hClosed : (r ++ r.map Neg.neg).sum = 0 := by rw [List.sum_append, hNeg, add_neg_cancel]
  have hDouble : orderedDetSum (r ++ r.map Neg.neg) = 2 * orderedDetSum r := by
    rw [orderedDetSum_append, hNeg, orderedDetSum_map_neg]
    simp only [parallelogramDet, PiLp.neg_apply]
    ring
  have hNorm : ((r ++ r.map Neg.neg).map norm).sum = 2 * (r.map norm).sum := by
    simp only [List.map_append, List.sum_append, List.map_map, Function.comp_def, norm_neg, two_mul]
  have h := abs_orderedDetSum_div_two_le _ hClosed
  rw [hDouble, hNorm, mul_div_cancel_left₀ _ (by norm_num : (2 : ℝ) ≠ 0)] at h
  convert h using 1
  field_simp
  ring

end MinMax.FlatTorus
