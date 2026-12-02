import Mathlib.Analysis.Calculus.Rademacher
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.MeasureTheory.Measure.Hausdorff
import Mathlib.Order.Disjointed

/-!
# Hausdorff length of the zero-speed image

A countable family of closed local slow sets covers every point where a
Lipschitz path has derivative zero.  Disjointing these sets and cutting them
by a real mesh makes the path uniformly slow on pairwise disjoint measurable
pieces, so their Hausdorff image estimates can be summed.
-/

namespace MinMax

open Filter MeasureTheory Set
open scoped ENNReal NNReal Topology

variable {E : Type*} [NormedAddCommGroup E]
  {f : ℝ → E} {K ε : ℝ≥0}

private noncomputable def slowRadius (n : ℕ) : ℝ := ((n : ℝ) + 1)⁻¹

private noncomputable def slowMesh (n : ℕ) : ℝ := slowRadius n / 2

private theorem slowRadius_pos (n : ℕ) : 0 < slowRadius n := by
  simp only [slowRadius]
  exact inv_pos.mpr (by positivity)

private theorem slowMesh_pos (n : ℕ) : 0 < slowMesh n := by
  exact div_pos (slowRadius_pos n) (by positivity)

private def slowPointSet (f : ℝ → E) (ε : ℝ≥0) (n : ℕ) : Set ℝ :=
  Icc 0 1 ∩ ⋂ s : ℝ,
    {t | slowRadius n ≤ dist s t} ∪
      {t | dist (f s) (f t) ≤ (ε : ℝ) * dist s t}

private theorem mem_slowPointSet_iff {t : ℝ} :
    t ∈ slowPointSet f ε n ↔
      t ∈ Icc (0 : ℝ) 1 ∧ ∀ s : ℝ,
        slowRadius n ≤ dist s t ∨
          dist (f s) (f t) ≤ (ε : ℝ) * dist s t := by
  simp only [slowPointSet, mem_inter_iff, mem_iInter, mem_union, mem_ofPred_eq]

private theorem isClosed_slowPointSet (hf : Continuous f) (ε : ℝ≥0) (n : ℕ) :
    IsClosed (slowPointSet f ε n) := by
  apply isClosed_Icc.inter
  apply isClosed_iInter
  intro s
  exact (isClosed_le continuous_const (continuous_const.dist continuous_id)).union
    (isClosed_le (continuous_const.dist hf)
      (continuous_const.mul (continuous_const.dist continuous_id)))

variable [NormedSpace ℝ E] in
private theorem mem_iUnion_slowPointSet_of_hasDerivAt_zero
    (hε : 0 < ε) {t : ℝ} (htI : t ∈ Icc (0 : ℝ) 1) (ht : HasDerivAt f 0 t) :
    t ∈ ⋃ n : ℕ, slowPointSet f ε n := by
  have hsmall : ∀ᶠ s in 𝓝 t, ‖f s - f t‖ ≤ (ε : ℝ) * ‖s - t‖ := by
    simpa only [smul_zero, sub_zero] using
      (hasDerivAt_iff_isLittleO.mp ht).def (show (0 : ℝ) < ε from hε)
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp hsmall
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt hδ
  refine mem_iUnion.mpr ⟨n, mem_slowPointSet_iff.mpr ⟨htI, fun s => ?_⟩⟩
  by_cases hfar : slowRadius n ≤ dist s t
  · exact Or.inl hfar
  · right
    have hn' : slowRadius n < δ := by
      simpa only [slowRadius, one_div] using hn
    have hst : dist s t < δ := (lt_of_not_ge hfar).trans hn'
    have hs := hball hst
    change ‖f s - f t‖ ≤ (ε : ℝ) * ‖s - t‖ at hs
    simpa only [dist_eq_norm] using hs

private def slowCell (n : ℕ) (k : ℤ) : Set ℝ :=
  Ico ((k : ℝ) * slowMesh n) (((k : ℝ) + 1) * slowMesh n)

private def slowPiece (f : ℝ → E) (ε : ℝ≥0) (p : ℕ × ℤ) : Set ℝ :=
  disjointed (slowPointSet f ε) p.1 ∩ slowCell p.1 p.2

private theorem measurableSet_slowPiece (hf : Continuous f) (ε : ℝ≥0) (p : ℕ × ℤ) :
    MeasurableSet (slowPiece f ε p) :=
  (MeasurableSet.disjointed (fun n => (isClosed_slowPointSet hf ε n).measurableSet) p.1).inter
    measurableSet_Ico

private theorem slowPiece_subset_Icc (p : ℕ × ℤ) :
    slowPiece f ε p ⊆ Icc (0 : ℝ) 1 :=
  inter_subset_left.trans <| (disjointed_subset (slowPointSet f ε) p.1).trans inter_subset_left

private theorem floor_div_eq_of_mem_slowCell {n : ℕ} {k : ℤ} {t : ℝ}
    (ht : t ∈ slowCell n k) : ⌊t / slowMesh n⌋ = k := by
  rw [Int.floor_eq_iff]
  constructor
  · exact (le_div_iff₀ (slowMesh_pos n)).2 ht.1
  · exact (div_lt_iff₀ (slowMesh_pos n)).2 ht.2

private theorem exists_mem_slowCell (n : ℕ) (t : ℝ) : ∃ k : ℤ, t ∈ slowCell n k := by
  let k : ℤ := ⌊t / slowMesh n⌋
  refine ⟨k, ?_⟩
  rw [slowCell]
  have hk := (Int.floor_eq_iff (a := t / slowMesh n) (z := k)).mp rfl
  exact ⟨(le_div_iff₀ (slowMesh_pos n)).mp hk.1,
    (div_lt_iff₀ (slowMesh_pos n)).mp hk.2⟩

private theorem pairwiseDisjoint_slowPiece :
    ∀ ⦃p q : ℕ × ℤ⦄, p ≠ q → Disjoint (slowPiece f ε p) (slowPiece f ε q) := by
  intro p q hpq
  apply disjoint_left.mpr
  intro t htp htq
  by_cases hn : p.1 = q.1
  · have hk : p.2 = q.2 := by
      have hp := floor_div_eq_of_mem_slowCell htp.2
      have hq := floor_div_eq_of_mem_slowCell htq.2
      rw [← hn] at hq
      exact hp.symm.trans hq
    exact hpq (Prod.ext hn hk)
  · exact disjoint_left.mp (disjoint_disjointed (slowPointSet f ε) hn) htp.1 htq.1

private theorem iUnion_slowPiece_subset_Icc :
    ⋃ p : ℕ × ℤ, slowPiece f ε p ⊆ Icc (0 : ℝ) 1 :=
  iUnion_subset slowPiece_subset_Icc

private theorem iUnion_slowPointSet_subset_iUnion_slowPiece :
    ⋃ n : ℕ, slowPointSet f ε n ⊆ ⋃ p : ℕ × ℤ, slowPiece f ε p := by
  intro t ht
  have ht' : t ∈ ⋃ n : ℕ, disjointed (slowPointSet f ε) n := by
    simpa only [iUnion_disjointed] using ht
  obtain ⟨n, htn⟩ := mem_iUnion.mp ht'
  obtain ⟨k, htk⟩ := exists_mem_slowCell n t
  exact mem_iUnion.mpr ⟨(n, k), htn, htk⟩

private theorem lipschitzOnWith_slowPiece (p : ℕ × ℤ) :
    LipschitzOnWith ε f (slowPiece f ε p) := by
  apply LipschitzOnWith.of_dist_le_mul
  intro x hx y hy
  have hxA : x ∈ slowPointSet f ε p.1 := disjointed_subset _ _ hx.1
  have hdist : dist y x < slowRadius p.1 := by
    rw [Real.dist_eq]
    have hxc := hx.2
    have hyc := hy.2
    simp only [slowCell, mem_Ico, slowMesh] at hxc hyc
    rw [abs_lt]
    constructor <;> linarith [slowRadius_pos p.1]
  simpa only [dist_comm x y, dist_comm (f x) (f y)] using
    (mem_slowPointSet_iff.mp hxA).2 y |>.resolve_left (not_le_of_gt hdist)

variable [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E] in
private theorem hausdorffMeasure_image_hasDerivAt_zero_le
    (hf : LipschitzWith K f) (ε : ℝ≥0) (hε : 0 < ε) :
    μH[1] (f '' {t ∈ Icc (0 : ℝ) 1 | HasDerivAt f 0 t}) ≤ (ε : ℝ≥0∞) := by
  let P : ℕ × ℤ → Set ℝ := slowPiece f ε
  have hcover : f '' {t ∈ Icc (0 : ℝ) 1 | HasDerivAt f 0 t} ⊆ ⋃ p, f '' P p := by
    rintro y ⟨t, ⟨htI, ht⟩, rfl⟩
    have htSlow := mem_iUnion_slowPointSet_of_hasDerivAt_zero hε htI ht
    have htPieces := iUnion_slowPointSet_subset_iUnion_slowPiece htSlow
    obtain ⟨p, htp⟩ := mem_iUnion.mp htPieces
    exact mem_iUnion.mpr ⟨p, t, htp, rfl⟩
  have hmeas (p : ℕ × ℤ) : MeasurableSet (P p) :=
    measurableSet_slowPiece hf.continuous ε p
  have hdisj : Pairwise (fun p q => Disjoint (P p) (P q)) := by
    intro p q hpq
    exact pairwiseDisjoint_slowPiece hpq
  have hsum : ∑' p, μH[1] (P p) ≤ μH[1] (⋃ p, P p) :=
    tsum_meas_le_meas_iUnion_of_disjoint _ hmeas hdisj
  calc
    μH[1] (f '' {t ∈ Icc (0 : ℝ) 1 | HasDerivAt f 0 t})
        ≤ μH[1] (⋃ p, f '' P p) := measure_mono hcover
    _ ≤ ∑' p, μH[1] (f '' P p) := measure_iUnion_le _
    _ ≤ ∑' p, (ε : ℝ≥0∞) * μH[1] (P p) := ENNReal.tsum_le_tsum fun p => by
      simpa only [ENNReal.rpow_one] using
        (lipschitzOnWith_slowPiece (f := f) (ε := ε) p).hausdorffMeasure_image_le
          (d := 1) zero_le_one
    _ = (ε : ℝ≥0∞) * ∑' p, μH[1] (P p) := ENNReal.tsum_mul_left
    _ ≤ (ε : ℝ≥0∞) * μH[1] (⋃ p, P p) := by gcongr
    _ ≤ (ε : ℝ≥0∞) * μH[1] (Icc (0 : ℝ) 1) :=
      by
        gcongr
        exact iUnion_slowPiece_subset_Icc (f := f) (ε := ε)
    _ = (ε : ℝ≥0∞) := by
      rw [hausdorffMeasure_real, Real.volume_Icc]
      norm_num

variable [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- The image of the points in `[0, 1]` where a Lipschitz path has derivative
zero has one-dimensional Hausdorff measure zero. -/
theorem hausdorffMeasure_image_hasDerivAt_zero (hf : LipschitzWith K f) :
    μH[1] (f '' {t ∈ Icc (0 : ℝ) 1 | HasDerivAt f 0 t}) = 0 := by
  rw [← nonpos_iff_eq_zero]
  apply ENNReal.le_of_forall_pos_le_add
  intro ε hε _
  simpa only [zero_add] using hausdorffMeasure_image_hasDerivAt_zero_le hf ε hε

variable [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] in
/-- For a Lipschitz path into a finite-dimensional real normed vector space,
the image of the zero set of the total derivative has Hausdorff length zero.
At nondifferentiability points `deriv` is zero by definition; Rademacher's
theorem and the global Lipschitz image estimate handle that extra null set. -/
theorem hausdorffMeasure_image_deriv_zero (hf : LipschitzWith K f) :
    μH[1] (f '' {t ∈ Icc (0 : ℝ) 1 | deriv f t = 0}) = 0 := by
  let S := {t ∈ Icc (0 : ℝ) 1 | HasDerivAt f 0 t}
  let N := {t : ℝ | ¬DifferentiableAt ℝ f t}
  have hcover : f '' {t ∈ Icc (0 : ℝ) 1 | deriv f t = 0} ⊆ f '' S ∪ f '' N := by
    rintro y ⟨t, ⟨htI, ht⟩, rfl⟩
    by_cases hdiff : DifferentiableAt ℝ f t
    · left
      refine ⟨t, ⟨htI, ?_⟩, rfl⟩
      simpa only [ht] using hdiff.hasDerivAt
    · exact Or.inr ⟨t, hdiff, rfl⟩
  have hS : μH[1] (f '' S) = 0 := by
    exact hausdorffMeasure_image_hasDerivAt_zero hf
  have hN : μH[1] (N : Set ℝ) = 0 := by
    rw [hausdorffMeasure_real]
    exact ae_iff.mp hf.ae_differentiableAt_real
  have hfN : μH[1] (f '' N) = 0 := by
    apply le_antisymm
    · calc
        μH[1] (f '' N) ≤ (K : ℝ≥0∞) ^ (1 : ℝ) * μH[1] N :=
          hf.hausdorffMeasure_image_le zero_le_one N
        _ = 0 := by rw [hN, mul_zero]
    · exact bot_le
  exact measure_mono_null hcover (measure_union_null hS hfN)

end MinMax
