import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Topology.Instances.Rat

/-!
# Compact signed-slope patches at regular parameters

For a continuous real-valued function, this module covers every point of the
unit interval where the derivative is nonzero by one of countably many compact
sets of arbitrarily small diameter.  On each set the function has a uniform
positive lower slope in one fixed orientation.

## Main results

* `MinMax.isCompact_signedSlopePatch` — every rational signed-slope patch is compact.
* `MinMax.diam_signedSlopePatch_le` — every patch has diameter at most the chosen scale.
* `MinMax.signedSlopePatch_order` — the patch carries a uniform signed lower slope.
* `MinMax.exists_countable_compact_signedSlopePatch_cover` — the patches cover all
  points in `[0, 1]` where `deriv f` is nonzero.
-/

open Filter Metric Set Topology

namespace MinMax

/-- A countable index type consisting of a natural slope scale, two rational
endpoints, and an orientation (`true` for increasing, `false` for decreasing). -/
abbrev SignedSlopePatchIndex := ℕ × ℚ × ℚ × Bool

/-- The positive lower-slope constant attached to an index. -/
noncomputable def signedSlopeConstant (i : SignedSlopePatchIndex) : ℝ :=
  1 / ((i.1 : ℝ) + 1)

theorem signedSlopeConstant_pos (i : SignedSlopePatchIndex) :
    0 < signedSlopeConstant i := by
  unfold signedSlopeConstant
  exact one_div_pos.mpr (by positivity)

/-- The increment of `f` from `x` to `y`, with the orientation selected by `increasing`. -/
def signedSlopeIncrement (f : ℝ → ℝ) (increasing : Bool) (x y : ℝ) : ℝ :=
  if increasing then f y - f x else f x - f y

/-- The patch with rational endpoints attached to `i`.  Its defining condition
only constrains secants pointing to the right of the base point; this makes the
condition closed while still comparing every ordered pair in the patch. -/
def signedSlopePatch (f : ℝ → ℝ) (δ : ℝ) (i : SignedSlopePatchIndex) : Set ℝ :=
  Icc (0 : ℝ) 1 ∩
    Icc (i.2.1 : ℝ) (i.2.2.1 : ℝ) ∩
      {_t | (i.2.2.1 : ℝ) - (i.2.1 : ℝ) ≤ δ} ∩
        ⋂ s ∈ Icc (i.2.1 : ℝ) (i.2.2.1 : ℝ),
          {t | s ≤ t ∨
            signedSlopeConstant i * (s - t) ≤
              signedSlopeIncrement f i.2.2.2 t s}

theorem mem_signedSlopePatch_iff {f : ℝ → ℝ} {δ : ℝ}
    {i : SignedSlopePatchIndex} {t : ℝ} :
    t ∈ signedSlopePatch f δ i ↔
      t ∈ Icc (0 : ℝ) 1 ∧
      t ∈ Icc (i.2.1 : ℝ) (i.2.2.1 : ℝ) ∧
      (i.2.2.1 : ℝ) - (i.2.1 : ℝ) ≤ δ ∧
      ∀ s ∈ Icc (i.2.1 : ℝ) (i.2.2.1 : ℝ),
        s ≤ t ∨
          signedSlopeConstant i * (s - t) ≤
            signedSlopeIncrement f i.2.2.2 t s := by
  simp only [signedSlopePatch, mem_inter_iff, mem_ofPred_eq, mem_iInter]
  tauto

/-- Every rational signed-slope patch of a continuous function is compact. -/
theorem isCompact_signedSlopePatch {f : ℝ → ℝ} (hf : Continuous f)
    (δ : ℝ) (i : SignedSlopePatchIndex) :
    IsCompact (signedSlopePatch f δ i) := by
  have hcondition (s : ℝ) : IsClosed
      {t : ℝ | s ≤ t ∨
        signedSlopeConstant i * (s - t) ≤
          signedSlopeIncrement f i.2.2.2 t s} := by
    have hlhs : Continuous (fun t : ℝ => signedSlopeConstant i * (s - t)) :=
      continuous_const.mul (continuous_const.sub continuous_id)
    have hrhs : Continuous (fun t : ℝ => signedSlopeIncrement f i.2.2.2 t s) := by
      cases hi : i.2.2.2 with
      | false =>
          simp only [signedSlopeIncrement, Bool.false_eq_true, ↓reduceIte]
          fun_prop
      | true =>
          simp only [signedSlopeIncrement, ↓reduceIte]
          fun_prop
    rw [show {t : ℝ | s ≤ t ∨
        signedSlopeConstant i * (s - t) ≤
          signedSlopeIncrement f i.2.2.2 t s} =
        Ici s ∪ {t : ℝ | signedSlopeConstant i * (s - t) ≤
          signedSlopeIncrement f i.2.2.2 t s} by
      ext t
      simp]
    exact isClosed_Ici.union (isClosed_le hlhs hrhs)
  have hclosed : IsClosed (signedSlopePatch f δ i) := by
    have hwidth : IsClosed {t : ℝ | (i.2.2.1 : ℝ) - (i.2.1 : ℝ) ≤ δ} :=
      isClosed_le continuous_const continuous_const
    have hall : IsClosed
        (⋂ s ∈ Icc (i.2.1 : ℝ) (i.2.2.1 : ℝ),
          {t : ℝ | s ≤ t ∨ signedSlopeConstant i * (s - t) ≤
            signedSlopeIncrement f i.2.2.2 t s}) :=
      isClosed_biInter fun s _ => hcondition s
    unfold signedSlopePatch
    exact ((isClosed_Icc.inter isClosed_Icc).inter hwidth).inter hall
  exact isCompact_Icc.of_isClosed_subset hclosed fun t ht =>
    (mem_signedSlopePatch_iff.mp ht).1

/-- Every patch has diameter at most `δ`. -/
theorem diam_signedSlopePatch_le {f : ℝ → ℝ} {δ : ℝ} (hδ : 0 ≤ δ)
    (i : SignedSlopePatchIndex) :
    Metric.diam (signedSlopePatch f δ i) ≤ δ := by
  apply Metric.diam_le_of_forall_dist_le hδ
  intro x hx y hy
  have hx' := mem_signedSlopePatch_iff.mp hx
  have hy' := mem_signedSlopePatch_iff.mp hy
  rw [Real.dist_eq]
  have hxy : |x - y| ≤ (i.2.2.1 : ℝ) - (i.2.1 : ℝ) := by
    rw [abs_le]
    constructor <;> linarith [hx'.2.1.1, hx'.2.1.2, hy'.2.1.1, hy'.2.1.2]
  exact hxy.trans hx'.2.2.1

/-- The defining orientation supplies a positive uniform lower slope on a patch. -/
theorem signedSlopePatch_order {f : ℝ → ℝ} {δ : ℝ}
    (i : SignedSlopePatchIndex) {x y : ℝ}
    (hx : x ∈ signedSlopePatch f δ i) (hy : y ∈ signedSlopePatch f δ i)
    (hxy : x < y) :
    signedSlopeConstant i * (y - x) ≤
      signedSlopeIncrement f i.2.2.2 x y := by
  have h := (mem_signedSlopePatch_iff.mp hx).2.2.2 y
    (mem_signedSlopePatch_iff.mp hy).2.1
  exact h.resolve_left (not_le_of_gt hxy)

/-- The signed lower slope is an antilipschitz estimate on each patch. -/
theorem signedSlopePatch_dist_le {f : ℝ → ℝ} {δ : ℝ}
    (i : SignedSlopePatchIndex) {x y : ℝ}
    (hx : x ∈ signedSlopePatch f δ i) (hy : y ∈ signedSlopePatch f δ i) :
    signedSlopeConstant i * dist x y ≤ dist (f x) (f y) := by
  rcases lt_trichotomy x y with hxy | rfl | hyx
  · have h := signedSlopePatch_order i hx hy hxy
    have hinc : signedSlopeIncrement f i.2.2.2 x y ≤ |f y - f x| := by
      cases hi : i.2.2.2 with
      | false => simpa [signedSlopeIncrement, hi, abs_sub_comm] using le_abs_self (f x - f y)
      | true => simpa [signedSlopeIncrement, hi] using le_abs_self (f y - f x)
    rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr hxy.le), neg_sub,
      Real.dist_eq, abs_sub_comm]
    exact h.trans hinc
  · simp
  · have h := signedSlopePatch_order i hy hx hyx
    have hinc : signedSlopeIncrement f i.2.2.2 y x ≤ |f x - f y| := by
      cases hi : i.2.2.2 with
      | false => simpa [signedSlopeIncrement, hi, abs_sub_comm] using le_abs_self (f y - f x)
      | true => simpa [signedSlopeIncrement, hi] using le_abs_self (f x - f y)
    rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hyx.le), Real.dist_eq]
    exact h.trans hinc

/-- A signed-slope patch is a set on which `f` is injective. -/
theorem injOn_signedSlopePatch {f : ℝ → ℝ} {δ : ℝ}
    (i : SignedSlopePatchIndex) : InjOn f (signedSlopePatch f δ i) := by
  intro x hx y hy hxy
  by_contra hne
  have hdist := signedSlopePatch_dist_le i hx hy
  rw [hxy, dist_self] at hdist
  exact (not_lt_of_ge hdist) (mul_pos (signedSlopeConstant_pos i) (dist_pos.mpr hne))

private theorem mem_signedSlopePatch_of_pos_deriv
    {f : ℝ → ℝ} {δ t : ℝ} (hδ : 0 < δ) (htI : t ∈ Icc (0 : ℝ) 1)
    (ht : 0 < deriv f t) :
    ∃ i : SignedSlopePatchIndex, t ∈ signedSlopePatch f δ i := by
  have hDiff : DifferentiableAt ℝ f t := by
    by_contra h
    rw [deriv_zero_of_not_differentiableAt h] at ht
    exact lt_irrefl 0 ht
  have hSlope := hasDerivAt_iff_tendsto_slope.mp hDiff.hasDerivAt
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt ht
  have hn' : signedSlopeConstant (n, 0, 0, true) < deriv f t := by
    simpa [signedSlopeConstant] using hn
  have hN : ∀ᶠ s in 𝓝[≠] t, signedSlopeConstant (n, 0, 0, true) < slope f t s := by
    exact hSlope.eventually (Ioi_mem_nhds hn')
  have hA := eventually_nhdsWithin_iff.mp hN
  obtain ⟨r, hr, hBall⟩ := Metric.mem_nhds_iff.mp hA
  let η := min r δ
  have hη : 0 < η := lt_min hr hδ
  obtain ⟨a, ha, hat⟩ := exists_rat_btwn (show t - η / 3 < t by linarith)
  obtain ⟨b, htb, hb⟩ := exists_rat_btwn (show t < t + η / 3 by linarith)
  let i : SignedSlopePatchIndex := (n, a, b, true)
  refine ⟨i, mem_signedSlopePatch_iff.mpr ⟨?_, ?_, ?_, ?_⟩⟩
  · exact htI
  · exact ⟨hat.le, htb.le⟩
  · change (b : ℝ) - (a : ℝ) ≤ δ
    have hηδ : η ≤ δ := min_le_right _ _
    linarith
  · intro s hs
    by_cases hst : s ≤ t
    · exact Or.inl hst
    · right
      have hts : t < s := lt_of_not_ge hst
      have hsNear : dist s t < r := by
        rw [Real.dist_eq, abs_lt]
        have hηr : η ≤ r := min_le_left _ _
        constructor <;> linarith [hs.1, hs.2]
      have hsSlope := hBall hsNear (by simpa using ne_of_gt hts)
      rw [slope_def_field] at hsSlope
      have hmul := (lt_div_iff₀ (sub_pos.mpr hts)).mp hsSlope
      simpa [i, signedSlopeConstant, signedSlopeIncrement] using hmul.le

private theorem mem_signedSlopePatch_of_neg_deriv
    {f : ℝ → ℝ} {δ t : ℝ} (hδ : 0 < δ) (htI : t ∈ Icc (0 : ℝ) 1)
    (ht : deriv f t < 0) :
    ∃ i : SignedSlopePatchIndex, t ∈ signedSlopePatch f δ i := by
  have hDiff : DifferentiableAt ℝ f t := by
    by_contra h
    rw [deriv_zero_of_not_differentiableAt h] at ht
    exact lt_irrefl 0 ht
  have hSlope := hasDerivAt_iff_tendsto_slope.mp hDiff.hasDerivAt
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt (neg_pos.mpr ht)
  have hn' : deriv f t < -signedSlopeConstant (n, 0, 0, false) := by
    simpa [signedSlopeConstant] using (neg_lt_neg hn)
  have hN : ∀ᶠ s in 𝓝[≠] t, slope f t s < -signedSlopeConstant (n, 0, 0, false) := by
    exact hSlope.eventually (Iio_mem_nhds hn')
  have hA := eventually_nhdsWithin_iff.mp hN
  obtain ⟨r, hr, hBall⟩ := Metric.mem_nhds_iff.mp hA
  let η := min r δ
  have hη : 0 < η := lt_min hr hδ
  obtain ⟨a, ha, hat⟩ := exists_rat_btwn (show t - η / 3 < t by linarith)
  obtain ⟨b, htb, hb⟩ := exists_rat_btwn (show t < t + η / 3 by linarith)
  let i : SignedSlopePatchIndex := (n, a, b, false)
  refine ⟨i, mem_signedSlopePatch_iff.mpr ⟨?_, ?_, ?_, ?_⟩⟩
  · exact htI
  · exact ⟨hat.le, htb.le⟩
  · change (b : ℝ) - (a : ℝ) ≤ δ
    have hηδ : η ≤ δ := min_le_right _ _
    linarith
  · intro s hs
    by_cases hst : s ≤ t
    · exact Or.inl hst
    · right
      have hts : t < s := lt_of_not_ge hst
      have hsNear : dist s t < r := by
        rw [Real.dist_eq, abs_lt]
        have hηr : η ≤ r := min_le_left _ _
        constructor <;> linarith [hs.1, hs.2]
      have hsSlope := hBall hsNear (by simpa using ne_of_gt hts)
      rw [slope_def_field] at hsSlope
      change (f s - f t) / (s - t) < -(1 / ((n : ℝ) + 1)) at hsSlope
      have hmul := (div_lt_iff₀ (sub_pos.mpr hts)).mp hsSlope
      change signedSlopeConstant i * (s - t) ≤ f t - f s
      change (1 / ((n : ℝ) + 1)) * (s - t) ≤ f t - f s
      nlinarith

/-- Every point with nonzero derivative belongs to one rational signed-slope patch. -/
theorem mem_signedSlopePatch_of_deriv_ne_zero
    {f : ℝ → ℝ} {δ t : ℝ} (hδ : 0 < δ) (htI : t ∈ Icc (0 : ℝ) 1)
    (ht : deriv f t ≠ 0) :
    ∃ i : SignedSlopePatchIndex, t ∈ signedSlopePatch f δ i := by
  rcases lt_or_gt_of_ne ht with htneg | htpos
  · exact mem_signedSlopePatch_of_neg_deriv hδ htI htneg
  · exact mem_signedSlopePatch_of_pos_deriv hδ htI htpos

/-- Countably many compact patches of diameter at most `δ` cover all points
of `[0, 1]` where the derivative is nonzero.  Each patch has a positive
uniform lower slope in one of the two orientations. -/
theorem exists_countable_compact_signedSlopePatch_cover
    (f : ℝ → ℝ) (hf : Continuous f) {δ : ℝ} (hδ : 0 < δ) :
    ∃ K : SignedSlopePatchIndex → Set ℝ,
      (∀ i, IsCompact (K i)) ∧
      (∀ i, Metric.diam (K i) ≤ δ) ∧
      (∀ t ∈ Icc (0 : ℝ) 1, deriv f t ≠ 0 → ∃ i, t ∈ K i) ∧
      ∀ i, ∃ c : ℝ, 0 < c ∧
        ((∀ x ∈ K i, ∀ y ∈ K i, x < y → c * (y - x) ≤ f y - f x) ∨
          (∀ x ∈ K i, ∀ y ∈ K i, x < y → c * (y - x) ≤ f x - f y)) := by
  refine ⟨signedSlopePatch f δ, ?_, ?_, ?_, ?_⟩
  · exact fun i => isCompact_signedSlopePatch hf δ i
  · exact fun i => diam_signedSlopePatch_le hδ.le i
  · intro t htI ht
    exact mem_signedSlopePatch_of_deriv_ne_zero hδ htI ht
  · intro i
    refine ⟨signedSlopeConstant i, signedSlopeConstant_pos i, ?_⟩
    cases hi : i.2.2.2
    · right
      intro x hx y hy hxy
      simpa [signedSlopeIncrement, hi] using signedSlopePatch_order i hx hy hxy
    · left
      intro x hx y hy hxy
      simpa [signedSlopeIncrement, hi] using signedSlopePatch_order i hx hy hxy

end MinMax
