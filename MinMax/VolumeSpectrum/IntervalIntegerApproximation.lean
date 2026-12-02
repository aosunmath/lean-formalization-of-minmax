import MinMax.VolumeSpectrum.IntervalMeasureApproximation
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Integer interval-step approximation

This module upgrades finite interval approximation in measure to a quantitative
`L¹` approximation for finite-range integer-valued multiplicities on `[0, 1]`.
-/

open Filter MeasureTheory Set Topology
open scoped symmDiff

namespace MinMax

/-- The relative-open subset of `[0, 1]` encoded by a finite interval family. -/
def relativeIntervalUnion (t : Finset (ℝ × ℝ)) : Set ℝ :=
  Icc (0 : ℝ) 1 ∩ ⋃ p ∈ t, Ioo p.1 p.2

/-- A finite integer linear combination of relative-open interval unions. -/
noncomputable def intervalStep (A : Finset ℤ) (T : ℤ → Finset (ℝ × ℝ)) : ℝ → ℝ :=
  fun x => ∑ k ∈ A, (k : ℝ) * (relativeIntervalUnion (T k)).indicator 1 x

/-- The level set of an integer-valued function. -/
def integerLevelSet (θ : ℝ → ℤ) (k : ℤ) : Set ℝ :=
  {x | θ x = k}

theorem measurableSet_relativeIntervalUnion (t : Finset (ℝ × ℝ)) :
    MeasurableSet (relativeIntervalUnion t) := by
  exact measurableSet_Icc.inter
    (t.measurableSet_biUnion fun _ _ => measurableSet_Ioo)

theorem integrable_intervalStep (μ : Measure ℝ) [IsFiniteMeasure μ]
    (A : Finset ℤ) (T : ℤ → Finset (ℝ × ℝ)) : Integrable (intervalStep A T) μ := by
  apply integrable_finsetSum
  intro k _
  refine ((integrable_const (μ := μ) (k : ℝ)).indicator
    (measurableSet_relativeIntervalUnion (T k))).congr ?_
  filter_upwards [] with x
  by_cases hx : x ∈ relativeIntervalUnion (T k) <;> simp [hx]

theorem measurableSet_integerLevelSet {θ : ℝ → ℤ} (hθ : Measurable θ) (k : ℤ) :
    MeasurableSet (integerLevelSet θ k) := by
  exact (measurableSet_singleton k).preimage hθ

/-- The `L¹` error of a finite integer interval step function is bounded by the
sum of the coefficient-weighted symmetric-difference masses of its level-set
approximations. -/
theorem integral_abs_sub_intervalStep_le
    (μ : Measure ℝ) [IsFiniteMeasure μ]
    (θ : ℝ → ℤ) (hθmeas : Measurable θ)
    (A : Finset ℤ) (hθA : ∀ x, θ x ∈ A)
    (T : ℤ → Finset (ℝ × ℝ)) :
    (∫ x, |(θ x : ℝ) - intervalStep A T x| ∂μ) ≤
      ∑ k ∈ A, |(k : ℝ)| * μ.real
        (integerLevelSet θ k ∆ relativeIntervalUnion (T k)) := by
  classical
  let S : ℤ → Set ℝ := integerLevelSet θ
  let V : ℤ → Set ℝ := fun k => relativeIntervalUnion (T k)
  have hS (k : ℤ) : MeasurableSet (S k) := measurableSet_integerLevelSet hθmeas k
  have hV (k : ℤ) : MeasurableSet (V k) := measurableSet_relativeIntervalUnion _
  have hSV (k : ℤ) : MeasurableSet (S k ∆ V k) := (hS k).symmDiff (hV k)
  have hrepr (x : ℝ) :
      (θ x : ℝ) = ∑ k ∈ A, (k : ℝ) * (S k).indicator 1 x := by
    rw [Finset.sum_eq_single (θ x)]
    · simp [S, integerLevelSet]
    · intro b hb hne
      simp [S, integerLevelSet, hne.symm]
    · intro hnot
      exact (hnot (hθA x)).elim
  have hpoint (x : ℝ) :
      |(θ x : ℝ) - intervalStep A T x| ≤
        ∑ k ∈ A, (S k ∆ V k).indicator (fun _ => |(k : ℝ)|) x := by
    rw [hrepr x]
    change
      |(∑ k ∈ A, (k : ℝ) * (S k).indicator 1 x) -
          ∑ k ∈ A, (k : ℝ) * (V k).indicator 1 x| ≤ _
    rw [← Finset.sum_sub_distrib]
    calc
      |∑ k ∈ A,
          ((k : ℝ) * (S k).indicator 1 x - (k : ℝ) * (V k).indicator 1 x)|
          ≤ ∑ k ∈ A,
              |(k : ℝ) * (S k).indicator 1 x - (k : ℝ) * (V k).indicator 1 x| :=
        Finset.abs_sum_le_sum_abs _ _
      _ = ∑ k ∈ A, (S k ∆ V k).indicator (fun _ => |(k : ℝ)|) x := by
        apply Finset.sum_congr rfl
        intro k hk
        by_cases hsx : x ∈ S k <;> by_cases hvx : x ∈ V k <;>
          simp [Set.mem_symmDiff, hsx, hvx]
  have hlevelInt (k : ℤ) :
      Integrable (fun x => (k : ℝ) * (S k).indicator 1 x) μ := by
    refine ((integrable_const (μ := μ) (k : ℝ)).indicator (hS k)).congr ?_
    filter_upwards [] with x
    by_cases hx : x ∈ S k <;> simp [hx]
  have hlhs : Integrable (fun x => |(θ x : ℝ) - intervalStep A T x|) μ := by
    have hsumS : Integrable (fun x => ∑ k ∈ A,
        (k : ℝ) * (S k).indicator 1 x) μ :=
      integrable_finsetSum A fun k _ => hlevelInt k
    have hsub := hsumS.sub (integrable_intervalStep μ A T)
    refine hsub.abs.congr ?_
    filter_upwards [] with x
    rw [hrepr x]
    rfl
  have hrhs : Integrable (fun x =>
      ∑ k ∈ A, (S k ∆ V k).indicator (fun _ => |(k : ℝ)|) x) μ := by
    exact integrable_finsetSum A fun k _ =>
      (integrable_const (μ := μ) |(k : ℝ)|).indicator (hSV k)
  calc
    (∫ x, |(θ x : ℝ) - intervalStep A T x| ∂μ)
        ≤ ∫ x, ∑ k ∈ A,
            (S k ∆ V k).indicator (fun _ => |(k : ℝ)|) x ∂μ :=
      integral_mono hlhs hrhs hpoint
    _ = ∑ k ∈ A, |(k : ℝ)| * μ.real (S k ∆ V k) := by
      rw [integral_finsetSum A]
      · apply Finset.sum_congr rfl
        intro k hk
        rw [integral_indicator_const |(k : ℝ)| (hSV k)]
        simp [smul_eq_mul, mul_comm]
      · intro k hk
        exact (integrable_const (μ := μ) |(k : ℝ)|).indicator (hSV k)

/-- Every measurable finite-range integer multiplicity supported on `[0, 1]`
away from its zero level admits arbitrarily accurate `L¹` approximation by a
finite integer combination of relative-open interval unions. -/
theorem exists_intervalStep_integral_abs_sub_lt
    (μ : Measure ℝ) [IsFiniteMeasure μ]
    (θ : ℝ → ℤ) (hθmeas : Measurable θ)
    (A : Finset ℤ) (hθA : ∀ x, θ x ∈ A)
    (hθsupp : ∀ x, θ x ≠ 0 → x ∈ Icc (0 : ℝ) 1)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ T : ℤ → Finset (ℝ × ℝ),
      (∫ x, |(θ x : ℝ) - intervalStep A T x| ∂μ) < ε := by
  classical
  let C : ℝ := ∑ k ∈ A, |(k : ℝ)|
  let δ : ℝ := ε / (C + 1)
  have hC : 0 ≤ C := by
    exact Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hC1 : 0 < C + 1 := by linarith
  have hδ : 0 < δ := div_pos hε hC1
  have hδENN : ENNReal.ofReal δ ≠ 0 := (ENNReal.ofReal_pos.mpr hδ).ne'
  have hex (k : ℤ) (hk : k ∈ A) (hk0 : k ≠ 0) :
      ∃ t : Finset (ℝ × ℝ),
        μ (integerLevelSet θ k ∆ relativeIntervalUnion t) < ENNReal.ofReal δ := by
    apply exists_finset_Ioo_measure_symmDiff_lt μ
      (measurableSet_integerLevelSet hθmeas k)
    · intro x hx
      change θ x = k at hx
      exact hθsupp x fun hzero => hk0 (hx.symm.trans hzero)
    · exact hδENN
  let T : ℤ → Finset (ℝ × ℝ) := fun k =>
    if hk : k ∈ A then
      if hk0 : k ≠ 0 then Classical.choose (hex k hk hk0) else ∅
    else ∅
  have hT (k : ℤ) (hk : k ∈ A) (hk0 : k ≠ 0) :
      μ (integerLevelSet θ k ∆ relativeIntervalUnion (T k)) < ENNReal.ofReal δ := by
    simpa [T, hk, hk0] using Classical.choose_spec (hex k hk hk0)
  refine ⟨T, lt_of_le_of_lt
    (integral_abs_sub_intervalStep_le μ θ hθmeas A hθA T) ?_⟩
  have hsum :
      (∑ k ∈ A, |(k : ℝ)| * μ.real
          (integerLevelSet θ k ∆ relativeIntervalUnion (T k))) ≤
        ∑ k ∈ A, |(k : ℝ)| * δ := by
    apply Finset.sum_le_sum
    intro k hk
    by_cases hk0 : k = 0
    · subst k
      simp
    · apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
      exact le_of_lt (ENNReal.toReal_lt_of_lt_ofReal (hT k hk hk0))
  calc
    (∑ k ∈ A, |(k : ℝ)| * μ.real
        (integerLevelSet θ k ∆ relativeIntervalUnion (T k)))
        ≤ ∑ k ∈ A, |(k : ℝ)| * δ := hsum
    _ = C * δ := by simp [C, Finset.sum_mul]
    _ < (C + 1) * δ := by nlinarith
    _ = ε := by
      dsimp [δ]
      field_simp

/-- Integrable integer multiplicities supported on `[0, 1]` admit the same
interval-step approximation even when their range is unbounded. -/
theorem exists_intervalStep_integral_abs_sub_lt_of_integrable
    (μ : Measure ℝ) [IsFiniteMeasure μ] (θ : ℝ → ℤ) (hθ : Measurable θ)
    (hInt : Integrable (fun x => (θ x : ℝ)) μ)
    (hSupp : ∀ x, θ x ≠ 0 → x ∈ Icc (0 : ℝ) 1) {ε : ℝ} (hε : 0 < ε) :
    ∃ (A : Finset ℤ) (T : ℤ → Finset (ℝ × ℝ)),
      (∫ x, |(θ x : ℝ) - intervalStep A T x| ∂μ) < ε := by
  let A (n : ℕ) := Finset.Icc (-(n : ℤ)) (n : ℤ)
  let θn (n : ℕ) (x : ℝ) : ℤ := if θ x ∈ A n then θ x else 0
  have hA (n : ℕ) (x : ℝ) : θn n x ∈ A n := by
    by_cases hx : θ x ∈ A n
    · simpa only [θn, ite_eq_left hx] using hx
    · rw [show θn n x = 0 from ite_eq_right hx]
      simp only [A, Finset.mem_Icc]
      omega
  have hθn (n : ℕ) : Measurable (θn n) :=
    hθ.ite ((A n).finite_toSet.measurableSet.preimage hθ) measurable_const
  have hCast (n : ℕ) : Measurable (fun x => (θn n x : ℝ)) :=
    (measurable_of_countable (fun k : ℤ => (k : ℝ))).comp (hθn n)
  have hDom (n : ℕ) (x : ℝ) : |(θ x : ℝ) - (θn n x : ℝ)| ≤ |(θ x : ℝ)| := by
    by_cases hx : θ x ∈ A n <;> simp [θn, hx]
  have hTruncInt (n : ℕ) : Integrable (fun x => (θn n x : ℝ)) μ := by
    refine hInt.mono (hCast n).aestronglyMeasurable (Eventually.of_forall fun x => ?_)
    by_cases hx : θ x ∈ A n <;> simp [θn, hx]
  have hLim : Tendsto (fun n => ∫ x, |(θ x : ℝ) - (θn n x : ℝ)| ∂μ) atTop (𝓝 0) := by
    rw [← integral_zero ℝ]
    apply tendsto_integral_of_dominated_convergence (fun x => |(θ x : ℝ)|)
    · intro n
      exact (hInt.sub (hTruncInt n)).abs.aestronglyMeasurable
    · exact hInt.abs
    · intro n
      exact Eventually.of_forall fun x => by simpa only [Real.norm_eq_abs, abs_abs] using hDom n x
    · filter_upwards [] with x
      apply tendsto_const_nhds.congr'
      filter_upwards [eventually_ge_atTop (max (θ x).toNat (-θ x).toNat)] with n hn
      have hp := (le_max_left (θ x).toNat (-θ x).toNat).trans hn
      have hm := (le_max_right (θ x).toNat (-θ x).toNat).trans hn
      have hx : θ x ∈ A n := by
        simp only [A, Finset.mem_Icc]
        omega
      simp [θn, hx]
  obtain ⟨n, hn⟩ := (hLim.eventually_lt_const (half_pos hε)).exists
  have hθnSupp (x : ℝ) (hx : θn n x ≠ 0) : x ∈ Icc (0 : ℝ) 1 := by
    apply hSupp x
    intro hz
    simp [θn, hz] at hx
  obtain ⟨T, hT⟩ := exists_intervalStep_integral_abs_sub_lt μ (θn n) (hθn n)
    (A n) (hA n) hθnSupp (half_pos hε)
  refine ⟨A n, T, ?_⟩
  have hStep := integrable_intervalStep μ (A n) T
  have hErr₁ := (hInt.sub (hTruncInt n)).abs
  have hErr₂ := ((hTruncInt n).sub hStep).abs
  calc
    (∫ x, |(θ x : ℝ) - intervalStep (A n) T x| ∂μ)
        ≤ ∫ x, (|(θ x : ℝ) - (θn n x : ℝ)| + |(θn n x : ℝ) - intervalStep (A n) T x|) ∂μ :=
      integral_mono (hInt.sub hStep).abs (hErr₁.add hErr₂) (fun x => abs_sub_le _ _ _)
    _ = (∫ x, |(θ x : ℝ) - (θn n x : ℝ)| ∂μ) +
        ∫ x, |(θn n x : ℝ) - intervalStep (A n) T x| ∂μ := integral_add hErr₁ hErr₂
    _ < ε := by linarith only [hn, hT]

end MinMax
