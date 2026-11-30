import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.WithDensity

/-!
# Averaging the mass of thin strips

Averaging the mass of a moving interval of length (r) gives at most
(r) times the total mass. Fatou's lemma chooses a single cut with
bounded normalized errors along arbitrarily late members of a sequence.
-/

namespace MinMax.FlatTorus

open Filter MeasureTheory Set
open scoped ENNReal

private noncomputable def stripIndicator (r t x : ℝ) : ℝ≥0∞ :=
  (Icc t (t + r)).indicator (fun _ => 1) x

private theorem measurable_stripIndicator (r : ℝ) :
    Measurable (Function.uncurry (stripIndicator r)) := by
  let A := {p : ℝ × ℝ | p.1 ≤ p.2 ∧ p.2 ≤ p.1 + r}
  have hA : MeasurableSet A :=
    (measurableSet_le measurable_fst measurable_snd).inter
      (measurableSet_le measurable_snd (measurable_fst.add_const r))
  have hEq : Function.uncurry (stripIndicator r) = A.indicator (fun _ => 1) := by
    funext p
    rfl
  rw [hEq]
  exact measurable_const.indicator hA

private theorem lintegral_stripIndicator (ν : Measure ℝ) (r t : ℝ) :
    (∫⁻ x, stripIndicator r t x ∂ν) = ν (Icc t (t + r)) := by
  change (∫⁻ x, (Icc t (t + r)).indicator (fun _ => (1 : ℝ≥0∞)) x ∂ν) = _
  rw [lintegral_indicator measurableSet_Icc, lintegral_const, one_mul,
    Measure.restrict_apply_univ]

theorem measurable_measure_movingIcc (ν : Measure ℝ) [SFinite ν] (r : ℝ) :
    Measurable (fun t : ℝ => ν (Icc t (t + r))) := by
  simp_rw [← lintegral_stripIndicator ν r]
  exact (measurable_stripIndicator r).lintegral_prod_right

/-- The integrated mass of a moving strip is bounded by its thickness
times the total mass. The parameter interval may be restricted arbitrarily. -/
theorem lintegral_measure_movingIcc_le (ν : Measure ℝ) [SFinite ν] (r : ℝ) (A : Set ℝ) :
    (∫⁻ t in A, ν (Icc t (t + r))) ≤ ENNReal.ofReal r * ν univ := by
  simp_rw [← lintegral_stripIndicator ν r]
  rw [lintegral_lintegral_swap (measurable_stripIndicator r).aemeasurable]
  refine (lintegral_mono fun x => ?_).trans_eq (lintegral_const _)
  have hEq : (fun t => stripIndicator r t x) = (Icc (x - r) x).indicator (fun _ => 1) := by
    funext t
    have ht : x ∈ Icc t (t + r) ↔ t ∈ Icc (x - r) x := by
      simp only [mem_Icc]
      constructor <;> rintro ⟨h₁, h₂⟩ <;> constructor <;> linarith
    by_cases h : t ∈ Icc (x - r) x <;> simp [stripIndicator, ht, h]
  rw [hEq, lintegral_indicator measurableSet_Icc, lintegral_const, one_mul, Measure.restrict_apply_univ]
  calc
    volume.restrict A (Icc (x - r) x) ≤ volume (Icc (x - r) x) :=
      Measure.restrict_le_self _
    _ = ENNReal.ofReal r := by rw [Real.volume_Icc]; congr 1; ring

theorem lintegral_normalized_measure_movingIcc_le (ν : Measure ℝ) [SFinite ν]
    {r : ℝ} (hr : 0 < r) (A : Set ℝ) :
    (∫⁻ t in A, (ENNReal.ofReal r)⁻¹ * ν (Icc t (t + r))) ≤ ν univ := by
  rw [lintegral_const_mul _ (measurable_measure_movingIcc ν r)]
  have hLe := lintegral_measure_movingIcc_le ν r A
  refine le_trans (b := (ENNReal.ofReal r)⁻¹ * (ENNReal.ofReal r * ν univ)) (by gcongr) ?_
  apply Eq.le
  exact ENNReal.inv_mul_cancel_left (ENNReal.ofReal_ne_zero_iff.mpr hr) ENNReal.ofReal_ne_top

/-- One cut outside a prescribed null set has normalized strip mass below
the given threshold for arbitrarily late terms of the thickness sequence. -/
theorem exists_cut_frequently_normalized_measure_movingIcc_lt
    (ν : Measure ℝ) [SFinite ν] {a b : ℝ}
    (r : ℕ → ℝ) (hr : ∀ n, 0 < r n) {N : Set ℝ} (hN : volume N = 0)
    {B : ℝ≥0∞} (hB : ν univ < B * ENNReal.ofReal (b - a)) :
    ∃ t ∈ Icc a b, t ∉ N ∧
      ∃ᶠ n in atTop, (ENNReal.ofReal (r n))⁻¹ * ν (Icc t (t + r n)) < B := by
  let μ := (volume : Measure ℝ).restrict (Icc a b)
  let F (n : ℕ) (t : ℝ) := (ENNReal.ofReal (r n))⁻¹ * ν (Icc t (t + r n))
  have hMeas (n : ℕ) : Measurable (F n) :=
    measurable_const.mul (measurable_measure_movingIcc ν (r n))
  have hAvg : (∫⁻ t, liminf (fun n => F n t) atTop ∂μ) ≤ ν univ :=
    (lintegral_liminf_le hMeas).trans
      (liminf_le_of_frequently_le' (.of_forall fun n =>
        lintegral_normalized_measure_movingIcc_le ν (hr n) (Icc a b)))
  by_contra! h
  have hNull : ∀ᵐ t ∂μ, t ∉ N := by
    apply ae_iff.mpr
    simp only [not_not, ofPred_mem_eq]
    exact nonpos_iff_eq_zero.mp ((Measure.restrict_le_self (s := Icc a b) N).trans_eq hN)
  have hLower : ∀ᵐ t ∂μ, B ≤ liminf (fun n => F n t) atTop := by
    filter_upwards [ae_restrict_mem measurableSet_Icc, hNull] with t ht htn
    exact le_liminf_of_le (h := h t ht htn)
  have hMass : B * ENNReal.ofReal (b - a) ≤ ∫⁻ t, liminf (fun n => F n t) atTop ∂μ := by
    have hle := lintegral_mono_ae hLower
    simpa only [lintegral_const, μ, Measure.restrict_apply_univ, Real.volume_Icc] using hle
  exact (not_le_of_gt hB) (hMass.trans hAvg)

/-- The strip estimate applies to any nonnegative integrable weight and
measurable real-valued coordinate. -/
theorem exists_cut_frequently_setIntegral_lt
    {X : Type*} [MeasurableSpace X] {μ : Measure X}
    (ξ : X → ℝ) (hξ : Measurable ξ) (w : X → ℝ) (hw : Integrable w μ)
    (hw₀ : ∀ x, 0 ≤ w x)
    {a b B : ℝ} (hB : 0 < B)
    (hMismatch : (∫ x, w x ∂μ) < B * (b - a))
    {N : Set ℝ} (hN : volume N = 0)
    (r : ℕ → ℝ) (hr : ∀ n, 0 < r n) :
    ∃ t ∈ Icc a b, t ∉ N ∧ ∃ᶠ n in atTop,
      (∫ x in ξ ⁻¹' Icc t (t + r n), w x ∂μ) < B * r n := by
  let ρ := μ.withDensity (fun x => ENNReal.ofReal (w x))
  let ν := ρ.map ξ
  have hOfReal (S : Set X) : ENNReal.ofReal (∫ x in S, w x ∂μ) = ∫⁻ x in S, ENNReal.ofReal (w x) ∂μ :=
    ofReal_integral_eq_lintegral_ofReal hw.restrict (Eventually.of_forall hw₀)
  have hρ (S : Set X) (hS : MeasurableSet S) : ρ S = ENNReal.ofReal (∫ x in S, w x ∂μ) := by
    change (μ.withDensity (fun x => ENNReal.ofReal (w x))) S = _
    rw [withDensity_apply _ hS, hOfReal]
  have hν (S : Set ℝ) (hS : MeasurableSet S) : ν S = ENNReal.ofReal (∫ x in ξ ⁻¹' S, w x ∂μ) := by
    change (ρ.map ξ) S = _
    rw [Measure.map_apply hξ hS, hρ _ (hS.preimage hξ)]
  have hνuniv : ν univ = ENNReal.ofReal (∫ x, w x ∂μ) := by rw [hν _ MeasurableSet.univ, preimage_univ, Measure.restrict_univ]
  let : IsFiniteMeasure ν := ⟨by rw [hνuniv]; exact ENNReal.ofReal_lt_top⟩
  have hMass : ν univ < ENNReal.ofReal B * ENNReal.ofReal (b - a) := by
    rw [hνuniv, ← ENNReal.ofReal_mul hB.le]
    exact (ENNReal.ofReal_lt_ofReal_iff ((integral_nonneg hw₀).trans_lt hMismatch)).mpr hMismatch
  obtain ⟨t, ht, htN, he⟩ :=
    exists_cut_frequently_normalized_measure_movingIcc_lt ν r hr hN hMass
  refine ⟨t, ht, htN, he.mono fun n hn => ?_⟩
  have hNe : ENNReal.ofReal (r n) ≠ 0 := ENNReal.ofReal_ne_zero_iff.mpr (hr n)
  have hLe : ν (Icc t (t + r n)) < ENNReal.ofReal B * ENNReal.ofReal (r n) := by
    have hh := ENNReal.mul_lt_mul_left hNe ENNReal.ofReal_ne_top hn
    rwa [mul_right_comm, ENNReal.inv_mul_cancel hNe ENNReal.ofReal_ne_top, one_mul] at hh
  rw [hν _ measurableSet_Icc, ← ENNReal.ofReal_mul hB.le] at hLe
  exact (ENNReal.ofReal_lt_ofReal_iff (mul_pos hB (hr n))).mp hLe

end MinMax.FlatTorus
