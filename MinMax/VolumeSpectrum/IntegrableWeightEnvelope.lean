import Mathlib.MeasureTheory.Function.LpSpace.InfiniteSum
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# One integrable weight for a rapidly convergent subsequence

An integrable envelope lets a single family of spatial cuts control
an entire subsequence of small mismatches.
-/

namespace MinMax

open Filter MeasureTheory Set Topology
open scoped ENNReal

set_option maxHeartbeats 900000 in
/-- If nonnegative weights tend to zero in integral, some subsequence
is dominated by a geometrically decreasing multiple of one integrable
weight with arbitrarily small integral. -/
theorem exists_integrable_weight_envelope_subsequence
    {X : Type*} [MeasurableSpace X] {μ : Measure X} (w : ℕ → X → ℝ)
    (hw : ∀ i, Integrable (w i) μ) (hw₀ : ∀ i x, 0 ≤ w i x)
    (hLim : Tendsto (fun i => ∫ x, w i x ∂μ) atTop (𝓝 0)) {B : ℝ} (hB : 0 < B) :
    ∃ (k : ℕ → ℕ) (W : X → ℝ), StrictMono k ∧ Integrable W μ ∧
      (∀ x, 0 ≤ W x) ∧ (∫ x, W x ∂μ) < B ∧
      ∀ n, ∀ᵐ x ∂μ, w (k n) x ≤ ((1 / 2 : ℝ) ^ n) * W x := by
  classical
  have hChoose (n : ℕ) : ∃ N : ℕ, ∀ i ≥ N,
      (∫ x, w i x ∂μ) < (B / 4) * ((1 / 4 : ℝ) ^ n) :=
    eventually_atTop.mp (hLim.eventually (Iio_mem_nhds (by positivity)))
  choose N hN using hChoose
  let k : ℕ → ℕ := Nat.rec (N 0) (fun n p => max (p + 1) (N (n + 1)))
  have hk : StrictMono k :=
    strictMono_nat_of_lt_succ fun n => Nat.lt_of_succ_le (le_max_left _ _)
  have hNk (n : ℕ) : N n ≤ k n := by
    cases n with
    | zero => exact le_rfl
    | succ n => exact le_max_right _ _
  let v (n : ℕ) (x : X) := (2 : ℝ) ^ n * w (k n) x
  have hv (n : ℕ) : Integrable (v n) μ := (hw (k n)).const_mul _
  let F (n : ℕ) := (hv n).toL1 (v n)
  have hF (n : ℕ) : (⇑(F n) : X → ℝ) =ᵐ[μ] v n := (hv n).coeFn_toL1
  have hNorm (n : ℕ) : ‖F n‖ ≤ (B / 4) * ((1 / 2 : ℝ) ^ n) := by
    rw [L1.norm_eq_integral_norm, integral_congr_ae ((hF n).mono fun x hx => by
      rw [hx, Real.norm_of_nonneg (mul_nonneg (by positivity) (hw₀ _ _))])]
    change (∫ x, (2 : ℝ) ^ n * w (k n) x ∂μ) ≤ _
    rw [integral_const_mul]
    calc
      _ ≤ (2 : ℝ) ^ n * ((B / 4) * ((1 / 4 : ℝ) ^ n)) :=
        mul_le_mul_of_nonneg_left (hN n (k n) (hNk n)).le (by positivity)
      _ = (B / 4) * ((1 / 2 : ℝ) ^ n) := by
        rw [mul_left_comm, ← mul_pow]
        norm_num
  have hGeometric : Summable (fun n : ℕ => (B / 4) * ((1 / 2 : ℝ) ^ n)) :=
    (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _
  have hSum : Summable (fun n => ‖F n‖) := Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hNorm hGeometric
  let H := ∑' n, F n
  have hPointwise := Lp.hasSum_coeFn_tsum (tsum_enorm_ne_top_iff_summable_norm.mpr hSum)
  let W (x : X) := ‖H x‖
  refine ⟨k, W, hk, (L1.integrable_coeFn H).norm, fun _ => norm_nonneg _, ?_, fun n => ?_⟩
  · rw [show (∫ x, W x ∂μ) = ‖H‖ from (L1.norm_eq_integral_norm H).symm]
    calc
      ‖H‖ ≤ ∑' n, ‖F n‖ := norm_tsum_le_tsum_norm hSum
      _ ≤ ∑' n : ℕ, (B / 4) * ((1 / 2 : ℝ) ^ n) := hSum.tsum_le_tsum hNorm hGeometric
      _ = B / 2 := by rw [tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]; ring
      _ < B := half_lt_self hB
  · filter_upwards [hPointwise, ae_all_iff.mpr hF] with x hx hvx
    have hNonneg (n : ℕ) : 0 ≤ F n x := by
      rw [hvx n]
      exact mul_nonneg (by positivity) (hw₀ _ _)
    have hSingle : F n x ≤ H x := by
      rw [← hx.tsum_eq]
      exact hx.summable.le_tsum n (fun k _ => hNonneg k)
    have hBound : (2 : ℝ) ^ n * w (k n) x ≤ W x := by
      change v n x ≤ ‖H x‖
      rw [← hvx n]
      exact hSingle.trans (le_abs_self _)
    calc
      w (k n) x = ((1 / 2 : ℝ) ^ n) * ((2 : ℝ) ^ n * w (k n) x) := by
        rw [← mul_assoc, ← mul_pow]
        norm_num
      _ ≤ ((1 / 2 : ℝ) ^ n) * W x := mul_le_mul_of_nonneg_left hBound (by positivity)

end MinMax
