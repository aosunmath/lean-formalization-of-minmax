import MinMax.FlatTorus.TorusFlatAreaIntegerCoarea

/-! # Exact mismatch costs for finitely many binary thresholds -/

namespace MinMax.FlatTorus

open Filter MeasureTheory Set

private theorem sum_thresholdIndicator_nat (N m : ℕ) (hm : m ≤ N) :
    (∑ j ∈ Finset.range N, thresholdIndicator (m : ℝ) (j : ℤ)) = (m : ℝ) := by
  have hS : Finset.range m ⊆ Finset.range N := Finset.range_mono hm
  calc
    _ = ∑ j ∈ Finset.range m, thresholdIndicator (m : ℝ) (j : ℤ) := by
      symm
      apply Finset.sum_subset hS
      intro j _ hj
      have hN : ¬ (j : ℝ) < (m : ℝ) := by exact_mod_cast fun hj' => hj (Finset.mem_range.mpr hj')
      simp [thresholdIndicator, hN]
    _ = ∑ _j ∈ Finset.range m, (1 : ℝ) := by
      apply Finset.sum_congr rfl
      intro j hj
      have h : (j : ℝ) < (m : ℝ) := by exact_mod_cast Finset.mem_range.mp hj
      simp [thresholdIndicator, h]
    _ = _ := by simp

private theorem sum_abs_sub_thresholdIndicator (N m : ℕ) (hm : m ≤ N) {c : ℝ} (hc : c = 0 ∨ c = 1) :
    (∑ j ∈ Finset.range N, |c - thresholdIndicator (m : ℝ) (j : ℤ)|) = |(N : ℝ) * c - (m : ℝ)| := by
  have hSum := sum_thresholdIndicator_nat N m hm
  have hI (j : ℕ) : thresholdIndicator (m : ℝ) (j : ℤ) ∈ Icc (0 : ℝ) 1 := by
    unfold thresholdIndicator
    split <;> norm_num
  rcases hc with rfl | rfl
  · simp only [zero_sub, abs_neg, mul_zero, abs_of_nonneg (Nat.cast_nonneg m : (0 : ℝ) ≤ (m : ℝ))]
    simpa only [abs_of_nonneg (hI _).1] using hSum
  · have hM : (0 : ℝ) ≤ (N : ℝ) - (m : ℝ) := sub_nonneg.mpr (by exact_mod_cast hm)
    simp_rw [abs_of_nonneg (sub_nonneg.mpr (hI _).2)]
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
      hSum, mul_one, abs_of_nonneg hM]

variable {basis : LatticeBasis}

/-- The sum of `L¹` mismatch costs of integer thresholds against a binary
target equals the mismatch cost against the scaled target before thresholding. -/
theorem sum_norm_sub_torusAreaThresholdFilling_eq (f : IndicatorFilling (latticeArea basis))
    (u : Lp ℝ 1 (latticeArea basis)) (N : ℕ)
    (hu : ∀ᵐ q ∂latticeArea basis, ∃ m : ℕ, m ≤ N ∧ u q = (m : ℝ)) :
    (∑ j ∈ Finset.range N, ‖f.val - (torusAreaThresholdFilling u (j : ℤ)).val‖) =
      ‖(N : ℝ) • f.val - u‖ := by
  let v (j : ℕ) := (torusAreaThresholdFilling u (j : ℤ)).val
  let w := (N : ℝ) • f.val
  change (∑ j ∈ Finset.range N, ‖f.val - v j‖) = ‖w - u‖
  simp_rw [L1.norm_eq_integral_norm]
  rw [← integral_finsetSum (Finset.range N) (fun j _ => (L1.integrable_coeFn (f.val - v j)).norm)]
  apply integral_congr_ae
  have hV : ∀ᵐ q ∂latticeArea basis, ∀ j : ℕ, v j q = thresholdIndicator (u q) (j : ℤ) :=
    ae_all_iff.mpr fun j => coeFn_torusAreaThresholdFilling u (j : ℤ)
  have hS : ∀ᵐ q ∂latticeArea basis, ∀ j : ℕ, (f.val - v j) q = f.val q - v j q :=
    ae_all_iff.mpr fun j => Lp.coeFn_sub f.val (v j)
  filter_upwards [hV, hS, Lp.coeFn_smul (N : ℝ) f.val, Lp.coeFn_sub w u, hu, f.property]
    with q hV hS hW hD ⟨m, hm, hU⟩ hf
  change (∑ j ∈ Finset.range N, ‖(f.val - v j) q‖) = ‖(w - u) q‖
  change w q = (N : ℝ) * f.val q at hW
  change (w - u) q = w q - u q at hD
  rw [hD, hW, hU]
  simp_rw [hS, hV, hU, Real.norm_eq_abs]
  exact sum_abs_sub_thresholdIndicator N m hm hf

end MinMax.FlatTorus
