import Mathlib.Analysis.Normed.Group.Uniform
import Mathlib.MeasureTheory.Function.LpSpace.Indicator
import Mathlib.Topology.MetricSpace.HausdorffDistance

/-!
# Parity of integrable integer densities

Distance to the even integers extends parity to a 1-Lipschitz real
function. It induces a 1-Lipschitz parity map on the integer densities
in `L¹`.
-/

namespace MinMax

open Filter MeasureTheory Metric Set

/-- On integers, distance to the even integers is zero or one and gives parity. -/
noncomputable def densityParityValue (x : ℝ) : ℝ :=
  infDist x (range fun k : ℤ => 2 * (k : ℝ))

theorem lipschitzWith_densityParityValue : LipschitzWith 1 densityParityValue :=
  lipschitz_infDist_pt _

theorem densityParityValue_intCast (n : ℤ) :
    densityParityValue (n : ℝ) = ((n % 2 : ℤ) : ℝ) := by
  rcases Int.emod_two_eq_zero_or_one n with hn | hn
  · rw [hn, Int.cast_zero]
    apply infDist_zero_of_mem
    refine ⟨n / 2, ?_⟩
    change (2 : ℝ) * ((n / 2 : ℤ) : ℝ) = (n : ℝ)
    exact_mod_cast (show (2 : ℤ) * (n / 2) = n by omega)
  · rw [hn, Int.cast_one]
    have he : (n : ℝ) = 2 * ((n / 2 : ℤ) : ℝ) + 1 := by
      exact_mod_cast (show n = 2 * (n / 2) + 1 by omega)
    unfold densityParityValue
    apply le_antisymm
    · refine (infDist_le_dist_of_mem (mem_range_self (n / 2))).trans ?_
      rw [Real.dist_eq, he, add_sub_cancel_left, abs_one]
    · apply (le_infDist (range_nonempty _)).mpr
      rintro _ ⟨k, rfl⟩
      rw [Real.dist_eq]
      have hne : 0 ≠ n - 2 * k := by omega
      rcases lt_or_gt_of_ne hne with hpos | hneg
      · apply le_abs.mpr
        exact Or.inl (by
          change (1 : ℝ) ≤ (n : ℝ) - 2 * (k : ℝ)
          exact_mod_cast (show 1 ≤ n - 2 * k by omega))
      · apply le_abs.mpr
        right
        change (1 : ℝ) ≤ -((n : ℝ) - 2 * (k : ℝ))
        have hk : (n : ℝ) - 2 * (k : ℝ) ≤ -1 := by exact_mod_cast (show n - 2 * k ≤ -1 by omega)
        linarith

@[simp] theorem densityParityValue_zero : densityParityValue 0 = 0 := by
  simpa using densityParityValue_intCast 0

@[simp] theorem densityParityValue_intCast_sub_even (n k : ℤ) :
    densityParityValue ((n : ℝ) - 2 * (k : ℝ)) = densityParityValue (n : ℝ) := by
  rw [show (n : ℝ) - 2 * (k : ℝ) = ((n - 2 * k : ℤ) : ℝ) by push_cast; rfl,
    densityParityValue_intCast, densityParityValue_intCast]
  exact congrArg (fun j : ℤ => (j : ℝ)) (by omega)

variable {X : Type*} [MeasurableSpace X] {μ : Measure X}

/-- Parity on `L¹`, obtained by pointwise application of the distance
to the even integers. -/
noncomputable def densityParity (u : Lp ℝ 1 μ) : Lp ℝ 1 μ :=
  lipschitzWith_densityParityValue.compLp densityParityValue_zero u

theorem coeFn_densityParity (u : Lp ℝ 1 μ) :
    densityParity u =ᵐ[μ] fun x => densityParityValue (u x) :=
  lipschitzWith_densityParityValue.coeFn_compLp densityParityValue_zero u

theorem lipschitzWith_densityParity : LipschitzWith 1 (densityParity : Lp ℝ 1 μ → Lp ℝ 1 μ) :=
  lipschitzWith_densityParityValue.lipschitzWith_compLp densityParityValue_zero

@[simp] theorem densityParity_zero : densityParity (0 : Lp ℝ 1 μ) = 0 := by
  apply Lp.ext
  filter_upwards [coeFn_densityParity (0 : Lp ℝ 1 μ), Lp.coeFn_zero ℝ 1 μ] with x hp hz
  calc
    densityParity (0 : Lp ℝ 1 μ) x = densityParityValue ((0 : Lp ℝ 1 μ) x) := hp
    _ = (0 : Lp ℝ 1 μ) x := by rw [hz, Pi.zero_apply, densityParityValue_zero]

theorem norm_densityParity_le (u : Lp ℝ 1 μ) : ‖densityParity u‖ ≤ ‖u‖ := by
  simpa using lipschitzWith_densityParity.dist_le_mul u 0

theorem ae_integerDensity_add {u v : Lp ℝ 1 μ}
    (hu : ∀ᵐ x ∂μ, ∃ k : ℤ, u x = k) (hv : ∀ᵐ x ∂μ, ∃ k : ℤ, v x = k) :
    ∀ᵐ x ∂μ, ∃ k : ℤ, (u + v) x = k := by
  filter_upwards [Lp.coeFn_add u v, hu, hv] with x h ⟨i, hi⟩ ⟨j, hj⟩
  exact ⟨i + j, by rw [h, Pi.add_apply, hi, hj, Int.cast_add]⟩

theorem ae_integerDensity_sub {u v : Lp ℝ 1 μ}
    (hu : ∀ᵐ x ∂μ, ∃ k : ℤ, u x = k) (hv : ∀ᵐ x ∂μ, ∃ k : ℤ, v x = k) :
    ∀ᵐ x ∂μ, ∃ k : ℤ, (u - v) x = k := by
  filter_upwards [Lp.coeFn_sub u v, hu, hv] with x h ⟨i, hi⟩ ⟨j, hj⟩
  exact ⟨i - j, by rw [h, Pi.sub_apply, hi, hj, Int.cast_sub]⟩

theorem ae_integerDensity_neg {u : Lp ℝ 1 μ}
    (hu : ∀ᵐ x ∂μ, ∃ k : ℤ, u x = k) :
    ∀ᵐ x ∂μ, ∃ k : ℤ, (-u) x = k := by
  filter_upwards [Lp.coeFn_neg u, hu] with x h ⟨k, hk⟩
  exact ⟨-k, by rw [h, Pi.neg_apply, hk, Int.cast_neg]⟩

theorem densityParity_neg (u : Lp ℝ 1 μ) (hu : ∀ᵐ x ∂μ, ∃ k : ℤ, u x = k) :
    densityParity (-u) = densityParity u := by
  apply Lp.ext
  filter_upwards [coeFn_densityParity (-u), coeFn_densityParity u, Lp.coeFn_neg u, hu]
    with x hn hp he ⟨k, hk⟩
  rw [hn, hp, he, Pi.neg_apply, hk, ← Int.cast_neg,
    densityParityValue_intCast, densityParityValue_intCast]
  exact congrArg (fun z : ℤ => (z : ℝ)) (by omega)

theorem ae_densityParity_eq_zero_or_one (u : Lp ℝ 1 μ)
    (hu : ∀ᵐ x ∂μ, ∃ k : ℤ, u x = k) :
    ∀ᵐ x ∂μ, densityParity u x = 0 ∨ densityParity u x = 1 := by
  filter_upwards [coeFn_densityParity u, hu] with x hx ⟨k, hk⟩
  rw [hx, hk, densityParityValue_intCast]
  rcases Int.emod_two_eq_zero_or_one k with he | he <;> simp [he]

/-- An integer density is its binary parity plus twice an integer density. -/
theorem exists_integralDensity_parity_decomposition (u : Lp ℝ 1 μ)
    (hu : ∀ᵐ x ∂μ, ∃ k : ℤ, u x = k) :
    ∃ v : Lp ℝ 1 μ, (∀ᵐ x ∂μ, ∃ k : ℤ, v x = k) ∧
      u = densityParity u + (2 : ℝ) • v := by
  let w := u - densityParity u
  let v := (1 / 2 : ℝ) • w
  refine ⟨v, ?_, ?_⟩
  · filter_upwards [hu, coeFn_densityParity u, Lp.coeFn_sub u (densityParity u), Lp.coeFn_smul (1 / 2 : ℝ) w]
      with x ⟨k, hk⟩ hp hw hv
    refine ⟨k / 2, ?_⟩
    rw [hv, Pi.smul_apply, smul_eq_mul, show w x = u x - densityParity u x from hw,
      hk, hp, hk, densityParityValue_intCast]
    have he : (k : ℝ) - ((k % 2 : ℤ) : ℝ) = 2 * ((k / 2 : ℤ) : ℝ) := by
      exact_mod_cast (show k - k % 2 = 2 * (k / 2) by omega)
    rw [he]
    ring
  · change u = densityParity u + (2 : ℝ) • ((1 / 2 : ℝ) • (u - densityParity u))
    rw [smul_smul, show (2 : ℝ) * (1 / 2) = 1 by norm_num, one_smul]
    abel

/-- Subtracting twice an integral density preserves parity and integrality. -/
theorem densityParity_sub_two_smul (u v : Lp ℝ 1 μ)
    (hu : ∀ᵐ x ∂μ, ∃ k : ℤ, u x = k) (hv : ∀ᵐ x ∂μ, ∃ k : ℤ, v x = k) :
    let w := u - (2 : ℝ) • v
    (∀ᵐ x ∂μ, ∃ k : ℤ, w x = k) ∧ densityParity w = densityParity u := by
  let w := u - (2 : ℝ) • v
  have he : ∀ᵐ x ∂μ, ∃ m n : ℤ, u x = m ∧ w x = ((m - 2 * n : ℤ) : ℝ) := by
    filter_upwards [Lp.coeFn_sub u ((2 : ℝ) • v), Lp.coeFn_smul (2 : ℝ) v, hu, hv] with
      x hsub hsmul ⟨m, hm⟩ ⟨n, hn⟩
    refine ⟨m, n, hm, ?_⟩
    have hs : w x = u x - 2 * v x := by
      rw [show w x = (u - (2 : ℝ) • v) x from rfl, hsub, Pi.sub_apply, hsmul, Pi.smul_apply, smul_eq_mul]
    rw [hs, hm, hn]
    push_cast
    rfl
  refine ⟨he.mono fun _ ⟨m, n, _, h⟩ => ⟨m - 2 * n, h⟩, ?_⟩
  apply Lp.ext
  filter_upwards [coeFn_densityParity w, coeFn_densityParity u, he] with x hw hx ⟨m, n, hm, hn⟩
  rw [hw, hx, hn, hm, Int.cast_sub, Int.cast_mul, Int.cast_ofNat, densityParityValue_intCast_sub_even]

theorem densityParity_sub_even [IsFiniteMeasure μ] (u : Lp ℝ 1 μ)
    (hu : ∀ᵐ x ∂μ, ∃ k : ℤ, u x = k) (k : ℤ) :
    densityParity (u - Lp.const 1 μ (2 * (k : ℝ))) = densityParity u := by
  let c := Lp.const 1 μ (2 * (k : ℝ))
  apply Lp.ext
  filter_upwards [coeFn_densityParity (u - c), coeFn_densityParity u,
    Lp.coeFn_sub u c, Lp.coeFn_const (p := 1) (μ := μ) (2 * (k : ℝ)), hu]
    with x h₁ h₂ h₃ h₄ ⟨n, hn⟩
  rw [h₁, h₂, h₃, Pi.sub_apply]
  change c x = 2 * (k : ℝ) at h₄
  rw [h₄, hn, densityParityValue_intCast_sub_even]

/-- The parity of a sum of integer densities depends only on the two parities. -/
theorem densityParity_add_parities (u v : Lp ℝ 1 μ)
    (hu : ∀ᵐ x ∂μ, ∃ k : ℤ, u x = k) (hv : ∀ᵐ x ∂μ, ∃ k : ℤ, v x = k) :
    densityParity (densityParity u + densityParity v) = densityParity (u + v) := by
  obtain ⟨a, ha, hU⟩ := exists_integralDensity_parity_decomposition u hu
  obtain ⟨b, hb, hV⟩ := exists_integralDensity_parity_decomposition v hv
  have hShift : u + v - (2 : ℝ) • (a + b) = densityParity u + densityParity v := by
    conv_lhs => rw [hU, hV, smul_add]
    abel
  rw [← hShift]
  exact (densityParity_sub_two_smul _ _ (ae_integerDensity_add hu hv) (ae_integerDensity_add ha hb)).2

end MinMax
