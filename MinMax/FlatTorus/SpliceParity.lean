import MinMax.FlatTorus.DensitySplice
import MinMax.VolumeSpectrum.IntegralDensityParity

/-!
# Differences and parity of spliced densities
-/

namespace MinMax.FlatTorus

open Filter MeasureTheory Set

variable {X : Type*} [MeasurableSpace X] {μ : Measure X}

theorem coeFn_densitySplice_ite (S : Set X) (hS : MeasurableSet S) (u v : Lp ℝ 1 μ)
    [DecidablePred (· ∈ S)] :
    densitySplice S hS u v =ᵐ[μ] fun x => if x ∈ S then v x else u x := by
  filter_upwards [coeFn_densitySplice S hS u v] with x hx
  by_cases h : x ∈ S
  · rw [hx, Pi.add_apply, ite_eq_left h, indicator_of_mem h,
      indicator_of_notMem (show x ∉ Sᶜ from fun hc => hc h), zero_add]
  · rw [hx, Pi.add_apply, ite_eq_right h, indicator_of_notMem h, indicator_of_mem (show x ∈ Sᶜ from h), add_zero]

/-- Splicing with zero is restriction to the chosen set. -/
theorem ae_densitySplice_zero_eq_indicator (S : Set X) (hS : MeasurableSet S) (v : Lp ℝ 1 μ) :
    densitySplice S hS 0 v =ᵐ[μ] S.indicator v := by
  filter_upwards [coeFn_densitySplice S hS 0 v, Lp.coeFn_zero (E := ℝ) (p := 1) (μ := μ)]
    with x hx hZero
  change (0 : Lp ℝ 1 μ) x = (0 : ℝ) at hZero
  rw [hx, Pi.add_apply]
  by_cases h : x ∈ S
  · rw [indicator_of_notMem (show x ∉ Sᶜ from fun hx => hx h), zero_add]
  · rw [indicator_of_mem (show x ∈ Sᶜ from h), hZero, zero_add]

@[simp] theorem densitySplice_empty (u v : Lp ℝ 1 μ) (h : MeasurableSet (∅ : Set X)) :
    densitySplice ∅ h u v = u := by
  classical
  apply Lp.ext
  filter_upwards [coeFn_densitySplice_ite ∅ h u v] with x hx
  simpa using hx

@[simp] theorem densitySplice_univ (u v : Lp ℝ 1 μ) (h : MeasurableSet (univ : Set X)) :
    densitySplice univ h u v = v := by
  classical
  apply Lp.ext
  filter_upwards [coeFn_densitySplice_ite univ h u v] with x hx
  simpa using hx

/-- Equal cut regions give equal splices. -/
theorem densitySplice_congr_set {S T : Set X} (h : S = T) (hS : MeasurableSet S)
    (hT : MeasurableSet T) (u v : Lp ℝ 1 μ) :
    densitySplice S hS u v = densitySplice T hT u v := by
  cases h
  rfl

theorem densitySplice_compl (S : Set X) (hS : MeasurableSet S) (u v : Lp ℝ 1 μ) :
    densitySplice Sᶜ hS.compl u v = densitySplice S hS v u := by
  classical
  apply Lp.ext
  filter_upwards [coeFn_densitySplice_ite Sᶜ hS.compl u v, coeFn_densitySplice_ite S hS v u]
    with x hx hx'
  by_cases h : x ∈ S <;> simp [hx, hx', h]

/-- Each splice stays within the original mismatch distance of the first density. -/
theorem norm_densitySplice_sub_left_le (S : Set X) (hS : MeasurableSet S) (u v : Lp ℝ 1 μ) :
    ‖densitySplice S hS u v - u‖ ≤ ‖v - u‖ := by
  classical
  apply Lp.norm_le_norm_of_ae_le
  filter_upwards [Lp.coeFn_sub (densitySplice S hS u v) u, coeFn_densitySplice_ite S hS u v,
    Lp.coeFn_sub v u] with x hx hSp hDiff
  rw [hx, hDiff, Pi.sub_apply, Pi.sub_apply, hSp]
  by_cases h : x ∈ S <;> simp [h]

/-- Subtraction commutes with splicing along the same cut. -/
theorem densitySplice_sub_densitySplice (S : Set X) (hS : MeasurableSet S)
    (a b c d : Lp ℝ 1 μ) :
    densitySplice S hS a b - densitySplice S hS c d =
      densitySplice S hS (a - c) (b - d) := by
  classical
  apply Lp.ext
  filter_upwards [Lp.coeFn_sub (densitySplice S hS a b) (densitySplice S hS c d),
    coeFn_densitySplice_ite S hS a b, coeFn_densitySplice_ite S hS c d,
    coeFn_densitySplice_ite S hS (a - c) (b - d), Lp.coeFn_sub a c, Lp.coeFn_sub b d]
    with x hOut hLeft hRight hIn hAC hBD
  rw [hOut, Pi.sub_apply, hLeft, hRight, hIn, hAC, hBD]
  by_cases h : x ∈ S <;> simp only [h, ite_true, ite_false, Pi.sub_apply]

/-- Enlarging a cut region by a disjoint cell changes the density by
the original difference restricted to the new cell. -/
theorem densitySplice_union_sub_of_disjoint (S T : Set X) (hS : MeasurableSet S)
    (hT : MeasurableSet T) (hDisj : Disjoint S T) (u v : Lp ℝ 1 μ) :
    densitySplice (S ∪ T) (hS.union hT) u v - densitySplice S hS u v =
      densitySplice T hT 0 (v - u) := by
  classical
  let a := densitySplice (S ∪ T) (hS.union hT) u v
  let b := densitySplice S hS u v
  apply Lp.ext
  filter_upwards [Lp.coeFn_sub a b, coeFn_densitySplice_ite (S ∪ T) (hS.union hT) u v,
    coeFn_densitySplice_ite S hS u v, coeFn_densitySplice_ite T hT (0 : Lp ℝ 1 μ) (v - u),
    Lp.coeFn_zero (E := ℝ) (p := 1) (μ := μ), Lp.coeFn_sub v u] with x hSub ha hb hT' h0 hDiff
  change (a - b) x = _
  rw [hSub, Pi.sub_apply, show a x = _ from ha, show b x = _ from hb, hT']
  by_cases hx : x ∈ T
  · have hxS : x ∉ S := fun hxs => disjoint_left.mp hDisj hxs hx
    have hUnion : x ∈ S ∪ T := Or.inr hx
    rw [ite_eq_left hUnion, ite_eq_right hxS, ite_eq_left hx, hDiff, Pi.sub_apply]
  · rw [ite_eq_right hx, h0, Pi.zero_apply]
    by_cases hxS : x ∈ S
    · simp [hxS]
    · simp [hxS, hx]

/-- Taking parity commutes with cutting and splicing. -/
theorem densityParity_densitySplice (S : Set X) (hS : MeasurableSet S) (u v : Lp ℝ 1 μ) :
    densityParity (densitySplice S hS u v) = densitySplice S hS (densityParity u) (densityParity v) := by
  classical
  apply Lp.ext
  filter_upwards [coeFn_densityParity (densitySplice S hS u v), coeFn_densitySplice_ite S hS u v,
    coeFn_densitySplice_ite S hS (densityParity u) (densityParity v), coeFn_densityParity u,
    coeFn_densityParity v] with x hp hx hy hu hv
  rw [hp, hx, hy, hu, hv]
  by_cases h : x ∈ S <;> simp [h]

/-- For two indicators their mod-two difference is the absolute difference. -/
theorem ae_densityParity_sub_eq_abs_sub (u v : Lp ℝ 1 μ)
    (hu : ∀ᵐ x ∂μ, u x = 0 ∨ u x = 1) (hv : ∀ᵐ x ∂μ, v x = 0 ∨ v x = 1) :
    ∀ᵐ x ∂μ, densityParity (v - u) x = |v x - u x| := by
  filter_upwards [coeFn_densityParity (v - u), Lp.coeFn_sub v u, hu, hv] with x hp hd hU hV
  rw [hp, hd, Pi.sub_apply]
  have hOne : densityParityValue 1 = 1 := by simpa using densityParityValue_intCast 1
  have hNegOne : densityParityValue (-1) = 1 := by simpa using densityParityValue_intCast (-1)
  rcases hU with h | h <;> rcases hV with h' | h' <;> norm_num [h, h', hOne, hNegOne]

end MinMax.FlatTorus
