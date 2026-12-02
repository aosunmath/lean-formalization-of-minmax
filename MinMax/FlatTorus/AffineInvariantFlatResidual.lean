import MinMax.FlatTorus.AffinePolyhedralApproximation
import MinMax.FlatTorus.TorusThresholdMismatchSum

/-! # Averaging a polyhedral flat residual over a finite affine group -/

namespace MinMax.FlatTorus.AffineTorusAction

open Filter MeasureTheory Set
open scoped ENNReal

variable {G : Type*} [Group G] [Fintype G] {basis : LatticeBasis} (A : AffineTorusAction G basis)

/-- The perimeter plus binary mismatch objective has an invariant
polyhedral competitor for every polyhedral indicator residual. -/
theorem exists_invariantPolyhedralIndicator_perimeter_add_mismatch_le
    (c e : IndicatorFilling (latticeArea basis)) (hc : ∀ g : G, A.transportIndicatorFilling g c = c)
    (he : e.val ∈ torusPolyhedralDensities basis) :
    ∃ f : IndicatorFilling (latticeArea basis), f.val ∈ torusPolyhedralDensities basis ∧
      (∀ g : G, A.transportIndicatorFilling g f = f) ∧
      torusAreaDensityPerimeter f.val + ENNReal.ofReal ‖c.val - f.val‖ ≤
        torusAreaDensityPerimeter e.val + ENNReal.ofReal ‖c.val - e.val‖ := by
  classical
  let N := Fintype.card G
  have hN : 0 < N := Fintype.card_pos
  let V (g : G) := A.transportIndicatorFilling g e
  let w : torusPolyhedralDensities basis := ⟨∑ g, (V g).val, AddSubgroup.sum_mem _ fun g _ =>
    A.transportDensity_one_mem_polyhedral g he⟩
  let T (g : G) : Lp ℝ 1 (latticeArea basis) →ₗᵢ[ℝ] Lp ℝ 1 (latticeArea basis) :=
    Lp.compMeasurePreservingₗᵢ ℝ (A.smulHomeomorph g⁻¹) (A.measurePreserving_flatArea_torusMulAction g⁻¹)
  have hT (g : G) (z : Lp ℝ 1 (latticeArea basis)) : T g z = A.transportDensity g 1 z := by
    rw [transportDensity, one_smul]
    rfl
  have hWInv (g : G) : A.transportDensity g 1 w.val = w.val := by
    change A.transportDensity g 1 (∑ h, (V h).val) = ∑ h, (V h).val
    rw [← hT, map_sum]
    calc
      ∑ h, T g (V h).val = ∑ h, (V (g * h)).val := by
        apply Finset.sum_congr rfl
        intro h _
        rw [hT, ← A.transportIndicatorFilling_val, ← A.transportIndicatorFilling_mul]
      _ = _ := Equiv.sum_comp (Equiv.mulLeft g) (fun h => (V h).val)
  have hWInt := ae_integer_of_mem_torusPolyhedralDensities w.property
  have hWRange : ∀ᵐ x ∂latticeArea basis, ∃ m : ℕ, m ≤ N ∧ w.val x = (m : ℝ) := by
    have hV : ∀ᵐ x ∂latticeArea basis, ∀ g, (V g).val x = 0 ∨ (V g).val x = 1 :=
      ae_all_iff.mpr fun g => (V g).property
    filter_upwards [hWInt, hV, Lp.coeFn_finsetSum Finset.univ (fun g => (V g).val)] with x ⟨j, hj⟩ hV hSum
    change w.val x = _ at hSum
    rw [Finset.sum_apply] at hSum
    have hj₀ : 0 ≤ j := by
      have hz : (0 : ℝ) ≤ (j : ℝ) := by
        rw [← hj, hSum]
        apply Finset.sum_nonneg
        intro g _
        rcases hV g with hg | hg <;> simp [hg]
      exact_mod_cast hz
    have hjN : j ≤ (N : ℤ) := by
      have hZ : (j : ℝ) ≤ (N : ℝ) := by
        rw [← hj, hSum]
        calc
          _ ≤ ∑ _g : G, (1 : ℝ) := by
            apply Finset.sum_le_sum
            intro g _
            rcases hV g with hg | hg <;> simp [hg]
          _ = _ := by simp [N]
      exact_mod_cast hZ
    refine ⟨j.toNat, ?_, ?_⟩
    · exact_mod_cast (show (j.toNat : ℤ) ≤ (N : ℤ) by simpa only [Int.toNat_of_nonneg hj₀] using hjN)
    · rw [hj]
      exact_mod_cast (Int.toNat_of_nonneg hj₀).symm
  have hWFin : torusAreaDensityPerimeter w.val ≠ ∞ := by
    let U := torusPolyhedralBoundary basis w
    rw [torusAreaDensityPerimeter_eq_variation_univ w.val U.val (torusPolyhedralBoundary_apply w)]
    exact measure_ne_top _ _
  have hPer : torusAreaDensityPerimeter w.val ≤ (N : ℝ≥0∞) * torusAreaDensityPerimeter e.val := by
    change torusAreaDensityPerimeter (∑ g, (V g).val) ≤ _
    refine (torusAreaDensityPerimeter_finset_sum_le _ _).trans_eq ?_
    simp only [V, A.torusAreaDensityPerimeter_transportIndicatorFilling, Finset.sum_const,
      Finset.card_univ, nsmul_eq_mul, N]
  have hClose : ‖(N : ℝ) • c.val - w.val‖ ≤ (N : ℝ) * ‖c.val - e.val‖ := by
    have hC : (N : ℝ) • c.val = ∑ _ : G, c.val := by
      rw [Finset.sum_const, Finset.card_univ, ← Nat.cast_smul_eq_nsmul (R := ℝ)]
    rw [hC, show w.val = ∑ g, (V g).val from rfl, ← Finset.sum_sub_distrib]
    refine (norm_sum_le _ _).trans_eq ?_
    have hEq (g : G) : ‖c.val - (V g).val‖ = ‖c.val - e.val‖ := by
      have hTc : T g c.val = c.val := (hT g _).trans (congrArg Subtype.val (hc g))
      have hV : T g e.val = (V g).val := hT g _
      calc
        _ = ‖T g c.val - T g e.val‖ := congrArg norm (congrArg₂ (· - ·) hTc.symm hV.symm)
        _ = _ := by rw [← map_sub, LinearIsometry.norm_map]
    simp only [hEq, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, N]
  let K (j : ℕ) := torusAreaThresholdFilling w.val (j : ℤ)
  let s := (Finset.range N).map ⟨Int.ofNat, Int.ofNat_injective⟩
  have hP : (∑ j ∈ Finset.range N, torusAreaDensityPerimeter (K j).val) ≤
      (N : ℝ≥0∞) * torusAreaDensityPerimeter e.val := by
    have h := (ENNReal.sum_le_tsum s).trans ((tsum_torusAreaThresholdFilling_perimeter_le w.val hWInt hWFin).trans hPer)
    change (∑ j ∈ Finset.range N, torusAreaDensityPerimeter (torusAreaThresholdFilling w.val (Int.ofNat j)).val) ≤ _
    simpa only [s, Finset.sum_map, Function.Embedding.coeFn_mk] using h
  have hM : (∑ j ∈ Finset.range N, ENNReal.ofReal ‖c.val - (K j).val‖) ≤
      (N : ℝ≥0∞) * ENNReal.ofReal ‖c.val - e.val‖ := by
    rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ => norm_nonneg _),
      sum_norm_sub_torusAreaThresholdFilling_eq c w.val N hWRange,
      ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg N)]
    exact ENNReal.ofReal_le_ofReal hClose
  let J := torusAreaDensityPerimeter e.val + ENNReal.ofReal ‖c.val - e.val‖
  have hSum : (∑ j ∈ Finset.range N, (torusAreaDensityPerimeter (K j).val + ENNReal.ofReal ‖c.val - (K j).val‖)) ≤
      ∑ _ ∈ Finset.range N, J := by
    dsimp only [J]
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_add]
    exact add_le_add hP hM
  obtain ⟨j, _, hJ⟩ := ENNReal.exists_le_of_sum_le (Finset.nonempty_range_iff.mpr hN.ne') hSum
  refine ⟨K j, areaThreshold_mem_polyhedral w (j : ℤ), fun g => ?_, hJ⟩
  change A.transportIndicatorFilling g (torusAreaThresholdFilling w.val (j : ℤ)) = _
  rw [A.transportIndicatorFilling_areaThreshold, hWInv]

end MinMax.FlatTorus.AffineTorusAction
