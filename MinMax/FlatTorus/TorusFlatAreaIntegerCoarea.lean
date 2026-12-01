import MinMax.FlatTorus.TorusIntegerThresholdCoarea
import MinMax.FlatTorus.TorusParityMass
import MinMax.FlatTorus.TorusDensityPerimeter

/-! # Integer threshold coarea in unnormalized flat area -/

namespace MinMax.FlatTorus

open Filter MeasureTheory Set
open scoped ENNReal

variable {basis : LatticeBasis}

/-- The strict integer superlevel of a density defined with flat area. -/
noncomputable def torusAreaThresholdFilling (u : Lp ℝ 1 (latticeArea basis)) (k : ℤ) :
    IndicatorFilling (latticeArea basis) := by
  let f := densityThresholdFilling (areaProbabilityDensity basis u) k
  refine ⟨probabilityAreaDensity f.val, ?_⟩
  filter_upwards [coeFn_probabilityAreaDensity f.val,
    f.property.filter_mono (ae_latticeArea_eq_probability basis).le] with q hq hq'
  rwa [hq]

theorem coeFn_torusAreaThresholdFilling (u : Lp ℝ 1 (latticeArea basis)) (k : ℤ) :
    (⇑(torusAreaThresholdFilling u k).val : Torus basis → ℝ) =ᵐ[latticeArea basis]
      fun x => thresholdIndicator (u x) k := by
  let u' := areaProbabilityDensity basis u
  let f := densityThresholdFilling u' k
  have hU := (coeFn_areaProbabilityDensity u).filter_mono (ae_latticeArea_eq_probability basis).le
  have hF := (coeFn_densityThresholdFilling u' k).filter_mono (ae_latticeArea_eq_probability basis).le
  filter_upwards [coeFn_probabilityAreaDensity f.val, hF, hU] with q hq hq' hq''
  change probabilityAreaDensity f.val q = thresholdIndicator (u q) k
  rw [hq, hq', hq'']

/-- The sum of the flat-area perimeters of the strict integer superlevels
is at most the perimeter of the integer-valued density. -/
theorem tsum_torusAreaThresholdFilling_perimeter_le (u : Lp ℝ 1 (latticeArea basis))
    (hInt : ∀ᵐ q ∂latticeArea basis, ∃ k : ℤ, u q = k)
    (hFin : torusAreaDensityPerimeter u ≠ ∞) :
    (∑' k : ℤ, torusAreaDensityPerimeter (torusAreaThresholdFilling u k).val) ≤ torusAreaDensityPerimeter u := by
  obtain ⟨U, hUF, hB⟩ := (torusAreaDensityPerimeter_ne_top_iff u).mp hFin
  let _ := hUF
  let a := |signedLatticeArea basis|
  have ha : 0 < a := abs_pos.mpr (signedLatticeArea_ne_zero basis)
  let u' := areaProbabilityDensity basis u
  let V := a⁻¹ • U
  let _ : IsFiniteMeasure V.variation := inferInstance
  have hB' : ∀ ω : SmoothTorusOneForm basis, densityBoundaryTrace basis u' ω = vectorMeasureOneFormEval V ω.val :=
    densityBoundaryTrace_of_flatArea u U hB
  have hInt' : ∀ᵐ q ∂latticeProbability basis, ∃ k : ℤ, u' q = k := by
    filter_upwards [coeFn_areaProbabilityDensity u, hInt.filter_mono (ae_latticeArea_eq_probability basis).ge]
      with q hq hq'
    exact hq ▸ hq'
  choose W hWF hWB using fun k : ℤ => exists_densityThresholdBoundary_of_integerDensity u' hInt' k V hB'
  let _ : ∀ k : ℤ, IsFiniteMeasure (W k).variation := hWF
  have hCoarea := integerDensity_tsum_thresholdBoundaryMass_le u' hInt' V hB' W hWB
  have hScale (Z : VectorMeasure (Torus basis) Plane) :
      (a • Z).variation univ = (↑‖a‖₊ : ℝ≥0∞) * Z.variation univ := by
    rw [VectorMeasure.variation_smul, Measure.smul_apply]
    rfl
  have hPer (k : ℤ) : torusAreaDensityPerimeter (torusAreaThresholdFilling u k).val = (a • W k).variation univ := by
    apply torusAreaDensityPerimeter_eq_variation_univ
    intro ω
    rw [areaDensityBoundary_eq_normalized, vectorMeasureOneFormEval_smul]
    change a * densityBoundaryTrace basis
      (areaProbabilityDensity basis (probabilityAreaDensity (densityThresholdFilling u' k).val)) ω = _
    rw [areaProbabilityDensity_probabilityAreaDensity, hWB k]
  have hBack : a • V = U := by rw [show V = a⁻¹ • U from rfl, smul_smul, mul_inv_cancel₀ ha.ne', one_smul]
  simp_rw [hPer, hScale]
  rw [ENNReal.tsum_mul_left, torusAreaDensityPerimeter_eq_variation_univ _ U hB, ← hBack, hScale]
  exact mul_le_mul_of_nonneg_left hCoarea bot_le

/-- Every integer threshold between zero and `N - 1` is uniformly close
to the target indicator when the density is close to `N` times that indicator. -/
theorem norm_sub_torusAreaThresholdFilling_le (f : IndicatorFilling (latticeArea basis))
    (u : Lp ℝ 1 (latticeArea basis)) (hu : ∀ᵐ q ∂latticeArea basis, ∃ m : ℤ, u q = m)
    (N : ℕ) (k : ℤ) (h0 : 0 ≤ k) (hN : k < (N : ℤ)) :
    ‖f.val - (torusAreaThresholdFilling u k).val‖ ≤ ‖(N : ℝ) • f.val - u‖ := by
  let v := (torusAreaThresholdFilling u k).val
  let w := (N : ℝ) • f.val
  change ‖f.val - v‖ ≤ ‖w - u‖
  rw [L1.norm_eq_integral_norm, L1.norm_eq_integral_norm]
  apply integral_mono_ae (L1.integrable_coeFn (f.val - v)).norm (L1.integrable_coeFn (w - u)).norm
  filter_upwards [coeFn_torusAreaThresholdFilling u k, Lp.coeFn_sub f.val v,
    Lp.coeFn_sub w u, Lp.coeFn_smul (N : ℝ) f.val, hu, f.property] with q hTop hLeft hRight hScale hInt h01
  obtain ⟨m, hm⟩ := hInt
  change v q = thresholdIndicator (u q) k at hTop
  change w q = _ at hScale
  rw [hLeft, hRight, Pi.sub_apply, Pi.sub_apply, hScale, Pi.smul_apply, smul_eq_mul, hTop, hm]
  rcases h01 with hf | hf
  · rw [hf, mul_zero]
    by_cases h : (k : ℝ) < (m : ℝ)
    · have hmPos : k < m := by exact_mod_cast h
      have hmOne : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast (show 1 ≤ m by omega)
      simpa only [thresholdIndicator, ite_eq_left h, zero_sub, norm_neg, norm_one, Real.norm_eq_abs] using
        hmOne.trans (le_abs_self (m : ℝ))
    · simp [thresholdIndicator, h]
  · rw [hf, mul_one]
    by_cases h : (k : ℝ) < (m : ℝ)
    · simp [thresholdIndicator, h]
    · have hmLe : m ≤ k := by exact_mod_cast le_of_not_gt h
      have hGap : (1 : ℝ) ≤ (N : ℝ) - (m : ℝ) := by exact_mod_cast (show 1 ≤ (N : ℤ) - m by omega)
      simpa only [thresholdIndicator, ite_eq_right h, sub_zero, norm_one, Real.norm_eq_abs] using
        hGap.trans (le_abs_self ((N : ℝ) - (m : ℝ)))

/-- The perimeter of a finite sum is at most the sum of the perimeters. -/
theorem torusAreaDensityPerimeter_finset_sum_le {ι : Type*} (s : Finset ι)
    (u : ι → Lp ℝ 1 (latticeArea basis)) :
    torusAreaDensityPerimeter (∑ i ∈ s, u i) ≤ ∑ i ∈ s, torusAreaDensityPerimeter (u i) := by
  unfold torusAreaDensityPerimeter
  apply iSup_le
  intro ω
  rw [map_sum]
  have hAbs := Finset.abs_sum_le_sum_abs (fun i => areaDensityBoundary ω.val.val ω.val.property (u i)) s
  refine (ENNReal.ofReal_le_ofReal hAbs).trans ?_
  rw [ENNReal.ofReal_sum_of_nonneg fun _ _ => abs_nonneg _]
  exact Finset.sum_le_sum fun i _ => le_iSup (fun η : {η : SmoothTorusOneForm basis // ∀ x, ‖η.val x‖ ≤ 1} =>
    ENNReal.ofReal |areaDensityBoundary η.val.val η.val.property (u i)|) ω

end MinMax.FlatTorus
