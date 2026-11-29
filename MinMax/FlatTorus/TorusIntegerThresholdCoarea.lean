import MinMax.FlatTorus.TorusThresholdCoarea

/-!
# Coarea at the integer thresholds of an integral torus density

On integer arguments a threshold indicator contracts differences. Its
distributional derivatives are therefore bounded by the same directional
translation estimates as those of the integral density. Real levels have
constant indicator on each half-open unit interval, so the coarea bound
becomes a sum of boundary masses over the integer thresholds.
-/

namespace MinMax.FlatTorus

open Filter MeasureTheory Set
open scoped ENNReal Topology

variable {basis : LatticeBasis}

private theorem norm_sub_thresholdIndicator_intCast_le (m n : ℤ) (t : ℝ) :
    ‖thresholdIndicator (m : ℝ) t - thresholdIndicator (n : ℝ) t‖ ≤ ‖(m : ℝ) - (n : ℝ)‖ := by
  by_cases hm : t < (m : ℝ) <;> by_cases hn : t < (n : ℝ)
  · simp [thresholdIndicator, hm, hn]
  · have hlt : n < m := by exact_mod_cast (le_of_not_gt hn).trans_lt hm
    have hOne : (1 : ℝ) ≤ (m : ℝ) - (n : ℝ) := by exact_mod_cast (show 1 ≤ m - n by omega)
    simpa [thresholdIndicator, hm, hn, Real.norm_eq_abs] using hOne.trans (le_abs_self ((m : ℝ) - (n : ℝ)))
  · have hlt : m < n := by exact_mod_cast (le_of_not_gt hm).trans_lt hn
    have hOne : (1 : ℝ) ≤ (n : ℝ) - (m : ℝ) := by exact_mod_cast (show 1 ≤ n - m by omega)
    simpa [thresholdIndicator, hm, hn, Real.norm_eq_abs, abs_sub_comm] using
      hOne.trans (le_abs_self ((n : ℝ) - (m : ℝ)))
  · simp [thresholdIndicator, hm, hn]

/-- The indicator of the strict superlevel of an integrable torus density. -/
noncomputable def densityThresholdFilling (u : Lp ℝ 1 (latticeProbability basis)) (t : ℝ) :
    IndicatorFilling (latticeProbability basis) := by
  let s : Set (Torus basis) := {x | t < u x}
  have hs : MeasurableSet s := measurableSet_lt measurable_const (Lp.stronglyMeasurable u).measurable
  let w := indicatorConstLp (p := (1 : ℝ≥0∞)) (μ := latticeProbability basis) hs
    (measure_ne_top _ _) (1 : ℝ)
  refine ⟨w, ?_⟩
  filter_upwards [indicatorConstLp_coeFn (p := (1 : ℝ≥0∞)) (μ := latticeProbability basis)
    (hs := hs) (hμs := measure_ne_top _ _) (c := (1 : ℝ))] with x hx
  by_cases h : x ∈ s <;> simp [show w x = _ from hx, h]

theorem coeFn_densityThresholdFilling (u : Lp ℝ 1 (latticeProbability basis)) (t : ℝ) :
    (⇑(densityThresholdFilling u t).val : Torus basis → ℝ) =ᵐ[latticeProbability basis]
      fun x => thresholdIndicator (u x) t := by
  let s : Set (Torus basis) := {x | t < u x}
  have hs : MeasurableSet s := measurableSet_lt measurable_const (Lp.stronglyMeasurable u).measurable
  filter_upwards [indicatorConstLp_coeFn (p := (1 : ℝ≥0∞)) (μ := latticeProbability basis)
    (hs := hs) (hμs := measure_ne_top _ _) (c := (1 : ℝ))] with x hx
  rw [show (densityThresholdFilling u t).val x = _ from hx]
  by_cases h : t < u x <;> simp [thresholdIndicator, s, h]

private theorem directionalVariation_densityThresholdFilling (u : Lp ℝ 1 (latticeProbability basis))
    (hu : ∀ᵐ x ∂latticeProbability basis, ∃ k : ℤ, u x = k) (t : ℝ)
    {d : Plane} {B : ℝ} (hB : 0 ≤ B) (hV : TorusDirectionalVariationBound u d B) :
    TorusDirectionalVariationBound (densityThresholdFilling u t).val d B := by
  let μ := latticeProbability basis
  let w := (densityThresholdFilling u t).val
  have hW := coeFn_densityThresholdFilling u t
  have hI := L1.integrable_coeFn u
  apply (torusDirectionalVariationBound_iff_translate (L1.integrable_coeFn w) hB).mpr
  intro a
  let y := ((a • d : Plane) : Torus basis)
  have hShift := (measurePreserving_sub_right μ y).quasiMeasurePreserving.tendsto_ae
  have hLe : ∀ᵐ x ∂μ, ‖w (x - y) - w x‖ ≤ ‖u (x - y) - u x‖ := by
    filter_upwards [hW, hShift hW, hu, hShift hu] with x hx hy ⟨k, hk⟩ ⟨l, hl⟩
    change w x = thresholdIndicator (u x) t at hx
    change w (x - y) = thresholdIndicator (u (x - y)) t at hy
    rw [hx, hy, hk, hl]
    exact norm_sub_thresholdIndicator_intCast_le l k t
  have hW' := L1.integrable_coeFn w
  have hLeft : Integrable (fun x => ‖w (x - y) - w x‖) μ := ((hW'.comp_sub_right y).sub hW').norm
  have hRight : Integrable (fun x => ‖u (x - y) - u x‖) μ := ((hI.comp_sub_right y).sub hI).norm
  exact (integral_mono_ae hLeft hRight hLe).trans
    ((torusDirectionalVariationBound_iff_translate hI hB).mp hV a)

/-- Each threshold of an integer-valued density with finite boundary has finite boundary. -/
theorem exists_densityThresholdBoundary_of_integerDensity (u : Lp ℝ 1 (latticeProbability basis))
    (hu : ∀ᵐ x ∂latticeProbability basis, ∃ k : ℤ, u x = k) (t : ℝ)
    (U : VectorMeasure (Torus basis) Plane) [IsFiniteMeasure U.variation]
    (hU : ∀ ω : SmoothTorusOneForm basis, densityBoundaryTrace basis u ω = vectorMeasureOneFormEval U ω.val) :
    ∃ W : VectorMeasure (Torus basis) Plane, IsFiniteMeasure W.variation ∧
      ∀ ω : SmoothTorusOneForm basis, densityBoundaryTrace basis (densityThresholdFilling u t).val ω =
        vectorMeasureOneFormEval W ω.val := by
  let M := U.variation.real univ
  have hM : 0 ≤ M := measureReal_nonneg
  have hVar : TorusVariationBound u M := by
    apply torusVariationBound_of_densityBoundaryTrace hM
    intro ω
    rw [hU ω, Real.norm_eq_abs, mul_comm]
    exact abs_vectorMeasureOneFormEval_le U ω.val.continuous.measurable ω.val.norm_coe_le_norm
  let d : Fin 2 → Plane := ![-coordinateVector 1, coordinateVector 0]
  apply exists_torusDensityBoundary_of_directionalVariation _ (fun i => M * ‖d i‖)
  intro i
  exact directionalVariation_densityThresholdFilling u hu t (mul_nonneg hM (norm_nonneg _))
    (fun ψ hψ => hVar ψ hψ (d i))

theorem thresholdIndicator_intCast_floor (k : ℤ) (t : ℝ) :
    thresholdIndicator (k : ℝ) (⌊t⌋ : ℤ) = thresholdIndicator (k : ℝ) t := by
  have ht : t < (k : ℝ) ↔ ((⌊t⌋ : ℤ) : ℝ) < k := by
    constructor
    · exact fun h => (Int.floor_le t).trans_lt h
    · intro h
      have hk : (⌊t⌋ : ℤ) < k := by exact_mod_cast h
      have hK : ((⌊t⌋ : ℤ) : ℝ) + 1 ≤ (k : ℝ) := by exact_mod_cast (show (⌊t⌋ : ℤ) + 1 ≤ k by omega)
      exact (Int.lt_floor_add_one t).trans_le hK
  simp only [thresholdIndicator, ht]

theorem lintegral_intFloor (F : ℤ → ℝ≥0∞) : (∫⁻ t : ℝ, F ⌊t⌋) = ∑' k, F k := by
  let A (k : ℤ) : Set ℝ := Ico (k : ℝ) ((k : ℝ) + 1)
  have hMem (t : ℝ) (k : ℤ) : t ∈ A k ↔ ⌊t⌋ = k := Int.floor_eq_iff.symm
  have hCover : (⋃ k, A k) = univ := eq_univ_of_forall (fun t => mem_iUnion.mpr ⟨⌊t⌋, (hMem t ⌊t⌋).mpr rfl⟩)
  have hDisj : Pairwise (Function.onFun Disjoint A) := by
    intro i j h
    exact disjoint_left.mpr fun t hi hj => h (((hMem t i).mp hi).symm.trans ((hMem t j).mp hj))
  rw [← Measure.restrict_univ (μ := (volume : Measure ℝ)), ← hCover,
    lintegral_iUnion (fun _ => measurableSet_Ico) hDisj]
  apply tsum_congr
  intro k
  rw [setLIntegral_congr_fun measurableSet_Ico (fun t ht => congrArg F ((hMem t k).mp ht))]
  rw [lintegral_const, Measure.restrict_apply MeasurableSet.univ, univ_inter, Real.volume_Ico]
  simp

/-- The sum of the boundary masses of all integer superlevels is bounded by
that of the integer-valued density. -/
theorem integerDensity_tsum_thresholdBoundaryMass_le (u : Lp ℝ 1 (latticeProbability basis))
    (hu : ∀ᵐ x ∂latticeProbability basis, ∃ k : ℤ, u x = k)
    (U : VectorMeasure (Torus basis) Plane) [IsFiniteMeasure U.variation]
    (hU : ∀ ω : SmoothTorusOneForm basis, densityBoundaryTrace basis u ω = vectorMeasureOneFormEval U ω.val)
    (W : ℤ → VectorMeasure (Torus basis) Plane) [∀ k, IsFiniteMeasure (W k).variation]
    (hW : ∀ k : ℤ, ∀ ω : SmoothTorusOneForm basis,
      densityBoundaryTrace basis (densityThresholdFilling u k).val ω = vectorMeasureOneFormEval (W k) ω.val) :
    (∑' k, (W k).variation univ) ≤ U.variation univ := by
  let w (t : ℝ) := (densityThresholdFilling u (⌊t⌋ : ℤ)).val
  let W' (t : ℝ) := W ⌊t⌋
  have hh (t : ℝ) : (⇑(w t) : Torus basis → ℝ) =ᵐ[latticeProbability basis]
      fun x => thresholdIndicator (u x) t := by
    filter_upwards [coeFn_densityThresholdFilling u (⌊t⌋ : ℤ), hu] with x hx ⟨k, hk⟩
    change w t x = thresholdIndicator (u x) t
    rw [show w t x = _ from hx, hk, thresholdIndicator_intCast_floor]
  have h := (torusCoarea_of_thresholdBoundaries (Lp.stronglyMeasurable u).measurable u (EventuallyEq.rfl) U hU
    w hh W' (fun t => hW ⌊t⌋)).2
  change (∫⁻ t : ℝ, (W ⌊t⌋).variation univ) ≤ U.variation univ at h
  rwa [lintegral_intFloor (fun k => (W k).variation univ)] at h

end MinMax.FlatTorus
