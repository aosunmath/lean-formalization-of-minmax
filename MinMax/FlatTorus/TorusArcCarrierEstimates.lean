import MinMax.FlatTorus.TorusArcChordApproximation

/-! # Embedded interior subarcs and quantitative trace length -/

namespace MinMax.FlatTorus

open Function MeasureTheory Metric Set unitInterval
open scoped ENNReal

variable {basis : LatticeBasis}

/-- A nondegenerate affine change of path parameter is injective. -/
theorem injective_arcIntervalParameter {s t : I} (hst : s < t) : Injective (arcIntervalParameter s t) := by
  intro u v huv
  have h := congrArg Subtype.val huv
  change (1 - (u : ℝ)) * s + (u : ℝ) * t = (1 - (v : ℝ)) * s + (v : ℝ) * t at h
  have hMul : ((u : ℝ) - v) * ((t : ℝ) - s) = 0 := by nlinarith only [h]
  have hPos : 0 < (t : ℝ) - s := sub_pos.mpr hst
  exact Subtype.ext (sub_eq_zero.mp ((mul_eq_zero.mp hMul).resolve_right hPos.ne'))

/-- A subarc lying strictly within the injective parameter portion of a
path is embedded on its entire closed interval. -/
theorem injective_torusPathSubarc_of_interior {a b : Torus basis} {γ : Path a b}
    (hInj : InjOn γ (Ioo (0 : I) 1)) {s t : I} (h₀ : 0 < s) (hst : s < t) (h₁ : t < 1) :
    Injective (torusPathSubarc γ s t) := by
  intro u v huv
  have hMem (w : I) : arcIntervalParameter s t w ∈ Ioo (0 : I) 1 := by
    have hw : arcIntervalParameter s t w ∈ Icc s t :=
      range_arcIntervalParameter hst.le ▸ mem_range_self w
    exact ⟨h₀.trans_le hw.1, hw.2.trans_lt h₁⟩
  exact injective_arcIntervalParameter hst (hInj (hMem u) (hMem v) huv)

/-- The length of a subarc is bounded by the original Lipschitz constant
times the length of its parameter interval. -/
theorem eVariationOn_torusPathSubarc_toReal_le (x : Plane) {a b : Torus basis}
    (γ : Path a b) (hx : (x : Torus basis) = a) {K : NNReal} (hγ : LipschitzWith K γ) (s t : I) :
    (eVariationOn (torusPathSubarc γ s t) univ).toReal ≤ (K : ℝ) * dist s t := by
  let F := liftTorusPath basis x γ hx
  let η := torusPathSubarc γ s t
  let hs := congrFun (liftTorusPath_lifts basis x γ hx) s
  have hη : LipschitzWith (K * nndist s t) η := hγ.comp (lipschitzWith_arcIntervalParameter s t)
  have hLen : eVariationOn η univ ≤ ((K * nndist s t : NNReal) : ℝ≥0∞) := by
    rw [← eVariationOn_liftTorusPath basis (F s) η hs, ← eVariationOn_pathExtension]
    have hLift := lipschitzWith_liftTorusPath basis (F s) η hs hη
    simpa only [sub_zero, ENNReal.ofReal_one, mul_one] using
      eVariationOn_Icc_le_of_lipschitz (lipschitzWith_pathExtension hLift) 0 1
  simpa only [ENNReal.coe_toReal, NNReal.coe_mul, coe_nndist] using ENNReal.toReal_mono ENNReal.coe_ne_top hLen

/-- A simple subarc has torus trace length bounded by its parameter length
times the Lipschitz constant. Its trace has finite Hausdorff measure. -/
theorem hausdorffMeasure_range_torusPathSubarc_le (x : Plane) {a b : Torus basis}
    (γ : Path a b) (hx : (x : Torus basis) = a) {K : NNReal} (hγ : LipschitzWith K γ)
    (hInj : InjOn γ (Ioo (0 : I) 1)) {s t : I} (hst : s < t) :
    (μH[1] : Measure (Torus basis)) (range (torusPathSubarc γ s t)) ≤ ENNReal.ofReal ((K : ℝ) * dist s t) := by
  let F := liftTorusPath basis x γ hx
  let η := torusPathSubarc γ s t
  let hs := congrFun (liftTorusPath_lifts basis x γ hx) s
  have hLip := lipschitzWith_torusPathSubarc hγ s t
  have hSimple := injOn_torusPathSubarc hInj hst
  let _ : IsFiniteMeasure (torusPathVectorMeasure (F s) η hs).variation :=
    isFiniteMeasure_variation_torusPathVectorMeasure (F s) η hs hLip
  change (μH[1] : Measure (Torus basis)) (range η) ≤ _
  rw [← Measure.restrict_apply_univ,
    ← variation_torusPathVectorMeasure_eq_hausdorffMeasure (F s) η hs hLip hSimple]
  have hFinite := measure_ne_top (torusPathVectorMeasure (F s) η hs).variation univ
  rw [← ENNReal.ofReal_toReal hFinite, variation_torusPathVectorMeasure_univ_eq_length_of_injOn (F s) η hs hLip hSimple]
  exact ENNReal.ofReal_le_ofReal (eVariationOn_torusPathSubarc_toReal_le x γ hx hγ s t)

end MinMax.FlatTorus
