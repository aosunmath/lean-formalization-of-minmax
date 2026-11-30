import MinMax.FlatTorus.TorusDensityPerimeter

/-!
# Intersection of finite-perimeter indicators

The intersection is half the sum of the indicators minus its parity.
The parity estimate controls its distributional perimeter.
-/

namespace MinMax.IndicatorFilling

open Filter MeasureTheory Topology

variable {X : Type*} [MeasurableSpace X] {μ : Measure X}

private noncomputable def interDensity (f g : IndicatorFilling μ) : Lp ℝ 1 μ :=
  (1 / 2 : ℝ) • (f.val + g.val - densityParity (f.val + g.val))

private theorem ae_interDensity (f g : IndicatorFilling μ) :
    (⇑(interDensity f g) : X → ℝ) =ᵐ[μ] fun x => f.val x * g.val x := by
  let s := f.val + g.val
  let d := s - densityParity s
  filter_upwards [Lp.coeFn_smul (1 / 2 : ℝ) d, Lp.coeFn_sub s (densityParity s),
    Lp.coeFn_add f.val g.val, coeFn_densityParity s, f.property, g.property] with x ha hd hs hp hf hg
  change ((1 / 2 : ℝ) • d) x = _
  rw [ha, Pi.smul_apply, smul_eq_mul, show d x = _ from hd, Pi.sub_apply, hp, show s x = _ from hs, Pi.add_apply]
  have hOne : densityParityValue 1 = 1 := by simpa using densityParityValue_intCast 1
  have hTwo : densityParityValue 2 = 0 := by simpa using densityParityValue_intCast 2
  rcases hf with hf | hf <;> rcases hg with hg | hg <;> norm_num [hf, hg, hOne, hTwo]

/-- The indicator of the intersection of the two fillings. -/
noncomputable def inter (f g : IndicatorFilling μ) : IndicatorFilling μ :=
  ⟨interDensity f g, by
    filter_upwards [ae_interDensity f g, f.property, g.property] with x h hf hg
    rcases hf with hf | hf <;> rcases hg with hg | hg <;> simp [h, hf, hg]⟩

theorem inter_val (f g : IndicatorFilling μ) :
    (inter f g).val = (1 / 2 : ℝ) • (f.val + g.val - densityParity (f.val + g.val)) :=
  rfl

theorem coeFn_inter (f g : IndicatorFilling μ) :
    (⇑(inter f g).val : X → ℝ) =ᵐ[μ] fun x => f.val x * g.val x :=
  ae_interDensity f g

theorem continuous_inter_right (f : IndicatorFilling μ) : Continuous (inter f) := by
  have h : Continuous (fun g : IndicatorFilling μ => f.val + g.val) :=
    continuous_const.add continuous_subtype_val
  exact ((h.sub (lipschitzWith_densityParity.continuous.comp h)).const_smul (1 / 2 : ℝ)).subtype_mk _

end MinMax.IndicatorFilling

namespace MinMax.FlatTorus

open MeasureTheory Set
open scoped ENNReal

variable {basis : LatticeBasis}

/-- The intersection has perimeter at most the sum of the two original
perimeters when both boundaries are finite. -/
theorem torusAreaDensityPerimeter_inter_le (f g : IndicatorFilling (latticeArea basis))
    (U V : VectorMeasure (Torus basis) Plane)
    [IsFiniteMeasure U.variation] [IsFiniteMeasure V.variation]
    (hU : ∀ ω : SmoothTorusOneForm basis, areaDensityBoundary ω.val ω.property f.val =
      vectorMeasureOneFormEval U ω.val)
    (hV : ∀ ω : SmoothTorusOneForm basis, areaDensityBoundary ω.val ω.property g.val =
      vectorMeasureOneFormEval V ω.val) :
    torusAreaDensityPerimeter (IndicatorFilling.inter f g).val ≤ U.variation univ + V.variation univ := by
  let u := f.val + g.val
  let W := U + V
  let : IsFiniteMeasure W.variation :=
    isFiniteMeasure_of_le (U.variation + V.variation) VectorMeasure.variation_add_le
  have hW (ω : SmoothTorusOneForm basis) : areaDensityBoundary ω.val ω.property u =
      vectorMeasureOneFormEval W ω.val := by
    change areaDensityBoundary ω.val ω.property (f.val + g.val) = vectorMeasureOneFormEval (U + V) ω.val
    rw [map_add, hU ω, hV ω,
      vectorMeasureOneFormEval_add U V ω.val.continuous.measurable ω.val.norm_coe_le_norm]
  obtain ⟨D, hDfin, hD, hLe⟩ := exists_torusAreaDensityParityBoundary_mass_le u W hW
  let _ := hDfin
  have hTest (ω : SmoothTorusOneForm basis) (hω : ∀ x, ‖ω.val x‖ ≤ 1) :
      |areaDensityBoundary ω.val ω.property (IndicatorFilling.inter f g).val| ≤ W.variation.real univ := by
    rw [IndicatorFilling.inter_val]
    change |areaDensityBoundary ω.val ω.property ((1 / 2 : ℝ) • (u - densityParity u))| ≤ _
    rw [map_smul, map_sub, hW ω, hD ω, smul_eq_mul, abs_mul, abs_of_nonneg (by norm_num : 0 ≤ (1 / 2 : ℝ))]
    have h1 := abs_vectorMeasureOneFormEval_le W ω.val.continuous.measurable hω
    have h2 := abs_vectorMeasureOneFormEval_le D ω.val.continuous.measurable hω
    have h3 := abs_sub_le (vectorMeasureOneFormEval W ω.val) (0 : ℝ) (vectorMeasureOneFormEval D ω.val)
    rw [sub_zero, zero_sub, abs_neg] at h3
    linarith only [h1, h2, h3, hLe]
  have hPer : torusAreaDensityPerimeter (IndicatorFilling.inter f g).val ≤ W.variation univ := by
    refine iSup_le fun ω => ?_
    rw [← ENNReal.ofReal_toReal (measure_ne_top W.variation univ)]
    exact ENNReal.ofReal_le_ofReal (hTest ω.val ω.property)
  exact hPer.trans ((Measure.le_iff'.mp VectorMeasure.variation_add_le univ).trans_eq (Measure.add_apply _ _ _))

end MinMax.FlatTorus
