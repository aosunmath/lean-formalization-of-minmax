import MinMax.FlatTorus.TorusEvenWindingParity

/-!
# Mass-minimizing representatives of a torus parity class

If a representative attains the boundary mass of a parity filling,
its variation equals the filling boundary variation on every Borel set.
Half the difference at a common lattice label has an integer filling
and is dominated by that same variation.
-/

namespace MinMax.FlatTorus

open Filter MeasureTheory Set
open scoped ENNReal

variable {basis : LatticeBasis}

/-- Evaluation on a continuous torus form subtracts for finite vector measures. -/
theorem vectorMeasureOneFormEval_sub (U V : VectorMeasure (Torus basis) Plane)
    [IsFiniteMeasure U.variation] [IsFiniteMeasure V.variation] (ω : ContinuousOneForm basis) :
    vectorMeasureOneFormEval (U - V) ω = vectorMeasureOneFormEval U ω - vectorMeasureOneFormEval V ω := by
  let _ : IsFiniteMeasure (-V).variation := by rw [VectorMeasure.variation_neg]; infer_instance
  rw [sub_eq_add_neg U V, vectorMeasureOneFormEval_add _ _ ω.continuous.measurable ω.norm_coe_le_norm,
    vectorMeasureOneFormEval_neg, ← sub_eq_add_neg]

/-- Equality of masses with the parity boundary identifies the two variation measures. -/
theorem parityRepresentative_variation_eq (U W : VectorMeasure (Torus basis) Plane)
    [IsFiniteMeasure U.variation] [IsFiniteMeasure W.variation]
    (z : lattice basis) (hz : U univ = (2 : ℝ) • (z : Plane))
    (f : IndicatorFilling (latticeArea basis))
    (hU : HasTorusDensityParity U (IndicatorFilling.project (latticeArea basis) f))
    (hW : ∀ ω : SmoothTorusOneForm basis, areaDensityBoundary ω.val ω.property f.val =
      vectorMeasureOneFormEval W ω.val)
    (hMass : U.variation.real univ = W.variation.real univ) : U.variation = W.variation := by
  symm
  apply Measure.eq_of_le_of_measure_univ_eq (parityFilling_boundaryVariation_le_of_even_label U W z hz f hU hW)
  exact (ENNReal.toReal_eq_toReal_iff' (measure_ne_top W.variation univ) (measure_ne_top U.variation univ)).mp hMass.symm

private theorem realHalf_smul_measure_sum (μ : Measure (Torus basis)) :
    ‖(1 / 2 : ℝ)‖₊ • (μ + μ) = μ := by
  ext s hs
  rw [Measure.smul_apply, Measure.add_apply, ← two_mul]
  change (↑‖(1 / 2 : ℝ)‖₊ : ℝ≥0∞) * (2 * μ s) = μ s
  rw [← mul_assoc]
  have hc : (↑‖(1 / 2 : ℝ)‖₊ : ℝ≥0∞) * 2 = 1 := by
    rw [← enorm_eq_nnnorm, ← ofReal_norm, Real.norm_eq_abs, abs_of_nonneg (by norm_num : 0 ≤ (1 / 2 : ℝ)),
      ← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_mul (by norm_num)]
    norm_num
  rw [hc, one_mul]

/-- Half the difference of same-label mass-attaining representatives
has an integer filling and variation bounded by the parity boundary. -/
theorem exists_integerDensity_halfDifference_of_parityRepresentatives
    (U V W : VectorMeasure (Torus basis) Plane)
    [IsFiniteMeasure U.variation] [IsFiniteMeasure V.variation] [IsFiniteMeasure W.variation]
    (z : lattice basis) (hUlabel : U univ = (2 : ℝ) • (z : Plane))
    (hVlabel : V univ = (2 : ℝ) • (z : Plane))
    (f : IndicatorFilling (latticeArea basis))
    (hU : HasTorusDensityParity U (IndicatorFilling.project (latticeArea basis) f))
    (hV : HasTorusDensityParity V (IndicatorFilling.project (latticeArea basis) f))
    (hW : ∀ ω : SmoothTorusOneForm basis, areaDensityBoundary ω.val ω.property f.val =
      vectorMeasureOneFormEval W ω.val)
    (hUMass : U.variation.real univ = W.variation.real univ)
    (hVMass : V.variation.real univ = W.variation.real univ) :
    let D := (1 / 2 : ℝ) • (U - V)
    D univ = 0 ∧ D.variation ≤ W.variation ∧
      ∃ w : Lp ℝ 1 (latticeArea basis), (∀ᵐ x ∂latticeArea basis, ∃ k : ℤ, w x = k) ∧
        ∀ ω : SmoothTorusOneForm basis, areaDensityBoundary ω.val ω.property w =
          vectorMeasureOneFormEval D ω.val := by
  let D := (1 / 2 : ℝ) • (U - V)
  have hLabel : U univ = V univ := hUlabel.trans hVlabel.symm
  have hUV := parityRepresentative_variation_eq U W z hUlabel f hU hW hUMass
  have hVV := parityRepresentative_variation_eq V W z hVlabel f hV hW hVMass
  refine ⟨?_, ?_, ?_⟩
  · rw [smul_apply, sub_apply, hLabel, sub_self, smul_zero]
  · have hLe : (U - V).variation ≤ W.variation + W.variation := by
      calc
        _ ≤ U.variation + V.variation := VectorMeasure.variation_sub_le
        _ = _ := by rw [hUV, hVV]
    calc
      D.variation = ‖(1 / 2 : ℝ)‖₊ • (U - V).variation := VectorMeasure.variation_smul
      _ ≤ ‖(1 / 2 : ℝ)‖₊ • (W.variation + W.variation) := by
        apply Measure.le_iff'.mpr
        intro s
        rw [Measure.smul_apply, Measure.smul_apply]
        gcongr
      _ = W.variation := realHalf_smul_measure_sum _
  · obtain ⟨w, hw, hBoundary⟩ :=
      (hasTorusDensityParity_eq_iff_even_areaDensityBoundary hLabel hU hV).mp rfl
    refine ⟨w, hw, fun ω => ?_⟩
    rw [vectorMeasureOneFormEval_smul, vectorMeasureOneFormEval_sub, hBoundary ω.val ω.property]
    ring

end MinMax.FlatTorus
