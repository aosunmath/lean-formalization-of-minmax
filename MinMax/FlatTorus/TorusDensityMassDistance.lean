import MinMax.FlatTorus.TorusParityRepresentatives

/-!
# The boundary mass of symmetric differences

The parity of the difference of two indicators is their symmetric
difference. Its boundary mass controls the change of the two original
masses, as needed when passing from mass-continuous families to families
with continuous scalar mass.
-/

namespace MinMax.FlatTorus

open Filter MeasureTheory Set
open scoped ENNReal

variable {basis : LatticeBasis}

private theorem densityParityValue_one : densityParityValue 1 = 1 := by
  simpa using densityParityValue_intCast 1

private theorem densityParityValue_neg_one : densityParityValue (-1) = 1 := by
  simpa using densityParityValue_intCast (-1)

private theorem densityParity_sub_indicator_comm (f g : IndicatorFilling (latticeArea basis)) :
    densityParity (f.val - g.val) = densityParity (g.val - f.val) := by
  apply Lp.ext
  filter_upwards [coeFn_densityParity (f.val - g.val), coeFn_densityParity (g.val - f.val),
    Lp.coeFn_sub f.val g.val, Lp.coeFn_sub g.val f.val, f.property, g.property] with q hf hg hfg hgf hF hG
  rw [hf, hg, hfg, hgf, Pi.sub_apply, Pi.sub_apply]
  rcases hF with hF | hF <;> rcases hG with hG | hG <;>
    norm_num [hF, hG, densityParityValue_one, densityParityValue_neg_one]

private theorem densityParity_recover_indicator (f g : IndicatorFilling (latticeArea basis)) :
    densityParity (g.val - densityParity (f.val - g.val)) = f.val := by
  let d := densityParity (f.val - g.val)
  apply Lp.ext
  filter_upwards [coeFn_densityParity (g.val - d), Lp.coeFn_sub g.val d,
    coeFn_densityParity (f.val - g.val), Lp.coeFn_sub f.val g.val, f.property, g.property]
    with q h hSub hd hfg hF hG
  change d q = _ at hd
  rw [h, hSub, Pi.sub_apply, hd, hfg, Pi.sub_apply]
  rcases hF with hF | hF <;> rcases hG with hG | hG <;>
    norm_num [hF, hG, densityParityValue_one, densityParityValue_neg_one]

/-- Two finite indicator boundaries give a finite boundary of their symmetric
difference, with variation bounded by the variation of their difference. -/
theorem exists_torusAreaIndicator_symmetricDifferenceBoundary
    (f g : IndicatorFilling (latticeArea basis)) (U V : VectorMeasure (Torus basis) Plane)
    [IsFiniteMeasure U.variation] [IsFiniteMeasure V.variation]
    (hU : ∀ ω : SmoothTorusOneForm basis, areaDensityBoundary ω.val ω.property f.val =
      vectorMeasureOneFormEval U ω.val)
    (hV : ∀ ω : SmoothTorusOneForm basis, areaDensityBoundary ω.val ω.property g.val =
      vectorMeasureOneFormEval V ω.val) :
    ∃ D : VectorMeasure (Torus basis) Plane, IsFiniteMeasure D.variation ∧
      (∀ ω : SmoothTorusOneForm basis, areaDensityBoundary ω.val ω.property (densityParity (f.val - g.val)) =
        vectorMeasureOneFormEval D ω.val) ∧ D.variation ≤ (U - V).variation := by
  let : IsFiniteMeasure (U - V).variation :=
    isFiniteMeasure_of_le (U.variation + V.variation) VectorMeasure.variation_sub_le
  refine exists_torusAreaDensityParityBoundary_variation_le (f.val - g.val) (U - V) ?_
  intro ω
  rw [map_sub, hU ω, hV ω, vectorMeasureOneFormEval_sub]

/-- The boundary variation of the first indicator is bounded locally by
the variation of the second and of their symmetric difference. -/
theorem variation_le_add_symmetricDifferenceBoundary
    (f g : IndicatorFilling (latticeArea basis)) (U V D : VectorMeasure (Torus basis) Plane)
    [IsFiniteMeasure U.variation] [IsFiniteMeasure V.variation] [IsFiniteMeasure D.variation]
    (hU : ∀ ω : SmoothTorusOneForm basis, areaDensityBoundary ω.val ω.property f.val =
      vectorMeasureOneFormEval U ω.val)
    (hV : ∀ ω : SmoothTorusOneForm basis, areaDensityBoundary ω.val ω.property g.val =
      vectorMeasureOneFormEval V ω.val)
    (hD : ∀ ω : SmoothTorusOneForm basis, areaDensityBoundary ω.val ω.property (densityParity (f.val - g.val)) =
      vectorMeasureOneFormEval D ω.val) : U.variation ≤ V.variation + D.variation := by
  let : IsFiniteMeasure (V - D).variation :=
    isFiniteMeasure_of_le (V.variation + D.variation) VectorMeasure.variation_sub_le
  have hVD (ω : SmoothTorusOneForm basis) :
      areaDensityBoundary ω.val ω.property (g.val - densityParity (f.val - g.val)) =
        vectorMeasureOneFormEval (V - D) ω.val := by
    rw [map_sub, hV ω, hD ω, vectorMeasureOneFormEval_sub]
  have h := torusAreaDensityParityBoundary_variation_le _ (V - D) U hVD
    (fun ω => by rw [densityParity_recover_indicator, hU ω])
  exact h.trans VectorMeasure.variation_sub_le

/-- The absolute difference of two indicator boundary masses is bounded by
the mass of the boundary of their symmetric difference. -/
theorem abs_mass_sub_le_mass_symmetricDifferenceBoundary
    (f g : IndicatorFilling (latticeArea basis)) (U V D : VectorMeasure (Torus basis) Plane)
    [IsFiniteMeasure U.variation] [IsFiniteMeasure V.variation] [IsFiniteMeasure D.variation]
    (hU : ∀ ω : SmoothTorusOneForm basis, areaDensityBoundary ω.val ω.property f.val =
      vectorMeasureOneFormEval U ω.val)
    (hV : ∀ ω : SmoothTorusOneForm basis, areaDensityBoundary ω.val ω.property g.val =
      vectorMeasureOneFormEval V ω.val)
    (hD : ∀ ω : SmoothTorusOneForm basis, areaDensityBoundary ω.val ω.property (densityParity (f.val - g.val)) =
      vectorMeasureOneFormEval D ω.val) :
    |U.variation.real univ - V.variation.real univ| ≤ D.variation.real univ := by
  have hUV := variation_le_add_symmetricDifferenceBoundary f g U V D hU hV hD
  have hVU := variation_le_add_symmetricDifferenceBoundary g f V U D hV hU fun ω => by
    rw [densityParity_sub_indicator_comm, hD ω]
  have h₁ := ENNReal.toReal_mono (measure_ne_top (V.variation + D.variation) univ) (Measure.le_iff'.mp hUV univ)
  have h₂ := ENNReal.toReal_mono (measure_ne_top (U.variation + D.variation) univ) (Measure.le_iff'.mp hVU univ)
  rw [Measure.add_apply, ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _)] at h₁ h₂
  change U.variation.real univ ≤ V.variation.real univ + D.variation.real univ at h₁
  change V.variation.real univ ≤ U.variation.real univ + D.variation.real univ at h₂
  exact abs_le.mpr ⟨by linarith only [h₂], by linarith only [h₁]⟩

end MinMax.FlatTorus
