import MinMax.FlatTorus.TorusDensityClosedGraph
import MinMax.FlatTorus.TorusIndicatorLoopDecomposition
import MinMax.FlatTorus.TorusIndicatorPerimeter
import MinMax.FlatTorus.TorusParityFlatComparison

/-!
# Exact loop costs for torus indicator classes

Every residual in an indicator flat decomposition has a mass-additive
simple-loop representation. The infimum can use sums of loop lengths.
-/

namespace MinMax.FlatTorus

open MeasureTheory Set
open scoped ENNReal

variable {basis : LatticeBasis}

/-- The difference of two measures represents the zero parity class when,
after removing its lattice reference, it bounds twice an integer density. -/
def IsEvenReferencedBoundary (U V : VectorMeasure (Torus basis) Plane) : Prop :=
  ∃ w : Lp ℝ 1 (latticeArea basis), (∀ᵐ x ∂latticeArea basis, ∃ k : ℤ, w x = k) ∧
    ∀ (ω : ContinuousOneForm basis) (hω : ContDiff ℝ 1 (fun p : Plane => ω (p : Torus basis))),
      vectorMeasureOneFormEval U ω - vectorMeasureOneFormEval V ω -
        latticeReferenceEval (U univ - V univ) ω = 2 * areaDensityBoundary ω hω w

/-- The parity classes of two loop measures agree exactly when their
referenced boundary difference has even multiplicity. Their winding
labels may differ. -/
theorem hasTorusDensityParity_eq_iff_evenReferencedBoundary
    {U V : VectorMeasure (Torus basis) Plane}
    {σ τ : IndicatorFilling.ComplementQuotient (latticeArea basis)}
    (hU : HasTorusDensityParity U σ) (hV : HasTorusDensityParity V τ) :
    σ = τ ↔ IsEvenReferencedBoundary U V := by
  obtain ⟨u, hu, rfl⟩ := hU
  obtain ⟨v, hv, rfl⟩ := hV
  rw [densityParityFilling_project_eq_iff_even_areaDensityBoundary]
  unfold IsEvenReferencedBoundary
  have hDiff (ω : ContinuousOneForm basis)
      (hω : ContDiff ℝ 1 (fun p : Plane => ω (p : Torus basis))) :
      areaDensityBoundary ω hω u - areaDensityBoundary ω hω v =
        vectorMeasureOneFormEval U ω - vectorMeasureOneFormEval V ω -
          latticeReferenceEval (U univ - V univ) ω := by
    rw [hu.2 ω hω, hv.2 ω hω]
    simp only [latticeReferenceEval, map_sub, Finsupp.sub_apply, sub_mul]
    ring
  simp_rw [hDiff]

/-- The indicator flat cost is exactly the infimum of summable
simple-loop lengths for the residual plus the area of the filling.
Each admissible loop family represents the residual without mass loss. -/
theorem torusFillingFlatCost_eq_inf_simpleLoops (f g : IndicatorFilling (latticeArea basis)) :
    torusFillingFlatCost f g = sInf
      {r | ∃ g' : IndicatorFilling (latticeArea basis),
        IndicatorFilling.project (latticeArea basis) g' = IndicatorFilling.project (latticeArea basis) g ∧
        ∃ e v : IndicatorFilling (latticeArea basis),
          densityParity (e.val + v.val) = densityParity (f.val - g'.val) ∧
          ∃ U : VectorMeasure (Torus basis) Plane, IsFiniteMeasure U.variation ∧
            (∀ ω : SmoothTorusOneForm basis,
              areaDensityBoundary ω.val ω.property e.val = vectorMeasureOneFormEval U ω.val) ∧
            ∃ D : SupportedLoopFamily (univ : Set (Torus basis)), D.Represents U ∧
              D.totalLength = U.variation.real univ ∧ r = D.totalLength + ‖v.val‖} := by
  rw [torusFillingFlatCost_eq_inf_indicator]
  congr 1
  ext r
  constructor
  · rintro ⟨g', hg, e, v, hFin, hParity, hCost⟩
    obtain ⟨U, hUf, hU⟩ := (torusAreaDensityPerimeter_ne_top_iff e.val).mp hFin
    let _ := hUf
    obtain ⟨D, hD, hLength⟩ :=
      exists_mass_additive_simpleLoopFamily_of_areaIndicatorBoundary e U hU
    refine ⟨g', hg, e, v, hParity, U, hUf, hU, D, hD, hLength, ?_⟩
    rw [hCost, hLength, torusAreaDensityPerimeter_eq_variation_univ e.val U hU, Measure.real_def]
  · rintro ⟨g', hg, e, v, hParity, U, hUf, hU, D, hD, hLength, hCost⟩
    let _ := hUf
    have hPerim := torusAreaDensityPerimeter_eq_variation_univ e.val U hU
    refine ⟨g', hg, e, v, hPerim.trans_ne (measure_ne_top _ _), hParity, ?_⟩
    rw [hCost, hLength, hPerim, Measure.real_def]

/-- Lengths of simple-loop families whose represented measure has even
winding and the specified parity class. -/
def torusEvenParityLoopLengths
    (σ : IndicatorFilling.ComplementQuotient (latticeArea basis)) : Set ℝ :=
  {r | ∃ U : VectorMeasure (Torus basis) Plane, IsFiniteMeasure U.variation ∧
    (∃ z : lattice basis, U univ = (2 : ℝ) • (z : Plane)) ∧
    HasTorusDensityParity U σ ∧
    ∃ D : SupportedLoopFamily (univ : Set (Torus basis)), D.Represents U ∧ r = D.totalLength}

/-- An indicator class has finite perimeter exactly when it is represented
by a summable simple-loop family of even winding. -/
theorem torusIndicatorClassPerimeter_ne_top_iff_loopLengths_nonempty
    (σ : IndicatorFilling.ComplementQuotient (latticeArea basis)) :
    torusIndicatorClassPerimeter σ ≠ ∞ ↔ (torusEvenParityLoopLengths σ).Nonempty := by
  obtain ⟨f, rfl⟩ := Quotient.mk''_surjective σ
  change torusAreaDensityPerimeter f.val ≠ ∞ ↔
    (torusEvenParityLoopLengths (IndicatorFilling.project (latticeArea basis) f)).Nonempty
  constructor
  · intro h
    obtain ⟨U, hUf, hU⟩ := (torusAreaDensityPerimeter_ne_top_iff f.val).mp h
    let _ := hUf
    obtain ⟨D, hD, _⟩ := exists_mass_additive_simpleLoopFamily_of_areaIndicatorBoundary f U hU
    have hRep := (isTorusDensityRepresentative_of_indicatorBoundary f U hU).1
    exact ⟨D.totalLength, U, hUf, hRep.evenLabel, hRep.parity, D, hD, rfl⟩
  · rintro ⟨r, U, hUf, ⟨z, hz⟩, hU, D, hD, hLength⟩
    let _ := hUf
    obtain ⟨W, hWf, hW, _⟩ := exists_parityFilling_boundary_of_even_label U z hz f hU
    exact (torusAreaDensityPerimeter_ne_top_iff f.val).mpr ⟨W, hWf, hW⟩

/-- The perimeter of a finite indicator class is the attained minimum
among summable simple-loop representatives at even winding. -/
theorem isLeast_torusEvenParityLoopLengths
    (σ : IndicatorFilling.ComplementQuotient (latticeArea basis))
    (hFin : torusIndicatorClassPerimeter σ ≠ ∞) :
    IsLeast (torusEvenParityLoopLengths σ) (torusIndicatorClassPerimeter σ).toReal := by
  obtain ⟨f, rfl⟩ := Quotient.mk''_surjective σ
  change torusAreaDensityPerimeter f.val ≠ ∞ at hFin
  obtain ⟨W, hWf, hW⟩ := (torusAreaDensityPerimeter_ne_top_iff f.val).mp hFin
  let _ := hWf
  have hPerim := torusAreaDensityPerimeter_eq_variation_univ f.val W hW
  have hRep := (isTorusDensityRepresentative_of_indicatorBoundary f W hW).1
  obtain ⟨D, hD, hLength⟩ := exists_mass_additive_simpleLoopFamily_of_areaIndicatorBoundary f W hW
  constructor
  · refine ⟨W, hWf, hRep.evenLabel, hRep.parity, D, hD, ?_⟩
    change (torusAreaDensityPerimeter f.val).toReal = D.totalLength
    rw [hLength, hPerim, Measure.real_def]
  · rintro r ⟨U, hUf, ⟨z, hz⟩, hU, E, hE, rfl⟩
    let _ := hUf
    have hMin := parityFilling_boundaryMass_le_of_even_label U W z hz f hU hW
    have hSum : Measure.sum (fun j => (E.loopMeasure j).variation) univ =
        ENNReal.ofReal E.totalLength := by
      rw [Measure.sum_apply _ MeasurableSet.univ, SupportedLoopFamily.totalLength,
        ENNReal.ofReal_tsum_of_nonneg E.length_nonneg E.summableLength]
      apply tsum_congr
      intro j
      rw [SupportedLoopFamily.length, ← E.variation_loopMeasure_univ]
      exact (ENNReal.ofReal_toReal (E.variation_loopMeasure_lt_top j).ne).symm
    have hBound := SupportedLoopFamily.variation_le_sum_of_represents hE univ
    rw [hSum] at hBound
    have hLength₀ : 0 ≤ E.totalLength := tsum_nonneg E.length_nonneg
    change (torusAreaDensityPerimeter f.val).toReal ≤ E.totalLength
    rw [hPerim, ← Measure.real_def]
    exact hMin.trans (by
      simpa only [Measure.real_def, ENNReal.toReal_ofReal hLength₀] using
        ENNReal.toReal_mono ENNReal.ofReal_ne_top hBound)

end MinMax.FlatTorus
