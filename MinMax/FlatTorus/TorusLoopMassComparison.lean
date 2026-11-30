import MinMax.FlatTorus.TorusDensityRelaxation
import MinMax.FlatTorus.TorusEvenLoopCycles
import MinMax.FlatTorus.TorusFiniteLoopApproximation

/-!
# Comparing loop representatives in mass
-/

namespace MinMax.FlatTorus.TorusEvenLoopMeasure

open MeasureTheory Set
open scoped ENNReal

variable {basis : LatticeBasis}

/-- Passing from two even-winding loop measures to their parity classes
cannot increase the mass of their difference. -/
theorem massDist_toIndicatorClass_le_variation (U V : TorusEvenLoopMeasure basis) :
    torusIndicatorMassDist U.toIndicatorClass V.toIndicatorClass ≤
      (U.val - V.val).variation.real univ := by
  obtain ⟨a, ha, hClassA⟩ := U.parityClass_spec
  obtain ⟨b, hb, hClassB⟩ := V.parityClass_spec
  let W := U.val - V.val
  let _ := U.finiteVariation
  let _ := V.finiteVariation
  let : IsFiniteMeasure W.variation :=
    isFiniteMeasure_of_le (U.val.variation + V.val.variation) VectorMeasure.variation_sub_le
  have hRel : HasTorusRelativeDensity W (a - b) := by
    simpa only [Nat.cast_one, one_smul] using ha.nsmul_sub hb 1
  obtain ⟨zU, hzU⟩ := U.evenWinding
  obtain ⟨zV, hzV⟩ := V.evenWinding
  have hLabel : W univ = (2 : ℝ) • ((zU - zV : lattice basis) : Plane) := by
    rw [show W = U.val - V.val from rfl, sub_apply, hzU, hzV, Submodule.coe_sub, smul_sub]
  let f := densityParityFilling (a - b) hRel.1
  have hf : HasTorusDensityParity W (IndicatorFilling.project (latticeArea basis) f) :=
    ⟨a - b, hRel, rfl⟩
  obtain ⟨R, hRf, hR, hVar⟩ := exists_parityFilling_boundary_of_even_label W (zU - zV) hLabel f hf
  let _ := hRf
  have hParity : densityParity (densityParity a - densityParity b) = densityParity (a - b) := by
    obtain ⟨a', ha', hA⟩ := exists_integralDensity_parity_decomposition a ha.1
    obtain ⟨b', hb', hB⟩ := exists_integralDensity_parity_decomposition b hb.1
    have hShift : a - b - (2 : ℝ) • (a' - b') = densityParity a - densityParity b := by
      conv_lhs => rw [hA, hB, smul_sub]
      abel
    rw [← hShift]
    exact (densityParity_sub_two_smul _ _ hRel.1 (ae_integerDensity_sub ha' hb')).2
  change torusIndicatorMassDist U.toIndicatorClass V.toIndicatorClass ≤ W.variation.real univ
  unfold torusIndicatorMassDist
  rw [show U.toIndicatorClass.val = IndicatorFilling.project (latticeArea basis)
    (densityParityFilling a ha.1) from hClassA.symm,
    show V.toIndicatorClass.val = IndicatorFilling.project (latticeArea basis)
      (densityParityFilling b hb.1) from hClassB.symm]
  change (torusAreaDensityPerimeter (densityParity (densityParity a - densityParity b))).toReal ≤ _
  rw [hParity, show densityParity (a - b) = f.val from rfl,
    torusAreaDensityPerimeter_eq_variation_univ f.val R hR]
  exact ENNReal.toReal_mono (measure_ne_top W.variation univ) (hVar univ)

/-- Finite even-winding loop families approximate every finite-perimeter
indicator class in mass, with no increase in perimeter. -/
theorem exists_finiteLoopFamily_massApproximation (c : FinitePerimeterIndicatorClass basis)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ V : TorusEvenLoopMeasure basis,
      (∃ E : SupportedLoopFamily (univ : Set (Torus basis)), Finite E.Index ∧ E.Represents V.val) ∧
      torusIndicatorMassDist c V.toIndicatorClass < ε ∧
      torusFinitePerimeterClassPerimeter V.toIndicatorClass ≤ torusFinitePerimeterClassPerimeter c := by
  obtain ⟨U, hUf, hUZ, hU, D, hD, hLength⟩ :=
    (isLeast_torusEvenParityLoopLengths c.val c.property).1
  let U' : TorusEvenLoopMeasure basis := ⟨U, hUf, hUZ, D, hD⟩
  have hClass : U'.toIndicatorClass = c :=
    FinitePerimeterIndicatorClass.ext (hasTorusDensityParity_unique U'.parityClass_spec hU)
  obtain ⟨s, hZ, hApprox⟩ := D.exists_finite_truncation_variation_lt hD hε
  let T := ∑ j ∈ s, D.loopMeasure j
  have hTf := D.isFiniteMeasure_finset_sum_loopMeasure_variation s
  have hTZ : ∃ z : lattice basis, T univ = (2 : ℝ) • (z : Plane) := by
    simpa only [T, hZ] using hUZ
  let E := D.finiteSubfamily s
  have hE : E.Represents T := D.finiteSubfamily_represents s
  let V : TorusEvenLoopMeasure basis := ⟨T, hTf, hTZ, E, hE⟩
  have hFinite : Finite E.Index := by
    change Finite {j : D.Index // j ∈ s}
    infer_instance
  refine ⟨V, ⟨E, hFinite, hE⟩, ?_, ?_⟩
  · rw [← hClass]
    apply (U'.massDist_toIndicatorClass_le_variation V).trans_lt
    change ((U - T).variation univ).toReal < ε
    have h := (ENNReal.toReal_lt_toReal (ne_top_of_lt hApprox) ENNReal.ofReal_ne_top).mpr hApprox
    rwa [ENNReal.toReal_ofReal hε.le] at h
  · have hMin := (isLeast_torusEvenParityLoopLengths V.parityClass V.toIndicatorClass.property).2
    have hBound : torusFinitePerimeterClassPerimeter V.toIndicatorClass ≤ E.totalLength :=
      hMin ⟨T, hTf, hTZ, V.parityClass_spec, E, hE, rfl⟩
    refine hBound.trans ?_
    change (D.finiteSubfamily s).totalLength ≤ torusFinitePerimeterClassPerimeter c
    rw [D.finiteSubfamily_totalLength, torusFinitePerimeterClassPerimeter, hLength]
    exact D.summableLength.sum_le_tsum s fun j _ => D.length_nonneg j

end MinMax.FlatTorus.TorusEvenLoopMeasure
