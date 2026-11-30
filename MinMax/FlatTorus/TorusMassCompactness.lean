import MinMax.FlatTorus.IndicatorMassMetric
import MinMax.FlatTorus.TorusIndicatorCompactness

/-!
# Lower semicontinuity and completeness of torus mass distance

The symmetric difference has lower semicontinuous perimeter in the two
flat arguments. A mass-Cauchy sequence has bounded perimeter on a tail.
Flat compactness gives a limit, and lower semicontinuity upgrades its
convergence to mass convergence.
-/

namespace MinMax.FlatTorus

open Filter MeasureTheory Set Topology
open scoped ENNReal

variable {basis : LatticeBasis}

/-- Symmetric-difference perimeter on all torus complement classes. -/
noncomputable def torusIndicatorExtendedMassDist
    (a b : IndicatorFilling.ComplementQuotient (latticeArea basis)) : ℝ≥0∞ :=
  Quotient.liftOn₂' a b torusFillingMassCost fun f g f' g' hf hg =>
    torusFillingMassCost_congr f g f' g' (Quotient.sound' hf) (Quotient.sound' hg)

/-- Symmetric-difference perimeter is lower semicontinuous in the two flat
arguments, including at infinite perimeter. -/
theorem lowerSemicontinuous_torusIndicatorExtendedMassDist :
    LowerSemicontinuous (fun a : IndicatorFilling.ComplementQuotient (latticeArea basis) ×
      IndicatorFilling.ComplementQuotient (latticeArea basis) =>
      torusIndicatorExtendedMassDist a.1 a.2) := by
  let μ := latticeArea basis
  have hμ : μ univ ≠ 0 := by
    rw [show μ univ = ENNReal.ofReal |signedLatticeArea basis| from latticeArea_univ basis,
      ENNReal.ofReal_ne_zero_iff]
    exact abs_pos.mpr (signedLatticeArea_ne_zero basis)
  let q := (IndicatorFilling.isAddQuotientCoveringMap_project μ hμ).isOpenQuotientMap
  let Q := (q.prodMap q).isQuotientMap
  apply lowerSemicontinuous_iff_isOpen_preimage.mpr
  intro c
  apply Q.isCoinducing.isOpen_preimage.mp
  change IsOpen ({a : IndicatorFilling μ × IndicatorFilling μ |
    c < torusAreaDensityPerimeter (densityParity (a.1.val - a.2.val))})
  have hDiff : Continuous (fun a : IndicatorFilling μ × IndicatorFilling μ =>
      densityParity (a.1.val - a.2.val)) :=
    lipschitzWith_densityParity.continuous.comp
      ((continuous_subtype_val.comp continuous_fst).sub (continuous_subtype_val.comp continuous_snd))
  exact (lowerSemicontinuous_torusAreaDensityPerimeter.comp hDiff).isOpen_preimage c

theorem torusIndicatorExtendedMassDist_eq_ofReal_massDist
    (a b : FinitePerimeterIndicatorClass basis) :
    torusIndicatorExtendedMassDist a.val b.val = ENNReal.ofReal (torusIndicatorMassDist a b) := by
  rcases a with ⟨a, ha⟩
  rcases b with ⟨b, hb⟩
  obtain ⟨f, rfl⟩ := Quotient.mk''_surjective a
  obtain ⟨g, rfl⟩ := Quotient.mk''_surjective b
  change torusFillingMassCost f g = ENNReal.ofReal (torusFillingMassCost f g).toReal
  exact (ENNReal.ofReal_toReal (torusFillingMassCost_ne_top f g ha hb)).symm

/-- The symmetric-difference mass metric is complete. -/
theorem completeSpace_torusIndicatorMassMetric :
    letI := torusIndicatorMassMetric (basis := basis)
    CompleteSpace (FinitePerimeterIndicatorClass basis) := by
  let _ := torusIndicatorMassMetric (basis := basis)
  let _ := torusIndicatorFlatMetric (basis := basis)
  apply Metric.complete_of_cauchySeq_tendsto
  intro u hU
  obtain ⟨N, hClose⟩ := Metric.cauchySeq_iff'.mp hU 1 zero_lt_one
  let B := torusFinitePerimeterClassPerimeter (u N) + 1
  have hB : 0 ≤ B := add_nonneg ENNReal.toReal_nonneg zero_le_one
  have hMassBound (n : ℕ) :
      torusIndicatorClassPerimeter (u (n + N)).val ≤ ENNReal.ofReal B := by
    rw [← ENNReal.ofReal_toReal (u (n + N)).property]
    apply ENNReal.ofReal_le_ofReal
    have hd : dist (u (n + N)) (u N) < 1 := hClose (n + N) (by omega)
    have hP := (abs_le.mp (abs_classPerimeter_sub_le_massDist (u (n + N)) (u N))).2
    change (torusIndicatorClassPerimeter (u (n + N)).val).toReal -
      torusFinitePerimeterClassPerimeter (u N) ≤ dist (u (n + N)) (u N) at hP
    dsimp [B]
    linarith only [hd, hP]
  obtain ⟨b, hb, k, hk, hLim⟩ :=
    (isCompact_torusIndicatorClasses_perimeter_le (basis := basis) hB).tendsto_subseq hMassBound
  let a : FinitePerimeterIndicatorClass basis :=
    ⟨b, ne_top_of_le_ne_top ENNReal.ofReal_ne_top hb⟩
  have hIndices : Tendsto (fun n => k n + N) atTop atTop :=
    tendsto_atTop_mono (fun n => by omega) hk.tendsto_atTop
  refine ⟨a, Metric.tendsto_atTop.mpr fun ε hε => ?_⟩
  obtain ⟨N', hCauchy⟩ := Metric.cauchySeq_iff.mp hU (ε / 2) (half_pos hε)
  refine ⟨N', fun n hn => ?_⟩
  have hClosed :=
    (lowerSemicontinuous_torusIndicatorExtendedMassDist (basis := basis)).isClosed_preimage
      (ENNReal.ofReal (ε / 2))
  have hLimitBound : torusIndicatorExtendedMassDist (u n).val a.val ≤ ENNReal.ofReal (ε / 2) := by
    apply hClosed.mem_of_tendsto (tendsto_const_nhds.prodMk_nhds hLim)
    filter_upwards [hIndices.eventually (eventually_ge_atTop N')] with j hj
    change torusIndicatorExtendedMassDist (u n).val (u (k j + N)).val ≤ ENNReal.ofReal (ε / 2)
    rw [torusIndicatorExtendedMassDist_eq_ofReal_massDist]
    exact ENNReal.ofReal_le_ofReal (hCauchy n hn (k j + N) hj).le
  rw [torusIndicatorExtendedMassDist_eq_ofReal_massDist] at hLimitBound
  have he := ENNReal.toReal_mono ENNReal.ofReal_ne_top hLimitBound
  change (ENNReal.ofReal (dist (u n) a)).toReal ≤ _ at he
  rw [ENNReal.toReal_ofReal dist_nonneg, ENNReal.toReal_ofReal (half_pos hε).le] at he
  exact he.trans_lt (half_lt_self hε)

end MinMax.FlatTorus
