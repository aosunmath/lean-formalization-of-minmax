import MinMax.FlatTorus.TorusSmoothFormLocalization
import MinMax.FlatTorus.TorusDensityPerimeter

/-!
# Finite distributional boundary from local bounds

A finite smooth partition of unity preserves the unit test bound on each
summand. Local distributional perimeter bounds therefore give a finite
vector-measure boundary on the whole flat torus.
-/

namespace MinMax.FlatTorus

open MeasureTheory Set
open scoped ENNReal

variable {basis : LatticeBasis}

/-- Local boundedness on smoothly supported one-forms implies a finite
boundary on the flat torus. -/
theorem exists_torusAreaDensityBoundary_of_local_test_bounds
    (u : Lp ℝ 1 (latticeArea basis))
    (hLocal : ∀ q : Torus basis, ∃ U : Set (Torus basis), IsOpen U ∧ q ∈ U ∧
      ∃ B : ℝ, 0 ≤ B ∧ ∀ ω : SmoothTorusOneForm basis, tsupport (fun x => ω.val x) ⊆ U →
        (∀ x, ‖ω.val x‖ ≤ 1) → |areaDensityBoundary ω.val ω.property u| ≤ B) :
    ∃ W : VectorMeasure (Torus basis) Plane, IsFiniteMeasure W.variation ∧
      ∀ ω : SmoothTorusOneForm basis, areaDensityBoundary ω.val ω.property u =
        vectorMeasureOneFormEval W ω.val := by
  classical
  choose U hOpen hMem B _ hBound using hLocal
  obtain ⟨s, hCover⟩ := exists_uniform_sum_supported_smoothTorusOneForms U hOpen hMem
  let C := ∑ q ∈ s, B q
  have hTest (ω : SmoothTorusOneForm basis) (hUnit : ∀ x, ‖ω.val x‖ ≤ 1) :
      |areaDensityBoundary ω.val ω.property u| ≤ C := by
    obtain ⟨η, hSupport, hNorm, hSum⟩ := hCover ω
    have hω : ‖ω.val‖ ≤ 1 := (ContinuousMap.norm_le _ zero_le_one).mpr hUnit
    rw [areaDensityBoundary_eq_sum_of_form_sum u s ω η hSum]
    calc
      _ ≤ ∑ q ∈ s, |areaDensityBoundary (η q).val (η q).property u| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ C := Finset.sum_le_sum fun q hq => hBound q (η q) (hSupport q hq)
        (fun x => ((η q).val.norm_coe_le_norm x).trans ((hNorm q hq).trans hω))
  have hPerimeter : torusAreaDensityPerimeter u ≤ ENNReal.ofReal C :=
    iSup_le fun ω => ENNReal.ofReal_le_ofReal (hTest ω.val ω.property)
  exact (torusAreaDensityPerimeter_ne_top_iff u).mp
    (ne_top_of_le_ne_top ENNReal.ofReal_ne_top hPerimeter)

end MinMax.FlatTorus
