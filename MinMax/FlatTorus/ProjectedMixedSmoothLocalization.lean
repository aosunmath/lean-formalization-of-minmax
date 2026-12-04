import MinMax.FlatTorus.ProjectedMixedFlatCurrentChartFaithful
import MinMax.FlatTorus.TorusMetricCurrentFaithful
import MinMax.FlatTorus.TorusSmoothFormLocalization

/-! # Local smooth evaluation of mixed metric actions -/

namespace MinMax.FlatTorus

open MeasureTheory Set MinMax.MetricCurrent

variable {basis : LatticeBasis}

/-- Vanishing of the mixed action on smooth metric tests with coefficients
supported inside an open set implies vanishing on every smooth de Rham
one-form supported there. -/
theorem mixedDeRhamEval_eq_zero_of_local_metricTests
    (U : Set (Torus basis)) (hU : IsOpen U) (R : TorusIntegerRectifiableOne basis)
    (u : Lp ℝ 1 (latticeArea basis))
    (hTests : ∀ (f π : LipschitzTest (Torus basis)),
      ContDiff ℝ 1 (fun p : Plane => f (p : Torus basis)) →
      ContDiff ℝ 2 (fun p : Plane => π (p : Torus basis)) →
      tsupport (fun x => f x) ⊆ U →
      R.metricOneCurrent.action f π + torusDensityCurrentAction u (LipschitzTest.const 1) f π = 0)
    (η : SmoothTorusOneForm basis) (hη : tsupport (fun q => η.val q) ⊆ U) :
    vectorMeasureOneFormEval R.toVectorMeasure η.val + areaDensityBoundary η.val η.property u = 0 := by
  classical
  have hCompact : IsCompact (tsupport (fun q => η.val q)) := isClosed_closure.isCompact
  obtain ⟨χ, hχ, hSupport, hOne, _⟩ := exists_differentiableCutoff hCompact hU hη
  obtain ⟨W, hW, hSum⟩ := exists_sum_smoothBoundaryOneForms η
  choose f π hf hπ hPair using hW
  have hχ' : ContDiff ℝ 1 (fun p : Plane => χ (p : Torus basis)) := hχ
  have hLip (i : Fin 2 × Fin 2) : ∃ F : LipschitzTest (Torus basis),
      F.toFun = fun q => χ q * f i q := by
    obtain ⟨K, hK⟩ := exists_lipschitzWith_periodicLift (F := fun q => χ q * f i q) (hχ'.mul (hf i))
    exact ⟨⟨_, K, lipschitzWith_of_torusLift _ hK⟩, rfl⟩
  choose F hF using hLip
  have hFSmooth (i : Fin 2 × Fin 2) : ContDiff ℝ 1 (fun p : Plane => F i (p : Torus basis)) := by
    rw [hF i]
    exact hχ'.mul (hf i)
  have hFSupp (i : Fin 2 × Fin 2) : tsupport (fun q => F i q) ⊆ U := by
    change tsupport (F i).toFun ⊆ U
    rw [hF i]
    exact tsupport_mul_subset_left.trans hSupport
  let A (i : Fin 2 × Fin 2) : SmoothTorusOneForm basis :=
    ⟨smoothBoundaryOneForm ⟨F i, (F i).lipschitzWith.continuous⟩
      ⟨π i, (π i).lipschitzWith.continuous⟩ (hπ i),
      contDiff_smoothBoundaryOneForm _ _ (hFSmooth i) (hπ i)⟩
  have hAEval (i : Fin 2 × Fin 2) (q : Torus basis) (z : Plane) :
      (A i).val q z = χ q * (W i).val q z := by
    rw [hPair i]
    change (F i).toFun q * testDerivative (π i) q z = χ q * ((f i).toFun q * testDerivative (π i) q z)
    rw [hF i, mul_assoc]
  have hNewSum : (∑ i, (A i).val) = η.val := by
    ext q z
    simp only [ContinuousMap.sum_apply, sum_apply, hAEval, ← Finset.mul_sum]
    have h := congrArg (fun ω : ContinuousOneForm basis => ω q z) hSum
    simp only [ContinuousMap.sum_apply, sum_apply] at h
    rw [h]
    by_cases hq : η.val q = 0
    · simp [hq]
    · have hχq : χ q = 1 := hOne (subset_tsupport _ hq)
      rw [hχq, one_mul]
  have hSumR : vectorMeasureOneFormEval R.toVectorMeasure η.val =
      ∑ i, vectorMeasureOneFormEval R.toVectorMeasure (A i).val := by
    change vectorMeasureOneFormFunctional R.toVectorMeasure η.val =
      ∑ i, vectorMeasureOneFormFunctional R.toVectorMeasure (A i).val
    rw [← hNewSum, map_sum]
  rw [hSumR, areaDensityBoundary_eq_sum_of_form_sum u Finset.univ η A hNewSum, ← Finset.sum_add_distrib]
  apply Finset.sum_eq_zero
  intro i _
  exact (mixedMetricFlatAction_eq_smoothBoundaryOneFormEval R u (F i) (π i)
    (hFSmooth i) (hπ i)).symm.trans (hTests (F i) (π i) (hFSmooth i) (hπ i) (hFSupp i))

end MinMax.FlatTorus
