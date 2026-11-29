import MinMax.FlatTorus.RegularFourierLoopMeasures
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure

/-!
# Mass-additive loop families for regular Fourier boundaries

The oriented loop measures on the finite disjoint orbits sum to the
sublevel boundary. Their lengths sum exactly to the variation of that
boundary.
-/

namespace MinMax.FlatTorus

open Filter Function MeasureTheory Set
open scoped ENNReal NNReal Topology unitInterval

variable {basis : LatticeBasis} {P : LatticePolygon basis}

set_option maxHeartbeats 800000 in
/-- A regular Fourier sublevel boundary admits a finite mass-additive simple-loop representation. -/
theorem exists_finite_simpleLoopFamily_fourierBoundary
    (f : P.continuousRealFourierSpace) (hs : IsRegularFourierLevel f 0) :
    ∃ D : SupportedLoopFamily {x | f.val x = 0}, Finite D.Index ∧
      D.Represents (P.fourierBoundaryVectorMeasure f) ∧
      D.totalLength = (P.fourierBoundaryVectorMeasure f).variation.real univ := by
  classical
  obtain ⟨J, hJ, o, hDisjoint, hUnion⟩ := exists_finite_disjoint_regularFourierOrbits f hs
  let _ : Fintype J := hJ
  choose x γ K hLip hInj hRange hVector using fun j => (o j).exists_oriented_loop hs
  let H := {x : Torus basis | f.val x = 0}
  let D : SupportedLoopFamily H := ⟨J, inferInstance, fun j => (x j : Torus basis), γ, K, hLip, hInj,
    fun j => (hRange j).trans_subset (o j).carrier_subset_level, Summable.of_finite⟩
  let μ : Measure (Torus basis) := μH[1]
  let ν := μ.restrict H
  let νj (j : J) := μ.restrict (o j).carrier
  let T (q : Torus basis) := -fourierTangentField f 0 q
  have hν : ν = Measure.sum νj := by
    change μ.restrict {x | f.val x = 0} = Measure.sum νj
    rw [← hUnion, Measure.restrict_iUnion hDisjoint (fun j => (o j).isCompact_carrier.measurableSet)]
  have hV : P.fourierBoundaryVectorMeasure f = ν.withDensityᵥ T :=
    fourierBoundaryVectorMeasure_eq_withDensity_regularLevel f hs
  have hVar : (P.fourierBoundaryVectorMeasure f).variation = ν :=
    variation_fourierBoundaryVectorMeasure_eq_hausdorff_regularLevel f hs
  have hD (j : J) : D.loopMeasure j = (νj j).withDensityᵥ T := by
    change torusPathVectorMeasure (D.initialLift j) (γ j) (D.initialLift_coe j) = _
    rw [torusPathVectorMeasure_eq_of_same_source _ (x j) (γ j) (D.initialLift_coe j) rfl]
    exact hVector j
  have hFinite : ν univ < ⊤ := by
    change (μ.restrict H) univ < ⊤
    rw [Measure.restrict_apply MeasurableSet.univ, univ_inter]
    exact measure_hausdorff_regularFourierLevel_lt_top f hs
  let _ : IsFiniteMeasure ν := ⟨hFinite⟩
  have hT : Integrable T ν := Integrable.of_bound (continuous_fourierTangentField f hs).neg.aestronglyMeasurable
    1 (Eventually.of_forall fun q => by simpa only [T, norm_neg] using norm_fourierTangentField_le f hs q)
  have hSub (j : J) : νj j ≤ ν := Measure.restrict_mono (o j).carrier_subset_level le_rfl
  refine ⟨D, inferInstanceAs (Finite J), ?_, ?_⟩
  · intro A hA
    have hI : Integrable T (Measure.sum (fun j => (νj j).restrict A)) := by
      rw [← Measure.restrict_sum _ hA, ← hν]
      exact hT.integrableOn
    have hInt := hasSum_integral_measure hI
    rw [← Measure.restrict_sum _ hA, ← hν] at hInt
    rw [hV, withDensityᵥ_apply hT hA]
    simpa only [hD, withDensityᵥ_apply (hT.mono_measure (hSub _)) hA] using hInt
  · have hOne (j : J) : (D.loopMeasure j).variation = νj j := by
      change (torusPathVectorMeasure (D.initialLift j) (γ j) (D.initialLift_coe j)).variation = νj j
      rw [variation_torusPathVectorMeasure_eq_hausdorffMeasure _ _ _ (hLip j) (hInj j), hRange j]
    have hSum : (∑' j, (νj j) univ) = ν univ := by
      rw [hν, Measure.sum_apply _ MeasurableSet.univ]
    change (∑' j : J, (eVariationOn (D.loop j) univ).toReal) = (P.fourierBoundaryVectorMeasure f).variation.real univ
    simp_rw [← D.variation_loopMeasure_univ, hOne, hVar, Measure.real_def]
    rw [← ENNReal.tsum_toReal_eq (fun j => ((hSub j univ).trans_lt hFinite).ne), hSum]

end MinMax.FlatTorus
