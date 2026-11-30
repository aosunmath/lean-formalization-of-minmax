import MinMax.FlatTorus.SpliceParity
import MinMax.FlatTorus.TorusLocalBoundaryLift
import MinMax.FlatTorus.TorusSpliceCutoffs

/-!
# Local variation after a hard splice

The original boundaries determine the variation on the two open sides
of a cut. If they give the frontier zero mass, the cutoff estimate
bounds the mass on the frontier of the new boundary.
-/

namespace MinMax.FlatTorus

open Filter MeasureTheory Set Topology
open scoped ENNReal

variable {basis : LatticeBasis}

theorem torusBoundary_restrict_eq_of_ae_local_agreement
    (u v : Lp ℝ 1 (latticeArea basis)) (U V : VectorMeasure (Torus basis) Plane)
    (hU : ∀ ω : SmoothTorusOneForm basis, areaDensityBoundary ω.val ω.property u =
      vectorMeasureOneFormEval U ω.val)
    (hV : ∀ ω : SmoothTorusOneForm basis, areaDensityBoundary ω.val ω.property v =
      vectorMeasureOneFormEval V ω.val)
    {O : Set (Torus basis)} (hO : IsOpen O)
    (hAgree : ∀ᵐ q ∂latticeArea basis, q ∈ O → u q = v q) :
    U.restrict O = V.restrict O := by
  apply torusVectorMeasure_restrict_eq_of_local_smooth_tests hO
  intro ω hSupport
  rw [← hU ω, ← hV ω]
  simp only [areaDensityBoundary_apply]
  apply integral_congr_ae
  filter_upwards [hAgree] with x hx
  by_cases h : x ∈ O
  · rw [hx h]
  · rw [exteriorDerivativeCoefficient_eq_zero_off_tsupport ω.val (fun hs => h (hSupport hs)),
      mul_zero, mul_zero]

set_option maxHeartbeats 1200000 in
/-- If the two endpoints give the cut frontier zero mass, the splice's
variation there is at most twice the weighted cutoff cost. On any set,
the splice variation is bounded by the two original variations plus
that interface cost. -/
theorem exists_torusBoundary_splice_with_local_variation_bound
    (u v : Lp ℝ 1 (latticeArea basis)) (U V : VectorMeasure (Torus basis) Plane)
    [IsFiniteMeasure U.variation] [IsFiniteMeasure V.variation]
    (hU : ∀ ω : SmoothTorusOneForm basis, areaDensityBoundary ω.val ω.property u =
      vectorMeasureOneFormEval U ω.val)
    (hV : ∀ ω : SmoothTorusOneForm basis, areaDensityBoundary ω.val ω.property v =
      vectorMeasureOneFormEval V ω.val)
    (S : Set (Torus basis)) (hS : MeasurableSet S) {C : ℝ} (hC : 0 ≤ C)
    (hCut : HasTorusSpliceCutoffs (fun x => |v x - u x|) S C)
    (hUFront : U.variation (frontier S) = 0) (hVFront : V.variation (frontier S) = 0) :
    ∃ W : VectorMeasure (Torus basis) Plane, IsFiniteMeasure W.variation ∧
      (∀ ω : SmoothTorusOneForm basis, areaDensityBoundary ω.val ω.property (densitySplice S hS u v) =
        vectorMeasureOneFormEval W ω.val) ∧
      W.variation (frontier S) ≤ ENNReal.ofReal (2 * C) ∧
      ∀ E, W.variation E ≤ U.variation E + V.variation E + ENNReal.ofReal (2 * C) := by
  classical
  let w := densitySplice S hS u v
  have hMass := hCut.perimeter_le u v U V hU hV hS
  obtain ⟨W, hWfin, hW⟩ := (torusAreaDensityPerimeter_ne_top_iff w).mp
    (ne_top_of_le_ne_top ENNReal.ofReal_ne_top hMass)
  let _ := hWfin
  have hWin : W.variation.restrict (interior S) = V.variation.restrict (interior S) := by
    have hEq := torusBoundary_restrict_eq_of_ae_local_agreement w v W V hW hV
      (O := interior S) isOpen_interior (by
      filter_upwards [coeFn_densitySplice_ite S hS u v] with x hx hxS
      change densitySplice S hS u v x = v x
      rw [hx, ite_eq_left (interior_subset hxS)])
    simpa only [VectorMeasure.variation_restrict isOpen_interior.measurableSet]
      using congrArg VectorMeasure.variation hEq
  have hWout : W.variation.restrict (interior Sᶜ) = U.variation.restrict (interior Sᶜ) := by
    have hEq := torusBoundary_restrict_eq_of_ae_local_agreement w u W U hW hU
      (O := interior Sᶜ) isOpen_interior (by
      filter_upwards [coeFn_densitySplice_ite S hS u v] with x hx hxS
      change densitySplice S hS u v x = u x
      rw [hx, ite_eq_right (interior_subset hxS)])
    have hM : MeasurableSet (interior Sᶜ) := isOpen_interior.measurableSet
    rw [← VectorMeasure.variation_restrict hM, ← VectorMeasure.variation_restrict hM, hEq]
  let O := interior S ∪ interior Sᶜ
  have hO : MeasurableSet O := (isOpen_interior.union isOpen_interior).measurableSet
  have hDis : Disjoint (interior S) (interior Sᶜ) := disjoint_compl_right.mono interior_subset interior_subset
  have hOc : Oᶜ = frontier S := by
    change (interior S ∪ interior Sᶜ)ᶜ = _
    rw [← compl_frontier_eq_union_interior, compl_compl]
  have hVint : V.variation.real (interior S) = V.variation.real S := by
    rw [← self_sdiff_frontier]
    exact measureReal_congr (sdiff_null_ae_eq_self hVFront)
  have hUint : U.variation.real (interior Sᶜ) = U.variation.real Sᶜ := by
    rw [← self_sdiff_frontier, frontier_compl]
    exact measureReal_congr (sdiff_null_ae_eq_self hUFront)
  have hWregions : W.variation.real O = V.variation.real S + U.variation.real Sᶜ := by
    have hIn := congrArg (fun m : Measure (Torus basis) => m.real univ) hWin
    have hOut := congrArg (fun m : Measure (Torus basis) => m.real univ) hWout
    simp only [measureReal_restrict_apply MeasurableSet.univ, univ_inter] at hIn hOut
    change W.variation.real (interior S ∪ interior Sᶜ) = _
    rw [measureReal_union hDis (isOpen_interior.measurableSet), hIn, hOut, hVint, hUint]
  rw [torusAreaDensityPerimeter_eq_variation_univ w W hW] at hMass
  have hReal := ENNReal.toReal_mono ENNReal.ofReal_ne_top hMass
  rw [ENNReal.toReal_ofReal (by positivity : 0 ≤ U.variation.real Sᶜ + V.variation.real S + 2 * C)] at hReal
  have hFront : W.variation (frontier S) ≤ ENNReal.ofReal (2 * C) := by
    rw [← ENNReal.ofReal_toReal (measure_ne_top W.variation (frontier S))]
    apply ENNReal.ofReal_le_ofReal
    change W.variation.real (frontier S) ≤ 2 * C
    change W.variation.real univ ≤ U.variation.real Sᶜ + V.variation.real S + 2 * C at hReal
    rw [← hOc, measureReal_compl hO, hWregions]
    linarith only [hReal]
  refine ⟨W, hWfin, hW, hFront, fun E => ?_⟩
  have hDom : W.variation ≤ U.variation + V.variation + W.variation.restrict (frontier S) := by
    calc
      W.variation = W.variation.restrict O + W.variation.restrict (frontier S) := by
        rw [← hOc, Measure.restrict_add_restrict_compl hO]
      _ = U.variation.restrict (interior Sᶜ) + V.variation.restrict (interior S) +
        W.variation.restrict (frontier S) := by
          change W.variation.restrict (interior S ∪ interior Sᶜ) + _ = _
          rw [Measure.restrict_union hDis isOpen_interior.measurableSet, hWin, hWout,
            add_comm (V.variation.restrict (interior S)) (U.variation.restrict (interior Sᶜ))]
      _ ≤ _ := add_le_add (add_le_add Measure.restrict_le_self Measure.restrict_le_self) le_rfl
  apply ((Measure.le_iff'.mp hDom) E).trans
  rw [Measure.add_apply, Measure.add_apply]
  apply add_le_add le_rfl
  exact (measure_mono (subset_univ E)).trans
    (by rwa [Measure.restrict_apply_univ])

end MinMax.FlatTorus
