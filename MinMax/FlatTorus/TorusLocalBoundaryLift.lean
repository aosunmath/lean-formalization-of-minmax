import MinMax.FlatTorus.TorusLocalTestExtension
import MinMax.FlatTorus.PlanarBoundaryLocalization
import MinMax.FlatTorus.LocalSignedMeasure

/-!
# Local planar boundary measures for a torus density

A bounded torus density with finite distributional boundary lifts to a
finite planar boundary after cutting it off inside a covering sheet.
-/

namespace MinMax.FlatTorus

open Filter Function MeasureTheory Metric Set Topology

variable {basis : LatticeBasis}

/-- Equality against smooth one-forms supported in an open torus set
determines the restriction of the vector measure. -/
theorem torusVectorMeasure_restrict_eq_of_local_smooth_tests {V : Set (Torus basis)}
    (hV : IsOpen V) {U W : VectorMeasure (Torus basis) Plane}
    (hEq : ∀ ω : SmoothTorusOneForm basis, tsupport (fun q => ω.val q) ⊆ V →
      vectorMeasureOneFormEval U ω.val = vectorMeasureOneFormEval W ω.val) :
    U.restrict V = W.restrict V := by
  have hCoord (i : Fin 2) : (vectorMeasureCoordinate U i).restrict V =
      (vectorMeasureCoordinate W i).restrict V := by
    apply signedMeasure_restrict_eq_of_differentiableTests hV
    intro φ hφ hφSupp
    let π : Plane →L[ℝ] ℝ := PiLp.proj 2 (fun _ : Fin 2 => ℝ) i
    let ω : ContinuousOneForm basis := ⟨fun q => φ q • π, φ.continuous.smul continuous_const⟩
    have hd : ContDiff ℝ 1 (fun p : Plane => φ (p : Torus basis)) := hφ
    let η : SmoothTorusOneForm basis := ⟨ω, hd.smul contDiff_const⟩
    have hSupp : tsupport (fun q => η.val q) ⊆ V := by
      apply (closure_mono ?_).trans hφSupp
      intro q hq hz
      change φ q = 0 at hz
      exact hq (show φ q • π = 0 by rw [hz, zero_smul])
    have he (j : Fin 2) (q : Torus basis) : ω q (coordinateVector j) = if i = j then φ q else 0 := by
      fin_cases i <;> fin_cases j <;> simp [ω, π, coordinateVector]
    have h := hEq η hSupp
    change vectorMeasureOneFormEval U ω = vectorMeasureOneFormEval W ω at h
    unfold vectorMeasureOneFormEval at h
    simp_rw [he] at h
    fin_cases i <;> simpa using h
  apply VectorMeasure.ext
  intro E hE
  ext i
  rw [VectorMeasure.restrict_apply _ hV.measurableSet hE, VectorMeasure.restrict_apply _ hV.measurableSet hE]
  have h := congrArg (fun m : SignedMeasure (Torus basis) => m E) (hCoord i)
  simpa only [VectorMeasure.restrict_apply _ hV.measurableSet hE, vectorMeasureCoordinate_apply] using h

set_option maxHeartbeats 1300000 in
/-- A bounded torus density with a finite boundary has a finite planar
boundary after a smooth cutoff supported in an injective chart. -/
theorem exists_planarDensityBoundary_of_cutoff_torus_lift
    (u : Lp ℝ 1 (latticeArea basis)) (f : Torus basis → ℝ) (hf : Measurable f)
    (hBound : ∀ q, ‖f q‖ ≤ 1) (hu : u =ᵐ[latticeArea basis] f)
    (U : VectorMeasure (Torus basis) Plane) [IsFiniteMeasure U.variation]
    (hU : ∀ η : SmoothTorusOneForm basis, areaDensityBoundary η.val η.property u =
      vectorMeasureOneFormEval U η.val)
    (V : Set Plane) (hV : IsOpen V) (hFinite : (volume : Measure Plane) V ≠ ⊤)
    (hInj : InjOn (fun p : Plane => (p : Torus basis)) V)
    (χ : Plane → ℝ) (hχ : ContDiff ℝ 1 χ) (hχC : HasCompactSupport χ)
    (hχSupp : tsupport χ ⊆ V) (hχBound : ∀ p, |χ p| ≤ 1) :
    ∃ (v : Lp ℝ 1 (volume : Measure Plane)) (W : VectorMeasure Plane Plane),
      (∀ᵐ p ∂(volume : Measure Plane), v p = χ p * f (p : Torus basis)) ∧
      IsFiniteMeasure W.variation ∧ HasPlanarDensityBoundary v W := by
  let π (p : Plane) := (p : Torus basis)
  let F (p : Plane) := f (π p)
  let g := V.indicator F
  have hg : Integrable g volume := by
    apply (integrable_indicator_iff hV.measurableSet).mpr
    exact Measure.integrableOn_of_bounded hFinite
      (hf.comp QuotientAddGroup.continuous_mk.measurable).aestronglyMeasurable
      (Eventually.of_forall fun p => hBound (π p))
  let B := U.variation.real univ
  have hgBound (ω : Plane → Plane →L[ℝ] ℝ) (hω : ContDiff ℝ 1 ω) (hωC : HasCompactSupport ω)
      (hωSupp : tsupport ω ⊆ V) (hωNorm : ∀ p, ‖ω p‖ ≤ 1) :
      |∫ p, g p * planarExteriorDerivativeCoefficient ω p| ≤ B := by
    obtain ⟨η, _, _, hηNorm, hEval⟩ := exists_smoothTorusOneForm_eval_eq_local_cover_boundary
      V hV hFinite hInj ω hω hωC hωSupp 1 zero_le_one hωNorm u f hf hu
    have hAgree : (∫ p, g p * planarExteriorDerivativeCoefficient ω p) =
        ∫ p, F p * planarExteriorDerivativeCoefficient ω p := by
      apply integral_congr_ae
      filter_upwards with p
      by_cases hp : p ∈ V
      · rw [show g p = F p from indicator_of_mem hp _]
      · have hOff : p ∉ tsupport ω := fun h => hp (hωSupp h)
        have hDeriv : planarExteriorDerivativeCoefficient ω p = 0 := by
          rw [planarExteriorDerivativeCoefficient, (notMem_tsupport_iff_eventuallyEq.mp hOff).fderiv_eq]
          simp
        rw [hDeriv, mul_zero, mul_zero]
    rw [hAgree, ← hEval, hU η]
    simpa only [B, one_mul] using abs_vectorMeasureOneFormEval_le U η.val.continuous.measurable hηNorm
  obtain ⟨v, W, hv, hWfinite, hW⟩ := exists_planarDensityBoundary_of_local_test_bound_mul_cutoff
    g hg V B hgBound χ hχ hχC hχSupp hχBound
  refine ⟨v, W, ?_, hWfinite, hW⟩
  filter_upwards [hv] with p hp
  by_cases h : p ∈ V
  · rw [hp, show g p = F p from indicator_of_mem h _, mul_comm]
  · have hz : χ p = 0 := notMem_support.mp (fun h₀ => h (hχSupp (subset_tsupport χ h₀)))
    rw [hp, hz, mul_zero, zero_mul]

/-- A locally matching periodized density has the same torus boundary
measure on the open region of agreement. -/
theorem torusBoundary_restrict_eq_projectPlanarBoundary_of_ae_local_agreement
    (u : Lp ℝ 1 (latticeArea basis)) (U : VectorMeasure (Torus basis) Plane)
    (hU : ∀ η : SmoothTorusOneForm basis, areaDensityBoundary η.val η.property u =
      vectorMeasureOneFormEval U η.val)
    (v : Lp ℝ 1 (volume : Measure Plane)) (W : VectorMeasure Plane Plane) [IsFiniteMeasure W.variation]
    (hW : HasPlanarDensityBoundary v W) (R : ℝ)
    (hCompact : ∀ᵐ p ∂(volume : Measure Plane), p ∉ closedBall (0 : Plane) R → v p = 0)
    (V : Set (Torus basis)) (hV : IsOpen V)
    (hAgree : ∀ᵐ q ∂latticeArea basis, q ∈ V → u q = projectPlanarDensityL1 basis v q) :
    U.restrict V = (W.map (fun p : Plane => (p : Torus basis))).restrict V := by
  apply torusVectorMeasure_restrict_eq_of_local_smooth_tests hV
  intro ω hSupport
  rw [← hU ω, ← hW.project_eval hCompact ω.val ω.property, areaDensityBoundary_apply]
  apply integral_congr_ae
  filter_upwards [hAgree] with q hq
  by_cases h : q ∈ V
  · rw [hq h]
  · have hz : q ∉ tsupport (fun x => ω.val x) := fun hq => h (hSupport hq)
    rw [exteriorDerivativeCoefficient_eq_zero_off_tsupport ω.val hz, mul_zero, mul_zero]

end MinMax.FlatTorus
