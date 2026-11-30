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
/-- The cutoff density on an injective sheet has norm at most the original
norm. Its additional boundary mass is bounded by a multiple of that norm. -/
theorem exists_planarDensityBoundary_of_cutoff_torus_lift_le
    (u : Lp ℝ 1 (latticeArea basis)) (f : Torus basis → ℝ) (hf : Measurable f)
    (hBound : ∀ q, ‖f q‖ ≤ 1) (hu : u =ᵐ[latticeArea basis] f)
    (U : VectorMeasure (Torus basis) Plane) [IsFiniteMeasure U.variation]
    (hU : ∀ η : SmoothTorusOneForm basis, areaDensityBoundary η.val η.property u =
      vectorMeasureOneFormEval U η.val)
    (V : Set Plane) (hV : IsOpen V) (hFinite : (volume : Measure Plane) V ≠ ⊤)
    (hInj : InjOn (fun p : Plane => (p : Torus basis)) V)
    (χ : Plane → ℝ) (hχ : ContDiff ℝ 1 χ)
    (hχSupp : tsupport χ ⊆ V) (hχBound : ∀ p, |χ p| ≤ 1)
    (L : ℝ) (hL : ∀ p, ‖fderiv ℝ χ p‖ ≤ L) :
    ∃ (v : Lp ℝ 1 (volume : Measure Plane)) (W : VectorMeasure Plane Plane),
      (∀ᵐ p ∂(volume : Measure Plane), v p = χ p * f (p : Torus basis)) ∧
      IsFiniteMeasure W.variation ∧ HasPlanarDensityBoundary v W ∧
      ‖v‖ ≤ ‖u‖ ∧ W.variation.real univ ≤ U.variation.real univ + (2 * max L 0) * ‖u‖ := by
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
  have hgNorm : (∫ p, |g p|) ≤ ‖u‖ := by
    have hEq : (fun p => |g p|) = V.indicator (fun p => |f (π p)|) := by
      funext p
      by_cases h : p ∈ V
      · rw [indicator_of_mem h, show g p = f (π p) from indicator_of_mem h _]
      · rw [indicator_of_notMem h, show g p = 0 from indicator_of_notMem h _, abs_zero]
    have hπ : Measurable π := QuotientAddGroup.continuous_mk.measurable
    have hAbsMeas : Measurable (fun q => |f q|) := continuous_abs.measurable.comp hf
    have hMap := map_volume_restrict_torusProjection_of_injOn V hV.measurableSet hFinite hInj
    rw [hEq, integral_indicator hV.measurableSet,
      ← integral_map (μ := (volume : Measure Plane).restrict V) hπ.aemeasurable
        hAbsMeas.aestronglyMeasurable, hMap]
    have hAbs : (fun q => |u q|) =ᵐ[latticeArea basis] fun q => |f q| := hu.mono fun _ h => congrArg abs h
    exact (setIntegral_le_integral ((L1.integrable_coeFn u).abs.congr hAbs)
      (Eventually.of_forall fun _ => abs_nonneg _)).trans_eq (by
        rw [← integral_congr_ae hAbs, L1.norm_eq_integral_norm]
        simp only [Real.norm_eq_abs])
  obtain ⟨v, W, hv, hWfinite, hW, hMass⟩ := exists_planarDensityBoundary_of_local_test_bound_mul_cutoff_le
    g hg V B hgBound χ hχ hχSupp hχBound L hL
  refine ⟨v, W, ?_, hWfinite, hW, ?_, ?_⟩
  · filter_upwards [hv] with p hp
    by_cases h : p ∈ V
    · rw [hp, show g p = F p from indicator_of_mem h _, mul_comm]
    · have hz : χ p = 0 := notMem_support.mp (fun h₀ => h (hχSupp (subset_tsupport χ h₀)))
      rw [hp, hz, mul_zero, zero_mul]
  · rw [L1.norm_eq_integral_norm]
    refine (integral_mono_ae (L1.integrable_coeFn v).norm hg.abs ?_).trans hgNorm
    filter_upwards [hv] with p hp
    rw [hp, Real.norm_eq_abs, abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg _) (hχBound p)
  · exact hMass.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left hgNorm (by positivity)))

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
  obtain ⟨L, hL⟩ := (hχC.fderiv ℝ).exists_bound_of_continuous (hχ.continuous_fderiv one_ne_zero)
  obtain ⟨v, W, hv, hWfinite, hW, _, _⟩ := exists_planarDensityBoundary_of_cutoff_torus_lift_le
    u f hf hBound hu U hU V hV hFinite hInj χ hχ hχSupp hχBound L hL
  exact ⟨v, W, hv, hWfinite, hW⟩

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
