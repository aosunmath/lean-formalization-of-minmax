import MinMax.FlatTorus.TorusDirectionalCoarea

/-!
# Coarea for torus threshold boundaries

Angular integration of the directional inequalities gives the sharp
coarea bound for total variation, whenever the threshold boundaries
are represented by finite vector measures.
-/

namespace MinMax.FlatTorus

open Filter MeasureTheory Set
open scoped ENNReal

variable {basis : LatticeBasis}

private theorem lintegral_projected_boundaryMass
    (U : VectorMeasure (Torus basis) Plane) [IsFiniteMeasure U.variation] :
    (∫⁻ θ, ENNReal.ofReal ((vectorMeasureProjection (LatticePolygon.direction θ) U).variation.real univ)
      ∂(volume.restrict (Ioc 0 Real.pi))) = 2 * U.variation univ := by
  obtain ⟨g, hg, hI, hD, hN⟩ := exists_torusVectorMeasure_unitDensity U
  simp_rw [variation_vectorMeasureProjection_real_univ hD hI]
  let f (θ : ℝ) := projectionMass U.variation g (LatticePolygon.direction θ)
  have hf : IntervalIntegrable f volume 0 Real.pi := intervalIntegrable_projectionMass hg hN
  have hθ (θ : ℝ) : 0 ≤ f θ := integral_nonneg fun _ => abs_nonneg _
  change (∫⁻ θ, ENNReal.ofReal (f θ) ∂(volume.restrict (Ioc 0 Real.pi))) = _
  rw [← ofReal_integral_eq_lintegral_ofReal hf.1 (Eventually.of_forall hθ),
    ← intervalIntegral.integral_of_le Real.pi_pos.le]
  change ENNReal.ofReal (∫ θ in (0 : ℝ)..Real.pi,
    projectionMass U.variation g (LatticePolygon.direction θ)) = _
  rw [integral_projectionMass hg hN, ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2),
    ENNReal.ofReal_ofNat, measureReal_def, ENNReal.ofReal_toReal (measure_ne_top U.variation univ)]

set_option maxHeartbeats 2400000 in
/-- Integrating the directional coarea inequalities over the half-circle
gives the total variation inequality and measurability of the masses. -/
theorem torusCoarea_of_projected_boundaryMass (μ : Measure ℝ) [SFinite μ]
    (U : VectorMeasure (Torus basis) Plane) [IsFiniteMeasure U.variation]
    (W : ℝ → VectorMeasure (Torus basis) Plane) [∀ t, IsFiniteMeasure (W t).variation]
    (hMeas : Measurable (fun p : Plane × ℝ =>
      ENNReal.ofReal ((vectorMeasureProjection p.1 (W p.2)).variation.real univ)))
    (hBound : ∀ a : Plane, (∫⁻ t, ENNReal.ofReal ((vectorMeasureProjection a (W t)).variation.real univ) ∂μ) ≤
      ENNReal.ofReal ((vectorMeasureProjection a U).variation.real univ)) :
    Measurable (fun t => (W t).variation univ) ∧
      (∫⁻ t, (W t).variation univ ∂μ) ≤ U.variation univ := by
  let η := volume.restrict (Ioc 0 Real.pi)
  let A (p : Plane × ℝ) := ENNReal.ofReal ((vectorMeasureProjection p.1 (W p.2)).variation.real univ)
  let dir (p : ℝ × ℝ) := (LatticePolygon.direction p.1, p.2)
  let Q := A ∘ dir
  let P := Function.curry Q
  have hDirection : Measurable dir :=
    ((LatticePolygon.continuous_direction.comp continuous_fst).prodMk continuous_snd).measurable
  have hA : Measurable A := hMeas
  have hQ : Measurable Q := hA.comp hDirection
  have hP : Measurable (Function.uncurry P) := by
    change Measurable Q
    exact hQ
  have hMass (t : ℝ) : (∫⁻ θ, P θ t ∂η) = 2 * (W t).variation univ :=
    lintegral_projected_boundaryMass (W t)
  have hMeasMass : Measurable (fun t => (W t).variation univ) := by
    have hI : Measurable (fun t => ∫⁻ θ, P θ t ∂η) := hP.lintegral_prod_left'
    have hTwo : Measurable (fun _ : ℝ => (2 : ℝ≥0∞)⁻¹) := measurable_const
    have h : Measurable (fun t => (2 : ℝ≥0∞)⁻¹ * ∫⁻ θ, P θ t ∂η) := hTwo.mul hI
    simpa only [hMass, ENNReal.inv_mul_cancel_left two_ne_zero (by simp : (2 : ℝ≥0∞) ≠ ⊤)] using h
  refine ⟨hMeasMass, (ENNReal.mul_le_mul_iff_right two_ne_zero (by simp : (2 : ℝ≥0∞) ≠ ⊤)).mp ?_⟩
  rw [← lintegral_const_mul _ hMeasMass]
  calc
    _ = ∫⁻ t, (∫⁻ θ, P θ t ∂η) ∂μ := lintegral_congr fun t => (hMass t).symm
    _ = ∫⁻ θ, (∫⁻ t, P θ t ∂μ) ∂η :=
      (lintegral_lintegral_swap (μ := η) (ν := μ) (f := P) hP.aemeasurable).symm
    _ ≤ ∫⁻ θ, ENNReal.ofReal ((vectorMeasureProjection (LatticePolygon.direction θ) U).variation.real univ) ∂η :=
      lintegral_mono (μ := η) fun θ => hBound (LatticePolygon.direction θ)
    _ = _ := lintegral_projected_boundaryMass U

/-- The integral of the threshold boundary masses is at most the
boundary mass of the real density. The threshold mass is measurable. -/
theorem torusCoarea_of_thresholdBoundaries {f : Torus basis → ℝ} (hf : Measurable f)
    (u : Lp ℝ 1 (latticeProbability basis)) (hu : (⇑u : Torus basis → ℝ) =ᵐ[latticeProbability basis] f)
    (U : VectorMeasure (Torus basis) Plane) [IsFiniteMeasure U.variation]
    (hU : ∀ ω : SmoothTorusOneForm basis, densityBoundaryTrace basis u ω = vectorMeasureOneFormEval U ω.val)
    (w : ℝ → Lp ℝ 1 (latticeProbability basis))
    (hw : ∀ t, (⇑(w t) : Torus basis → ℝ) =ᵐ[latticeProbability basis] fun x => thresholdIndicator (f x) t)
    (W : ℝ → VectorMeasure (Torus basis) Plane) [∀ t, IsFiniteMeasure (W t).variation]
    (hW : ∀ t (ω : SmoothTorusOneForm basis), densityBoundaryTrace basis (w t) ω =
      vectorMeasureOneFormEval (W t) ω.val) :
    Measurable (fun t => (W t).variation univ) ∧
      (∫⁻ t, (W t).variation univ) ≤ U.variation univ := by
  obtain ⟨hMeas, hBound⟩ := torusDirectionalCoarea_of_thresholdBoundaries hf u hu U hU w hw W hW
  exact torusCoarea_of_projected_boundaryMass volume U W hMeas hBound

end MinMax.FlatTorus
