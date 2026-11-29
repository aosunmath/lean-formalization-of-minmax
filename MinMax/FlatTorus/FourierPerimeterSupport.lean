import MinMax.FlatTorus.FourierNoConcentration
import Mathlib.Analysis.Calculus.Deriv.Slope

/-!
# Nodal support of the Fourier perimeter measure

Multiplying a test by the square of the Fourier polynomial makes it and
its derivative vanish on the nodal set. The derivative paired with the
negative indicator is then the derivative of a periodic test, whose
integral vanishes. By uniform approximation the signed derivative
measures, and hence the perimeter measure, are carried by the nodal set.
-/

namespace MinMax.FlatTorus

open Filter MeasureTheory Set
open scoped ENNReal Topology

variable {basis : LatticeBasis}

private noncomputable def negativeSquare (r : ℝ) : ℝ := (min r 0) ^ 2

private theorem hasDerivAt_negativeSquare (r : ℝ) :
    HasDerivAt negativeSquare (2 * min r 0) r := by
  rcases lt_trichotomy r 0 with hr | rfl | hr
  · rw [min_eq_left hr.le]
    have h : HasDerivAt (fun s : ℝ => s ^ 2) (2 * r) r := by
      simpa using (hasDerivAt_id r).fun_pow 2
    apply h.congr_of_eventuallyEq
    filter_upwards [gt_mem_nhds hr] with s hs
    simp [negativeSquare, min_eq_left hs.le]
  · rw [min_self, mul_zero, hasDerivAt_iff_tendsto_slope]
    have heq : slope negativeSquare 0 =ᶠ[𝓝[≠] (0 : ℝ)] fun r : ℝ => min r 0 := by
      filter_upwards [self_mem_nhdsWithin (a := (0 : ℝ)) (s := {0}ᶜ)] with s hs
      have hs₀ : s ≠ 0 := hs
      rw [slope_def_field]
      by_cases h : s ≤ 0
      · simp only [negativeSquare, min_self, zero_pow (by decide : 2 ≠ 0), sub_zero,
          min_eq_left h]
        exact (div_eq_iff hs₀).mpr (sq s)
      · simp [negativeSquare, min_eq_right (le_of_not_ge h)]
    apply (tendsto_congr' heq).mpr
    have hc : Continuous (fun r : ℝ => min r 0) := continuous_id.min continuous_const
    simpa only [min_self] using
      (hc.continuousAt (x := 0)).tendsto.mono_left
        (nhdsWithin_le_nhds (s := ({0} : Set ℝ)ᶜ))
  · rw [min_eq_right hr.le, mul_zero]
    apply (hasDerivAt_const r (0 : ℝ)).congr_of_eventuallyEq
    filter_upwards [lt_mem_nhds hr] with s hs
    simp [negativeSquare, min_eq_right hs.le]

private theorem contDiff_negativeSquare : ContDiff ℝ 1 negativeSquare := by
  rw [contDiff_one_iff_deriv]
  refine ⟨fun r => (hasDerivAt_negativeSquare r).differentiableAt, ?_⟩
  have heq : deriv negativeSquare = fun r => 2 * min r 0 :=
    funext fun r => (hasDerivAt_negativeSquare r).deriv
  rw [heq]
  exact continuous_const.mul (continuous_id.min continuous_const)

private theorem integral_testDerivative_eq_zero (ψ : C(Torus basis, ℝ))
    (hψ : ψ ∈ differentiableTestAlgebra basis) (w : lattice basis) :
    ∫ x, testDerivative ψ x w ∂latticeArea basis = 0 := by
  let d : Torus basis → ℝ := fun x => testDerivative ψ x w
  let μ := latticeProbability basis
  let L : Torus basis × UnitAddCircle → Torus basis := fun p => p.1 + latticeLine basis w p.2
  have hd : Continuous d := (continuous_testDerivative hψ).clm_apply continuous_const
  have hL : Continuous L := continuous_fst.add
    ((continuous_latticeLine basis w).comp continuous_snd)
  have hint : Integrable (d ∘ L) (μ.prod (volume : Measure UnitAddCircle)) :=
    (hd.comp hL).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have haverage : (∫ x, d x ∂μ) = ∫ x, (∫ t : UnitAddCircle, d (L (x, t))) ∂μ := by
    change _ = ∫ x, (∫ t : UnitAddCircle, (d ∘ L) (x, t)) ∂μ
    rw [← integral_prod _ hint, integral_prod_symm _ hint]
    simp only [Function.comp_def, L, integral_add_right_eq_self]
    simp [Measure.real]
  have hline (x : Torus basis) : (∫ t : UnitAddCircle, d (L (x, t))) = 0 := by
    rw [← UnitAddCircle.intervalIntegral_preimage 0]
    have hc : Continuous (fun t : ℝ => d (L (x, (t : UnitAddCircle)))) :=
      hd.comp (continuous_const.add ((continuous_latticeLine basis w).comp
        (AddCircle.continuous_mk' 1)))
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun t _ => LatticePolygon.hasDerivAt_latticeLine_of_hasFDerivAt
        (hasFDerivAt_testDerivative hψ) w x t)
      (hc.intervalIntegrable _ _)]
    rw [← AddCircle.coe_add_period (1 : ℝ) (0 : ℝ), sub_self]
  change ∫ x, d x ∂latticeArea basis = 0
  rw [latticeArea, integral_smul_measure, haverage]
  simp [hline]

namespace LatticePolygon

variable (P : LatticePolygon basis)

private theorem continuousRealFourier_mem_differentiableTestAlgebra
    (f : P.continuousRealFourierSpace) : f.val ∈ differentiableTestAlgebra basis := by
  obtain ⟨g, hg⟩ := f.property
  rw [← hg]
  exact Complex.reCLM.contDiff.comp (P.contDiff_of_mem_fourierSpace g.val.property)

private theorem fourierDerivative_square_mul (f : P.continuousRealFourierSpace)
    (w : lattice basis) (ψ : C(Torus basis, ℝ)) :
    P.fourierDerivative f w (f.val ^ 2 * ψ) = 0 := by
  have hf := P.continuousRealFourier_mem_differentiableTestAlgebra f
  have hDense : DenseRange (Subtype.val : differentiableTestAlgebra basis → C(Torus basis, ℝ)) := by
    change Dense (range (Subtype.val : differentiableTestAlgebra basis → C(Torus basis, ℝ)))
    rw [Subtype.range_coe]
    exact dense_differentiableTestAlgebra basis
  refine isClosed_property hDense
    (p := fun ψ => P.fourierDerivative f w (f.val ^ 2 * ψ) = 0)
    (isClosed_eq ((P.fourierDerivative f w).continuous.comp
      (continuous_const.mul continuous_id)) continuous_const) ?_ ψ
  intro φ
  have hφ := φ.property
  let θ : C(Torus basis, ℝ) :=
    ⟨fun x => negativeSquare (f.val x) * φ.val x,
      (contDiff_negativeSquare.continuous.comp f.val.continuous).mul φ.val.continuous⟩
  have hθ : θ ∈ differentiableTestAlgebra basis :=
    (contDiff_negativeSquare.comp hf).mul hφ
  rw [P.fourierDerivative_apply_of_contDiff f w _ (mul_mem (pow_mem hf 2) hφ),
    ← integral_testDerivative_eq_zero θ hθ w]
  congr 1
  funext x
  obtain ⟨y, rfl⟩ : ∃ y : Plane, (y : Torus basis) = x := QuotientAddGroup.mk_surjective x
  have hdf := hasFDerivAt_testDerivative hf y
  have hdφ := hasFDerivAt_testDerivative hφ y
  have h₁ := (hdf.pow 2).mul hdφ
  have h₂ := ((hasDerivAt_negativeSquare (f.val (y : Torus basis))).comp_hasFDerivAt y hdf).mul hdφ
  rw [testDerivative_coe, testDerivative_coe]
  change negativeIndicator f.val (y : Torus basis) *
    fderiv ℝ ((fun z : Plane => f.val (z : Torus basis) ^ 2) *
      fun z : Plane => φ.val (z : Torus basis)) y w =
    fderiv ℝ ((negativeSquare ∘ fun z : Plane => f.val (z : Torus basis)) *
      fun z : Plane => φ.val (z : Torus basis)) y w
  rw [h₁.fderiv, h₂.fderiv]
  by_cases h : f.val (y : Torus basis) < 0
  · simp [negativeIndicator, h, min_eq_left h.le, negativeSquare, mul_assoc]
  · simp [negativeIndicator, h, min_eq_right (le_of_not_gt h), negativeSquare]

private theorem fourierDerivative_eq_zero_of_abs_le_square (f : P.continuousRealFourierSpace)
    (w : lattice basis) (ψ : C(Torus basis, ℝ)) (hψ : ∀ x, |ψ x| ≤ f.val x ^ 2) :
    P.fourierDerivative f w ψ = 0 := by
  let L := P.fourierDerivative f w
  let B := f.val ^ 2
  have hB (x : Torus basis) : 0 ≤ B x := sq_nonneg _
  by_contra h
  have hL : 0 < ‖L ψ‖ := norm_pos_iff.mpr h
  let ε := ‖L ψ‖ / (‖L‖ + 1)
  have hdenom : 0 < ‖L‖ + 1 := by positivity
  have hε : 0 < ε := div_pos hL hdenom
  have hden (x : Torus basis) : 0 < B x + ε := add_pos_of_nonneg_of_pos (hB x) hε
  let ψ' : C(Torus basis, ℝ) :=
    ⟨fun x => ψ x / (B x + ε),
      ψ.continuous.div (B.continuous.add continuous_const) (fun x => (hden x).ne')⟩
  have herror : ‖ψ - B * ψ'‖ ≤ ε := by
    apply (ContinuousMap.norm_le _ hε.le).mpr
    intro x
    change ‖ψ x - B x * (ψ x / (B x + ε))‖ ≤ ε
    have heq : ψ x - B x * (ψ x / (B x + ε)) = ψ x * ε / (B x + ε) := by
      field_simp [(hden x).ne']
      ring
    rw [heq, Real.norm_eq_abs, abs_div, abs_mul, abs_of_pos hε, abs_of_pos (hden x)]
    apply (div_le_iff₀ (hden x)).mpr
    calc
      _ ≤ B x * ε := mul_le_mul_of_nonneg_right (hψ x) hε.le
      _ ≤ _ := by nlinarith
  have hzero : L (B * ψ') = 0 := P.fourierDerivative_square_mul f w ψ'
  have hbound := L.le_opNorm (ψ - B * ψ')
  rw [map_sub, hzero, sub_zero] at hbound
  have hle := hbound.trans (mul_le_mul_of_nonneg_left herror (norm_nonneg L))
  have hεeq : ε * (‖L‖ + 1) = ‖L ψ‖ := div_mul_cancel₀ _ hdenom.ne'
  nlinarith

private theorem fourierSignedDerivative_variation_nodal_compl (f : P.continuousRealFourierSpace)
    (w : lattice basis) :
    (P.fourierSignedDerivative f w).variation {x | f.val x ≠ 0} = 0 := by
  let μ := (P.fourierSignedDerivative f w).variation
  let B := f.val ^ 2
  let _ : IsFiniteMeasure μ := ⟨
    (P.fourierSignedDerivative_variation_le f w).trans_lt ENNReal.ofReal_lt_top⟩
  have hB : 0 ≤ B := fun _ => sq_nonneg _
  have hle : ∫ x, B x ∂μ ≤ 0 := by
    apply integral_variation_signedRiesz_le (P.fourierDerivative f w) B hB
    intro ψ hψ
    exact (P.fourierDerivative_eq_zero_of_abs_le_square f w ψ hψ).le
  have hnonneg : ∀ x, 0 ≤ B x := hB
  have hint : Integrable B μ :=
    B.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hzero := (integral_eq_zero_iff_of_nonneg hnonneg hint).mp
    (le_antisymm hle (integral_nonneg hnonneg))
  simpa only [B, μ, Pi.zero_apply, ContinuousMap.pow_apply, sq_eq_zero_iff]
    using (ae_iff.mp hzero)

/-- The Fourier perimeter measure vanishes off the Fourier nodal set. -/
theorem fourierPerimeterMeasure_nodal_compl (f : P.continuousRealFourierSpace) :
    P.fourierPerimeterMeasure f {x | f.val x ≠ 0} = 0 := by
  let s : Set (Torus basis) := {x | f.val x ≠ 0}
  have hs : MeasurableSet s :=
    (measurableSet_eq_fun f.val.continuous.measurable measurable_const).compl
  obtain ⟨C, _, hC⟩ := P.exists_fourierPerimeterMeasure_real_le_add_variations
  have h (i : Fin 2) :
      (P.fourierSignedDerivative f (basis i)).variation.real s = 0 := by
    rw [measureReal_def, ← show (latticeBasisVector basis i : Plane) = basis i from rfl,
      P.fourierSignedDerivative_variation_nodal_compl f (latticeBasisVector basis i)]
    simp
  have hbound := hC f s hs
  rw [h 0, h 1, add_zero, mul_zero, measureReal_def] at hbound
  exact ((ENNReal.toReal_eq_zero_iff _).mp (le_antisymm hbound ENNReal.toReal_nonneg)).resolve_right
    (measure_ne_top _ _)

end LatticePolygon
end MinMax.FlatTorus
