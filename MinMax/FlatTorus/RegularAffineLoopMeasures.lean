import MinMax.FlatTorus.RegularAffineLoops
import MinMax.FlatTorus.RegularFourierLoopMeasures
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure

/-!
# The oriented length measure of a regular affine level

The tangent field orients each simple closed orbit. Its loop measure is
the unit tangent times length, and the disjoint carriers give exact mass
additivity across the whole level.
-/

namespace MinMax.FlatTorus

open Filter Function MeasureTheory Set
open scoped ENNReal NNReal Topology unitInterval

variable {basis : LatticeBasis} {P : LatticePolygon basis}

/-- The oriented length measure of an affine level. -/
noncomputable def affineLevelVectorMeasure (f : P.continuousRealFourierSpace)
    (ℓ : Plane →L[ℝ] ℝ) (hℓ : IsLatticeIntegral basis ℓ) (s : ℝ) : VectorMeasure (Torus basis) Plane :=
  ((μH[1] : Measure (Torus basis)).restrict (affineFourierLevel f ℓ hℓ s)).withDensityᵥ
    (affineTangentField f ℓ hℓ s)

theorem integrable_affineTangentField_on_level (f : P.continuousRealFourierSpace)
    (ℓ : Plane →L[ℝ] ℝ) (hℓ : IsLatticeIntegral basis ℓ) {s : ℝ}
    (hs : IsRegularAffineFourierPhase f ℓ s) : Integrable (affineTangentField f ℓ hℓ s)
      ((μH[1] : Measure (Torus basis)).restrict (affineFourierLevel f ℓ hℓ s)) := by
  let ν := (μH[1] : Measure (Torus basis)).restrict (affineFourierLevel f ℓ hℓ s)
  let _ : IsFiniteMeasure ν := ⟨by
    rw [Measure.restrict_apply MeasurableSet.univ, univ_inter]
    exact measure_hausdorff_regularAffineFourierLevel_lt_top f ℓ hℓ hs⟩
  exact Integrable.of_bound (continuous_affineTangentField f ℓ hℓ hs).aestronglyMeasurable 1
    (Eventually.of_forall (norm_affineTangentField_le f ℓ hℓ hs))

/-- The variation of the oriented level measure is its Hausdorff length. -/
theorem variation_affineLevelVectorMeasure (f : P.continuousRealFourierSpace)
    (ℓ : Plane →L[ℝ] ℝ) (hℓ : IsLatticeIntegral basis ℓ) {s : ℝ}
    (hs : IsRegularAffineFourierPhase f ℓ s) : (affineLevelVectorMeasure f ℓ hℓ s).variation =
      (μH[1] : Measure (Torus basis)).restrict (affineFourierLevel f ℓ hℓ s) := by
  let H := affineFourierLevel f ℓ hℓ s
  let ν := (μH[1] : Measure (Torus basis)).restrict H
  let T := affineTangentField f ℓ hℓ s
  have hH : MeasurableSet H := (isClosed_affineFourierLevel f ℓ hℓ s).measurableSet
  have hNorm : (fun q => ‖T q‖ₑ) =ᵐ[ν] fun _ => (1 : ℝ≥0∞) := by
    filter_upwards [ae_restrict_mem (μ := (μH[1] : Measure (Torus basis))) hH] with q hq
    rw [← ofReal_norm, norm_affineTangentField_of_mem_level f ℓ hℓ hs hq, ENNReal.ofReal_one]
  change (ν.withDensityᵥ T).variation = ν
  rw [Measure.variation_withDensityᵥ (integrable_affineTangentField_on_level f ℓ hℓ hs),
    withDensity_congr_ae hNorm]
  exact withDensity_one

/-- A simple affine orbit realizes the clockwise unit tangent as its loop measure. -/
theorem RegularAffineOrbit.exists_oriented_loop {f : P.continuousRealFourierSpace}
    {ℓ : Plane →L[ℝ] ℝ} {hℓ : IsLatticeIntegral basis ℓ} {s : ℝ}
    (o : RegularAffineOrbit f ℓ hℓ s) (hs : IsRegularAffineFourierPhase f ℓ s) :
    ∃ (x : Plane) (γ : Path (x : Torus basis) (x : Torus basis)) (K : ℝ≥0),
      LipschitzWith K γ ∧ InjOn γ {t : I | 0 < t.val ∧ t.val < 1} ∧ range γ = o.carrier ∧
      torusLoopVectorMeasure x γ = ((μH[1] : Measure (Torus basis)).restrict o.carrier).withDensityᵥ
        (affineTangentField f ℓ hℓ s) := by
  let B := o.period
  have hB : 0 < B := o.period_pos
  let φ (t : ℝ) := B * t
  let G := o.curve ∘ φ
  let Q (t : ℝ) : Torus basis := o.curve t
  have hD (t : ℝ) : HasDerivAt G (B • affineTangentField f ℓ hℓ s (G t : Torus basis)) t := by
    have hφ : HasDerivAt φ B t := by
      simpa only [mul_one] using (hasDerivAt_id' t).const_mul B
    exact (o.hasDerivAt_curve (φ t)).scomp t hφ
  have hEnd : (G 1 : Torus basis) = (G 0 : Torus basis) := by
    change Q (B * 1) = Q (B * 0)
    simpa only [mul_one, mul_zero, zero_add] using o.periodic_proj 0
  have hJ : InjOn (fun t : ℝ => (G t : Torus basis)) (Ioo 0 1) := by
    intro t ht u hu he
    have hInside (r : ℝ) (hr : r ∈ Ioo (0 : ℝ) 1) : φ r ∈ Ico 0 B :=
      ⟨mul_nonneg hB.le hr.1.le, by simpa only [mul_one] using mul_lt_mul_of_pos_left hr.2 hB⟩
    exact mul_left_cancel₀ hB.ne' (o.simple (hInside t ht) (hInside u hu) he)
  have hInterval : φ '' Icc (0 : ℝ) 1 = Icc 0 B := by
    ext t
    constructor
    · rintro ⟨u, hu, rfl⟩
      exact ⟨mul_nonneg hB.le hu.1, by simpa only [mul_one] using mul_le_mul_of_nonneg_left hu.2 hB.le⟩
    · intro ht
      refine ⟨t / B, ⟨div_nonneg ht.1 hB.le, (div_le_one hB).mpr ht.2⟩, ?_⟩
      exact mul_div_cancel₀ _ hB.ne'
  have hImage : (fun t : ℝ => (G t : Torus basis)) '' Icc 0 1 = o.carrier := by
    change (Q ∘ φ) '' Icc 0 1 = range Q
    rw [image_comp, hInterval]
    simpa only [zero_add] using o.periodic_proj.image_Icc hB 0
  exact exists_oriented_loop_of_constSpeedLift hB (continuous_affineTangentField f ℓ hℓ hs)
    (norm_affineTangentField_le f ℓ hℓ hs)
    (fun t => norm_affineTangentField_of_mem_level f ℓ hℓ hs (o.on_level (φ t)))
    hD hEnd hJ hImage ((o.hausdorffMeasure_carrier hs).trans_lt ENNReal.ofReal_lt_top)

set_option maxHeartbeats 800000 in
/-- The oriented measure of a regular affine level has a finite mass-additive
simple-loop representation. -/
theorem exists_finite_simpleLoopFamily_affineLevel (f : P.continuousRealFourierSpace)
    (ℓ : Plane →L[ℝ] ℝ) (hℓ : IsLatticeIntegral basis ℓ) {s : ℝ}
    (hs : IsRegularAffineFourierPhase f ℓ s) :
    ∃ D : SupportedLoopFamily (affineFourierLevel f ℓ hℓ s), Finite D.Index ∧
      D.Represents (affineLevelVectorMeasure f ℓ hℓ s) ∧
      D.totalLength = (affineLevelVectorMeasure f ℓ hℓ s).variation.real univ := by
  classical
  obtain ⟨J, hJ, o, hDisjoint, hUnion⟩ := exists_finite_disjoint_regularAffineOrbits f ℓ hℓ hs
  let _ : Fintype J := hJ
  choose x γ K hLip hInj hRange hVector using fun j => (o j).exists_oriented_loop hs
  let H := affineFourierLevel f ℓ hℓ s
  let D : SupportedLoopFamily H := ⟨J, inferInstance, fun j => (x j : Torus basis), γ, K, hLip, hInj,
    fun j => (hRange j).trans_subset (o j).carrier_subset_level, Summable.of_finite⟩
  let μ : Measure (Torus basis) := μH[1]
  let ν := μ.restrict H
  let νj (j : J) := μ.restrict (o j).carrier
  let T := affineTangentField f ℓ hℓ s
  have hν : ν = Measure.sum νj := by
    change μ.restrict (affineFourierLevel f ℓ hℓ s) = Measure.sum νj
    rw [← hUnion, Measure.restrict_iUnion hDisjoint (fun j => (o j).isCompact_carrier.measurableSet)]
  have hVar : (affineLevelVectorMeasure f ℓ hℓ s).variation = ν := variation_affineLevelVectorMeasure f ℓ hℓ hs
  have hD (j : J) : D.loopMeasure j = (νj j).withDensityᵥ T := by
    change torusPathVectorMeasure (D.initialLift j) (γ j) (D.initialLift_coe j) = _
    rw [torusPathVectorMeasure_eq_of_same_source _ (x j) (γ j) (D.initialLift_coe j) rfl]
    exact hVector j
  have hFinite : ν univ < ⊤ := by
    change (μ.restrict H) univ < ⊤
    rw [Measure.restrict_apply MeasurableSet.univ, univ_inter]
    exact measure_hausdorff_regularAffineFourierLevel_lt_top f ℓ hℓ hs
  have hT : Integrable T ν := integrable_affineTangentField_on_level f ℓ hℓ hs
  have hSub (j : J) : νj j ≤ ν := Measure.restrict_mono (o j).carrier_subset_level le_rfl
  refine ⟨D, inferInstanceAs (Finite J), ?_, ?_⟩
  · intro A hA
    have hI : Integrable T (Measure.sum (fun j => (νj j).restrict A)) := by
      rw [← Measure.restrict_sum _ hA, ← hν]
      exact hT.integrableOn
    have hInt := hasSum_integral_measure hI
    rw [← Measure.restrict_sum _ hA, ← hν] at hInt
    change HasSum (fun j => D.loopMeasure j A) ((ν.withDensityᵥ T) A)
    rw [withDensityᵥ_apply hT hA]
    simpa only [hD, withDensityᵥ_apply (hT.mono_measure (hSub _)) hA] using hInt
  · have hOne (j : J) : (D.loopMeasure j).variation = νj j := by
      change (torusPathVectorMeasure (D.initialLift j) (γ j) (D.initialLift_coe j)).variation = νj j
      rw [variation_torusPathVectorMeasure_eq_hausdorffMeasure _ _ _ (hLip j) (hInj j), hRange j]
    have hSum : (∑' j, (νj j) univ) = ν univ := by
      rw [hν, Measure.sum_apply _ MeasurableSet.univ]
    change (∑' j : J, (eVariationOn (D.loop j) univ).toReal) = (affineLevelVectorMeasure f ℓ hℓ s).variation.real univ
    simp_rw [← D.variation_loopMeasure_univ, hOne, hVar, Measure.real_def]
    rw [← ENNReal.tsum_toReal_eq (fun j => ((hSub j univ).trans_lt hFinite).ne), hSum]

end MinMax.FlatTorus
