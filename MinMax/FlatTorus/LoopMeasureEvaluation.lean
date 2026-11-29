import MinMax.FlatTorus.FourierPerimeter
import MinMax.FlatTorus.TorusLoopCurrent
import Mathlib.MeasureTheory.VectorMeasure.Decomposition.RadonNikodym
import Mathlib.MeasureTheory.VectorMeasure.Variation.SignedMeasure

/-!
# Cancellation of mass-summable measures against bounded tests

The sum of the variation measures dominates every summand. Taking the
Radon–Nikodym densities with respect to that common measure turns setwise
cancellation into cancellation in `L¹`.
-/

namespace MinMax.FlatTorus

open Filter MeasureTheory Set unitInterval
open scoped ENNReal NNReal

set_option maxHeartbeats 650000 in
/-- A mass-summable sum of signed measures commutes with evaluation on
a bounded measurable test. -/
theorem hasSum_integral_signedMeasure {J X : Type*} [Countable J] [MeasurableSpace X]
    (m : J → SignedMeasure X) (M : SignedMeasure X)
    (hMass : Summable fun j => (m j).variation.real univ)
    (hSum : ∀ s : Set X, MeasurableSet s → HasSum (fun j => m j s) (M s))
    {ψ : X → ℝ} (hψ : Measurable ψ) {A : ℝ} (hA : ∀ x, ‖ψ x‖ ≤ A) :
    HasSum (fun j => ∫ᵛ x, ψ x ∂<•m j) (∫ᵛ x, ψ x ∂<•M) := by
  let ν₀ := Measure.sum fun j => (m j).variation
  have hν₀fin : ν₀ univ < ∞ := by
    have he (j : J) : ENNReal.ofReal ((m j).variation.real univ) = (m j).variation univ := by
      rw [← SignedMeasure.totalVariation_eq_variation]
      exact ENNReal.ofReal_toReal (measure_ne_top _ _)
    rw [Measure.sum_apply _ MeasurableSet.univ]
    simp_rw [← he]
    rw [← ENNReal.ofReal_tsum_of_nonneg (f := fun j => (m j).variation.real univ)
      (fun _ => ENNReal.toReal_nonneg) hMass]
    exact ENNReal.ofReal_lt_top
  let : IsFiniteMeasure ν₀ := ⟨hν₀fin⟩
  let : IsFiniteMeasure M.variation := by
    rw [← SignedMeasure.totalVariation_eq_variation]
    infer_instance
  let ν := M.variation + ν₀
  let : IsFiniteMeasure ν := inferInstanceAs (IsFiniteMeasure (M.variation + ν₀))
  let g (N : SignedMeasure X) := N.rnDeriv ν
  have hg (N : SignedMeasure X) : Integrable (g N) ν := SignedMeasure.integrable_rnDeriv N ν
  have hν {N : SignedMeasure X} (hN : N.variation ≤ ν) : ν.withDensityᵥ (g N) = N := by
    apply SignedMeasure.withDensityᵥ_rnDeriv_eq
    rw [SignedMeasure.absolutelyContinuous_ennreal_iff, SignedMeasure.totalVariation_eq_variation]
    rw [show ν.toENNRealVectorMeasure.ennrealToMeasure = ν from VectorMeasure.equivMeasure.right_inv ν]
    exact hN.absolutelyContinuous
  have hνm (j : J) : ν.withDensityᵥ (g (m j)) = m j :=
    hν (Measure.le_add_left (Measure.le_sum (fun k => (m k).variation) j))
  have hνM : ν.withDensityᵥ (g M) = M := hν (Measure.le_add_right le_rfl)
  let u (j : J) : Lp ℝ 1 ν := (memLp_one_iff_integrable.mpr (hg (m j))).toLp (g (m j))
  have hu (j : J) : (⇑(u j) : X → ℝ) =ᵐ[ν] g (m j) := MemLp.coeFn_toLp _
  have hm (j : J) : ‖u j‖ = (m j).variation.real univ := by
    rw [L1.norm_eq_integral_norm, integral_congr_ae ((hu j).mono fun _ hx => congrArg norm hx)]
    calc
      _ = (ν.withDensityᵥ (g (m j))).variation.real univ := by
        rw [Measure.variation_withDensityᵥ (hg (m j)), Measure.real_def,
          withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
          ← ofReal_integral_norm_eq_lintegral_enorm (hg (m j)),
          ENNReal.toReal_ofReal (integral_nonneg fun _ => norm_nonneg _)]
      _ = _ := by rw [hνm j]
  have huSum : Summable u := Summable.of_norm (by simpa only [hm] using hMass)
  let U := ∑' j, u j
  have hU : (⇑U : X → ℝ) =ᵐ[ν] g M := by
    apply Integrable.ae_eq_of_forall_setIntegral_eq _ _ (L1.integrable_coeFn U) (hg M)
    intro s hs _
    let χ : X → ℝ := s.indicator fun _ => 1
    have hχ : Measurable χ := measurable_const.indicator hs
    have hχbound (x : X) : ‖χ x‖ ≤ 1 := by by_cases hx : x ∈ s <;> simp [χ, hx]
    let Λ := integralAgainstBoundedTest ν χ hχ.aestronglyMeasurable (Eventually.of_forall hχbound)
    have hEval (w : Lp ℝ 1 ν) : Λ w = ∫ x in s, w x ∂ν := by
      rw [integralAgainstBoundedTest_apply, ← integral_indicator hs]
      apply integral_congr_ae
      filter_upwards with x
      by_cases hx : x ∈ s <;> simp [χ, hx]
    have hEval_u (j : J) : Λ (u j) = m j s := by
      rw [hEval, setIntegral_congr_ae hs ((hu j).mono fun _ hx _ => hx),
        ← withDensityᵥ_apply (hg (m j)) hs, hνm j]
    rw [← hEval U, ← withDensityᵥ_apply (hg M) hs, hνM]
    exact (huSum.hasSum.mapL Λ).unique (by simpa only [hEval_u] using hSum s hs)
  let Λ := integralAgainstBoundedTest ν ψ hψ.aestronglyMeasurable (Eventually.of_forall hA)
  have hEval {N : SignedMeasure X} {w : Lp ℝ 1 ν} (hw : (⇑w : X → ℝ) =ᵐ[ν] g N)
      (hD : ν.withDensityᵥ (g N) = N) : Λ w = ∫ᵛ x, ψ x ∂<•N := by
    rw [integralAgainstBoundedTest_apply, ← hD,
      LatticePolygon.integral_signedDensity_of_bounded_measurable (hg N) (SignedMeasure.measurable_rnDeriv _ _) hψ hA]
    apply integral_congr_ae
    filter_upwards [hw] with x hx
    rw [hx, mul_comm]
  have hsum := huSum.hasSum.mapL Λ
  change HasSum (fun j => Λ (u j)) (Λ U) at hsum
  simpa only [hEval (hu _) (hνm _), hEval hU hνM] using hsum

/-- Setwise cancellation of mass-summable signed measures gives
cancellation against every bounded measurable test. -/
theorem hasSum_integral_signedMeasure_eq_zero {J X : Type*} [Countable J] [MeasurableSpace X]
    (m : J → SignedMeasure X) (hMass : Summable fun j => (m j).variation.real univ)
    (hZero : ∀ s : Set X, MeasurableSet s → HasSum (fun j => m j s) 0)
    {ψ : X → ℝ} (hψ : Measurable ψ) {A : ℝ} (hA : ∀ x, ‖ψ x‖ ≤ A) :
    HasSum (fun j => ∫ᵛ x, ψ x ∂<•m j) 0 := by
  simpa only [VectorMeasure.integral_zero_vectorMeasure] using
    hasSum_integral_signedMeasure m 0 hMass (fun s hs => by simpa only [zero_apply] using hZero s hs) hψ hA

/-- A coordinate signed measure of a plane-valued vector measure. -/
noncomputable def vectorMeasureCoordinate {X : Type*} [MeasurableSpace X]
    (U : VectorMeasure X Plane) (i : Fin 2) : SignedMeasure X :=
  let π : Plane →L[ℝ] ℝ := PiLp.proj 2 (fun _ : Fin 2 => ℝ) i
  U.mapRange π.toAddMonoidHom π.continuous

@[simp] theorem vectorMeasureCoordinate_apply {X : Type*} [MeasurableSpace X]
    (U : VectorMeasure X Plane) (i : Fin 2) (s : Set X) : vectorMeasureCoordinate U i s = U s i := rfl

private theorem vectorMeasureCoordinate_smul {X : Type*} [MeasurableSpace X] (c : ℝ)
    (U : VectorMeasure X Plane) (i : Fin 2) :
    vectorMeasureCoordinate (c • U) i = c • vectorMeasureCoordinate U i := by
  apply VectorMeasure.ext
  intro s _
  simp only [vectorMeasureCoordinate_apply, smul_apply, PiLp.smul_apply]

theorem variation_vectorMeasureCoordinate_le {X : Type*} [MeasurableSpace X]
    (U : VectorMeasure X Plane) (i : Fin 2) :
    (vectorMeasureCoordinate U i).variation ≤ U.variation := by
  apply VectorMeasure.variation_le_of_forall_enorm_le
  intro s _
  rw [vectorMeasureCoordinate_apply]
  exact (PiLp.enorm_apply_le (U s) i).trans (U.enorm_measure_le_variation s)

private theorem integral_mappedPathCoordinate {X : Type*} [MeasurableSpace X] {F : C(I, Plane)} {K : ℝ≥0}
    (hF : LipschitzWith K F) {q : ℝ → X} (hq : Measurable q) (i : Fin 2)
    {ψ : X → ℝ} (hψ : Measurable ψ) {A : ℝ} (hA : ∀ x, ‖ψ x‖ ≤ A) :
    (∫ᵛ x, ψ x ∂<•vectorMeasureCoordinate
      (((volume.restrict (Ioc (0 : ℝ) 1)).withDensityᵥ (planePathVelocity F)).map q) i) =
      ∫ t in Ioc (0 : ℝ) 1, ψ (q t) * planePathVelocity F t i := by
  let μ := (volume : Measure ℝ).restrict (Ioc 0 1)
  let g (t : ℝ) := planePathVelocity F t i
  let π : Plane →L[ℝ] ℝ := PiLp.proj 2 (fun _ : Fin 2 => ℝ) i
  have hv : Integrable (planePathVelocity F) μ := integrable_planePathVelocity hF
  have hg : Integrable g μ := π.integrable_comp hv
  have hgm : Measurable g := measurable_deriv (fun t => F (projIcc 0 1 zero_le_one t) i)
  have he : vectorMeasureCoordinate ((μ.withDensityᵥ (planePathVelocity F)).map q) i = (μ.withDensityᵥ g).map q := by
    apply VectorMeasure.ext
    intro s hs
    rw [vectorMeasureCoordinate_apply]
    change ((μ.withDensityᵥ (planePathVelocity F)).map q s) i = _
    rw [VectorMeasure.map_apply _ hq hs, VectorMeasure.map_apply _ hq hs,
      withDensityᵥ_apply hv (hq hs), withDensityᵥ_apply hg (hq hs)]
    exact (π.integral_comp_comm hv.integrableOn).symm
  have hψInt : (μ.withDensityᵥ g).Integrable (ψ ∘ q) := by
    change Integrable (ψ ∘ q) (μ.withDensityᵥ g).variation
    rw [Measure.variation_withDensityᵥ hg]
    let : IsFiniteMeasure (μ.withDensity (fun x => ‖g x‖ₑ)) := isFiniteMeasure_withDensity hg.2.ne
    exact Integrable.of_bound (hψ.comp hq).aestronglyMeasurable A (Eventually.of_forall fun t => hA (q t))
  rw [he, VectorMeasure.integral_map hq hψ.aestronglyMeasurable hψInt]
  exact LatticePolygon.integral_signedDensity_of_bounded_measurable hg hgm (hψ.comp hq) (fun t => hA (q t))

/-- Pair a plane-valued vector measure with a measurable one-form using the
two orthonormal coordinate measures. -/
noncomputable def vectorMeasureOneFormEval {X : Type*} [MeasurableSpace X]
    (U : VectorMeasure X Plane) (ω : X → Plane →L[ℝ] ℝ) : ℝ :=
  (∫ᵛ x, ω x (coordinateVector 0) ∂<•vectorMeasureCoordinate U 0) +
    ∫ᵛ x, ω x (coordinateVector 1) ∂<•vectorMeasureCoordinate U 1

theorem oneForm_apply_eq_coordinate_sum (ℓ : Plane →L[ℝ] ℝ) (v : Plane) :
    ℓ v = ℓ (coordinateVector 0) * v 0 + ℓ (coordinateVector 1) * v 1 := by
  have hv : v 0 • coordinateVector 0 + v 1 • coordinateVector 1 = v := by
    ext i
    fin_cases i <;> simp [coordinateVector, PiLp.smul_apply, PiLp.add_apply]
  nth_rw 1 [← hv]
  simp only [map_add, map_smul, smul_eq_mul, mul_comm]

private theorem measurable_oneFormCoordinate {X : Type*} [MeasurableSpace X]
    {ω : X → Plane →L[ℝ] ℝ} (hω : Measurable ω) (i : Fin 2) :
    Measurable (fun x => ω x (coordinateVector i)) :=
  (ContinuousLinearMap.apply ℝ ℝ (coordinateVector i)).continuous.measurable.comp hω

private theorem norm_oneFormCoordinate_le {X : Type*} {ω : X → Plane →L[ℝ] ℝ} {A : ℝ}
    (hA : ∀ x, ‖ω x‖ ≤ A) (i : Fin 2) (x : X) : ‖ω x (coordinateVector i)‖ ≤ A :=
  ((ω x).le_opNorm (coordinateVector i)).trans (by simpa [coordinateVector] using hA x)

@[simp] theorem vectorMeasureOneFormEval_zero {X : Type*} [MeasurableSpace X]
    (ω : X → Plane →L[ℝ] ℝ) : vectorMeasureOneFormEval 0 ω = 0 := by
  have h (i : Fin 2) : vectorMeasureCoordinate (0 : VectorMeasure X Plane) i = 0 := by
    ext s hs
    simp only [vectorMeasureCoordinate_apply, zero_apply, PiLp.zero_apply]
  simp only [vectorMeasureOneFormEval, h, VectorMeasure.integral_zero_vectorMeasure, zero_add]

@[simp] theorem vectorMeasureOneFormEval_neg {X : Type*} [MeasurableSpace X]
    (U : VectorMeasure X Plane) (ω : X → Plane →L[ℝ] ℝ) :
    vectorMeasureOneFormEval (-U) ω = -vectorMeasureOneFormEval U ω := by
  have h (i : Fin 2) : vectorMeasureCoordinate (-U) i = -vectorMeasureCoordinate U i := by
    ext s hs
    simp only [vectorMeasureCoordinate_apply, neg_apply, PiLp.neg_apply]
  simp only [vectorMeasureOneFormEval, h, VectorMeasure.integral_neg_vectorMeasure, neg_add]

/-- Evaluation on a bounded measurable form is additive for vector
measures of finite variation. -/
theorem vectorMeasureOneFormEval_add {X : Type*} [MeasurableSpace X]
    (U V : VectorMeasure X Plane) [IsFiniteMeasure U.variation] [IsFiniteMeasure V.variation]
    {ω : X → Plane →L[ℝ] ℝ} (hω : Measurable ω) {A : ℝ} (hA : ∀ x, ‖ω x‖ ≤ A) :
    vectorMeasureOneFormEval (U + V) ω = vectorMeasureOneFormEval U ω + vectorMeasureOneFormEval V ω := by
  have hInt (M : VectorMeasure X Plane) [IsFiniteMeasure M.variation] (i : Fin 2) :
      (vectorMeasureCoordinate M i).Integrable (fun x => ω x (coordinateVector i)) := by
    let : IsFiniteMeasure (vectorMeasureCoordinate M i).variation :=
      isFiniteMeasure_of_le _ (variation_vectorMeasureCoordinate_le M i)
    exact Integrable.of_bound (measurable_oneFormCoordinate hω i).aestronglyMeasurable A
      (Eventually.of_forall (norm_oneFormCoordinate_le hA i))
  have h (i : Fin 2) : vectorMeasureCoordinate (U + V) i = vectorMeasureCoordinate U i + vectorMeasureCoordinate V i := by
    ext s hs
    simp only [vectorMeasureCoordinate_apply, add_apply, PiLp.add_apply]
  simp only [vectorMeasureOneFormEval, h, VectorMeasure.integral_add_vectorMeasure (hInt U _) (hInt V _)]
  abel

/-- Evaluating the pushforward vector measure pulls the test form back. -/
theorem vectorMeasureOneFormEval_map {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (U : VectorMeasure X Plane) [IsFiniteMeasure U.variation] {q : X → Y} (hq : Measurable q)
    {ω : Y → Plane →L[ℝ] ℝ} (hω : Measurable ω) {A : ℝ} (hA : ∀ x, ‖ω x‖ ≤ A) :
    vectorMeasureOneFormEval (U.map q) ω = vectorMeasureOneFormEval U (ω ∘ q) := by
  have he (i : Fin 2) : vectorMeasureCoordinate (U.map q) i = (vectorMeasureCoordinate U i).map q := by
    ext s hs
    rw [vectorMeasureCoordinate_apply, VectorMeasure.map_apply _ hq hs, VectorMeasure.map_apply _ hq hs,
      vectorMeasureCoordinate_apply]
  have hI (i : Fin 2) : (vectorMeasureCoordinate U i).Integrable (fun y => ω (q y) (coordinateVector i)) := by
    let : IsFiniteMeasure (vectorMeasureCoordinate U i).variation :=
      isFiniteMeasure_of_le _ (variation_vectorMeasureCoordinate_le U i)
    exact Integrable.of_bound ((measurable_oneFormCoordinate hω i).comp hq).aestronglyMeasurable A
      (Eventually.of_forall fun y => norm_oneFormCoordinate_le hA i (q y))
  have hMap (i : Fin 2) :
      (∫ᵛ y, ω y (coordinateVector i) ∂<•(vectorMeasureCoordinate U i).map q) =
        ∫ᵛ x, ω (q x) (coordinateVector i) ∂<•vectorMeasureCoordinate U i :=
    VectorMeasure.integral_map hq (measurable_oneFormCoordinate hω i).aestronglyMeasurable (hI i)
  simp only [vectorMeasureOneFormEval, he, hMap, Function.comp_apply]

/-- A vector measure series with summable variation commutes with evaluation
on bounded measurable one-forms when it converges on each measurable set. -/
theorem hasSum_vectorMeasureOneFormEval {J X : Type*} [Countable J] [MeasurableSpace X]
    (m : J → VectorMeasure X Plane) (M : VectorMeasure X Plane)
    (hFinite : ∀ j, (m j).variation univ < ∞)
    (hMass : Summable fun j => (m j).variation.real univ)
    (hSum : ∀ s : Set X, MeasurableSet s → HasSum (fun j => m j s) (M s))
    {ω : X → Plane →L[ℝ] ℝ} (hω : Measurable ω) {A : ℝ} (hA : ∀ x, ‖ω x‖ ≤ A) :
    HasSum (fun j => vectorMeasureOneFormEval (m j) ω) (vectorMeasureOneFormEval M ω) := by
  have hi (i : Fin 2) : HasSum (fun j => ∫ᵛ x, ω x (coordinateVector i) ∂<•vectorMeasureCoordinate (m j) i)
      (∫ᵛ x, ω x (coordinateVector i) ∂<•vectorMeasureCoordinate M i) := by
    apply hasSum_integral_signedMeasure _ _ _ _ (measurable_oneFormCoordinate hω i) (norm_oneFormCoordinate_le hA i)
    · apply Summable.of_nonneg_of_le (fun j => ENNReal.toReal_nonneg) _ hMass
      intro j
      exact ENNReal.toReal_mono (hFinite j).ne (variation_vectorMeasureCoordinate_le (m j) i univ)
    · intro s hs
      let π : Plane →L[ℝ] ℝ := PiLp.proj 2 (fun _ : Fin 2 => ℝ) i
      exact (hSum s hs).mapL π
  exact (hi 0).add (hi 1)

private theorem integral_mappedPathOneForm {X : Type*} [MeasurableSpace X]
    {F : C(I, Plane)} {K : ℝ≥0} (hF : LipschitzWith K F) {q : ℝ → X} (hq : Measurable q)
    {ω : X → Plane →L[ℝ] ℝ} (hω : Measurable ω) {A : ℝ} (hA : ∀ x, ‖ω x‖ ≤ A) :
    vectorMeasureOneFormEval (((volume.restrict (Ioc (0 : ℝ) 1)).withDensityᵥ (planePathVelocity F)).map q) ω =
      ∫ t in Ioc (0 : ℝ) 1, ω (q t) (planePathVelocity F t) := by
  have hψ := measurable_oneFormCoordinate hω
  have hB := norm_oneFormCoordinate_le hA
  unfold vectorMeasureOneFormEval
  rw [integral_mappedPathCoordinate hF hq 0 (hψ 0) (hB 0),
    integral_mappedPathCoordinate hF hq 1 (hψ 1) (hB 1)]
  let μ := (volume : Measure ℝ).restrict (Ioc 0 1)
  have hi (i : Fin 2) : Integrable (fun t => ω (q t) (coordinateVector i) * planePathVelocity F t i) μ := by
    have hvi := (integrable_planePathVelocity hF).eval_piLp i
    exact hvi.bdd_mul ((hψ i).comp hq).aestronglyMeasurable (Eventually.of_forall fun t => hB i (q t))
  rw [← integral_add (hi 0) (hi 1)]
  symm
  apply integral_congr_ae
  filter_upwards with t
  exact oneForm_apply_eq_coordinate_sum _ _

/-- Evaluation of a planar path by integrating its velocity against a one-form. -/
noncomputable def planePathOneFormEval (F : C(I, Plane)) (ω : Plane → Plane →L[ℝ] ℝ) : ℝ :=
  ∫ t in Ioc (0 : ℝ) 1, ω (F (projIcc 0 1 zero_le_one t)) (planePathVelocity F t)

/-- Evaluating the torus path measure on a continuous form integrates the
form against the velocity of a plane lift. -/
theorem vectorMeasureOneFormEval_torusPath {basis : LatticeBasis} (x : Plane) {a b : Torus basis}
    (γ : Path a b) (hx : (x : Torus basis) = a) {K : ℝ≥0} (hγ : LipschitzWith K γ)
    (ω : ContinuousOneForm basis) :
    vectorMeasureOneFormEval (torusPathVectorMeasure x γ hx) ω =
      ∫ t in Ioc (0 : ℝ) 1, ω (γ.extend t) (planePathVelocity (liftTorusPath basis x γ hx) t) :=
  integral_mappedPathOneForm (lipschitzWith_liftTorusPath basis x γ hx hγ)
    γ.extend.continuous.measurable ω.continuous.measurable ω.norm_coe_le_norm

/-- A closed Lipschitz plane path has a unique integrable top-degree density
with the prescribed boundary. -/
theorem existsUnique_planarPathFilling {F : C(I, Plane)} {K : ℝ≥0}
    (hF : LipschitzWith K F) (hclosed : F 0 = F 1) :
    ∃! u : Lp ℝ 1 (volume : Measure Plane), ∀ ω : Plane → Plane →L[ℝ] ℝ,
      ContDiff ℝ 1 ω → HasCompactSupport ω →
        (∫ p, u p * planarExteriorDerivativeCoefficient ω p) = planePathOneFormEval F ω := by
  obtain ⟨u, _, _, _, hu⟩ := exists_integralDensity_of_closed_planePath hF hclosed
  refine ⟨u, fun ω hω _ => hu ω hω, fun v hv => eq_planarDensity_of_same_boundary ?_⟩
  intro ω hω hs
  exact (hv ω hω hs).trans (hu ω hω).symm

private theorem planePathOneFormEval_eq_add {F : C(I, Plane)} {K : ℝ≥0} (hF : LipschitzWith K F)
    {ω : Plane → Plane →L[ℝ] ℝ} (hω : Continuous ω) {A : ℝ} (hA : ∀ x, ‖ω x‖ ≤ A) :
    planePathOneFormEval F ω =
      (∫ᵛ x, ω x (coordinateVector 0) ∂<•vectorMeasureCoordinate (planePathVectorMeasure F) 0) +
        ∫ᵛ x, ω x (coordinateVector 1) ∂<•vectorMeasureCoordinate (planePathVectorMeasure F) 1 :=
  (integral_mappedPathOneForm hF (F.continuous.comp continuous_projIcc).measurable hω.measurable hA).symm

/-- Evaluation of the planar path measure is the velocity integral. -/
theorem vectorMeasureOneFormEval_planePath {F : C(I, Plane)} {K : ℝ≥0} (hF : LipschitzWith K F)
    {ω : Plane → Plane →L[ℝ] ℝ} (hω : Continuous ω) {A : ℝ} (hA : ∀ x, ‖ω x‖ ≤ A) :
    vectorMeasureOneFormEval (planePathVectorMeasure F) ω = planePathOneFormEval F ω :=
  (planePathOneFormEval_eq_add hF hω hA).symm

/-- Integrating an exact one-form against the vector measure of a torus
path gives the difference of its potential at the endpoints. -/
theorem vectorMeasureOneFormEval_torusPath_exact {basis : LatticeBasis} (x : Plane) {a b : Torus basis}
    (γ : Path a b) (hx : (x : Torus basis) = a) {K : ℝ≥0} (hγ : LipschitzWith K γ)
    (ψ : C(Torus basis, ℝ)) (hψ : ψ ∈ differentiableTestAlgebra basis) :
    vectorMeasureOneFormEval (torusPathVectorMeasure x γ hx) (testDerivative ψ) = ψ b - ψ a := by
  let ω : C(Torus basis, Plane →L[ℝ] ℝ) := ⟨testDerivative ψ, continuous_testDerivative hψ⟩
  exact (vectorMeasureOneFormEval_torusPath x γ hx hγ ω).trans
      (integral_planePathVelocity_exact_torusPath_eq_sub x γ hx hγ ψ hψ)

set_option maxHeartbeats 650000 in
/-- Setwise cancellation of a mass-summable family of weighted planar
path vector measures implies cancellation on continuous bounded one-forms. -/
theorem hasSum_planePathOneFormEval_eq_zero {J : Type*} [Countable J]
    (F : J → C(I, Plane)) (K : J → ℝ≥0) (hF : ∀ j, LipschitzWith (K j) (F j)) (c : J → ℝ)
    (hMass : Summable fun j => (c j • planePathVectorMeasure (F j)).variation.real univ)
    (hZero : ∀ s : Set Plane, MeasurableSet s → HasSum (fun j => (c j • planePathVectorMeasure (F j)) s) 0)
    {ω : Plane → Plane →L[ℝ] ℝ} (hω : Continuous ω) {A : ℝ} (hA : ∀ x, ‖ω x‖ ≤ A) :
    HasSum (fun j => c j * planePathOneFormEval (F j) ω) 0 := by
  let U (j : J) := c j • planePathVectorMeasure (F j)
  have hE (i : Fin 2) : HasSum (fun j => ∫ᵛ x, ω x (coordinateVector i) ∂<•vectorMeasureCoordinate (U j) i) 0 := by
    have hμ (j : J) : (U j).variation univ ≠ ∞ := by
      have hLength : eVariationOn (F j) univ ≠ ∞ := by
        rw [← ofReal_integral_planePathVelocity_norm_eq_length (hF j)]
        exact ENNReal.ofReal_ne_top
      change (c j • planePathVectorMeasure (F j)).variation univ ≠ ∞
      rw [VectorMeasure.variation_smul, Measure.smul_apply]
      exact ENNReal.mul_ne_top (by simp)
        (ne_top_of_le_ne_top hLength (variation_planePathVectorMeasure_univ_le_length (hF j)))
    have hm : Summable fun j => (vectorMeasureCoordinate (U j) i).variation.real univ :=
      Summable.of_nonneg_of_le (fun _ => ENNReal.toReal_nonneg)
        (fun j => ENNReal.toReal_mono (hμ j) (variation_vectorMeasureCoordinate_le (U j) i univ)) hMass
    have hz (s : Set Plane) (hs : MeasurableSet s) : HasSum (fun j => vectorMeasureCoordinate (U j) i s) 0 := by
      let π : Plane →L[ℝ] ℝ := PiLp.proj 2 (fun _ : Fin 2 => ℝ) i
      simpa only [vectorMeasureCoordinate_apply, U, π, PiLp.proj_apply, map_zero] using (hZero s hs).mapL π
    apply hasSum_integral_signedMeasure_eq_zero _ hm hz (hω.clm_apply continuous_const).measurable (A := A)
    intro x
    exact ((ω x).le_opNorm (coordinateVector i)).trans (by simpa [coordinateVector] using hA x)
  have h := (hE 0).add (hE 1)
  simp only [U, vectorMeasureCoordinate_smul, VectorMeasure.integral_smul_vectorMeasure, smul_eq_mul,
    ← mul_add, ← planePathOneFormEval_eq_add (hF _) hω hA, add_zero] at h
  exact h

set_option maxHeartbeats 650000 in
/-- If weighted torus loop currents cancel and their plane lifts agree
with one Borel lift, any mass-summable family of corresponding planar
fillings cancels after projection to the torus. -/
theorem hasSum_projected_fillings_eq_zero_of_coherent_torus_cancellation
    {basis : LatticeBasis} {J : Type*} [Countable J] (x : J → Plane)
    (γ : ∀ j, Path (x j : Torus basis) (x j : Torus basis)) (K : J → ℝ≥0)
    (hγ : ∀ j, LipschitzWith (K j) (γ j)) (c : J → ℝ)
    (hLength : Summable fun j => |c j| * (eVariationOn (γ j) univ).toReal)
    {L : Torus basis → Plane} (hL : Measurable L)
    (hCoherent : ∀ j, L ∘ γ j = liftTorusLoop basis (x j) (γ j))
    (hZero : ∀ s : Set (Torus basis), MeasurableSet s →
      HasSum (fun j => (c j • torusLoopVectorMeasure (x j) (γ j)) s) 0)
    (u : J → Lp ℝ 1 (volume : Measure Plane)) (hArea : Summable fun j => ‖c j • u j‖)
    (hbd : ∀ j ω, ContDiff ℝ 1 ω → HasCompactSupport ω →
      (∫ p, u j p * planarExteriorDerivativeCoefficient ω p) =
        planePathOneFormEval (liftTorusLoop basis (x j) (γ j)) ω) :
    HasSum (fun j => c j • projectPlanarDensityL1 basis (u j)) 0 := by
  let F (j : J) := liftTorusLoop basis (x j) (γ j)
  let w (j : J) := c j • u j
  have hF (j : J) : LipschitzWith (K j) (F j) := lipschitzWith_liftTorusLoop basis (x j) (γ j) (hγ j)
  have hMass : Summable fun j => (c j • planePathVectorMeasure (F j)).variation.real univ := by
    apply Summable.of_nonneg_of_le (fun _ => ENNReal.toReal_nonneg) _ hLength
    intro j
    have hLen : eVariationOn (γ j) univ ≠ ∞ := by
      rw [← eVariationOn_liftTorusLoop basis (x j) (γ j), ← ofReal_integral_planePathVelocity_norm_eq_length (hF j)]
      exact ENNReal.ofReal_ne_top
    have h := variation_planePathVectorMeasure_univ_le_length (hF j)
    rw [show (F j : I → Plane) = liftTorusLoop basis (x j) (γ j) from rfl,
      eVariationOn_liftTorusLoop basis (x j) (γ j)] at h
    simp only [VectorMeasure.variation_smul, Measure.smul_apply,
      Measure.nnreal_smul_coe_apply, ENNReal.toReal_mul, ENNReal.coe_toReal, coe_nnnorm, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left (ENNReal.toReal_mono hLen h) (abs_nonneg _)
  have hCancel (s : Set Plane) (hs : MeasurableSet s) :
      HasSum (fun j => (c j • planePathVectorMeasure (F j)) s) 0 := by
    have he : (fun j => (c j • planePathVectorMeasure (F j)) s) =
        fun j => (c j • torusLoopVectorMeasure (x j) (γ j)) (L ⁻¹' s) := by
      funext j
      have he' : planePathVectorMeasure (F j) s = torusLoopVectorMeasure (x j) (γ j) (L ⁻¹' s) := by
        rw [← map_torusLoopVectorMeasure_eq_planePathVectorMeasure (x j) (γ j) hL (hCoherent j),
          VectorMeasure.map_apply _ hL hs]
      simp only [smul_apply, he']
    rw [he]
    exact hZero _ (hL hs)
  have hsum : (∑' j, w j) = 0 := by
    apply tsum_eq_zero_of_zero_planar_distributional_boundary_sum w hArea
    intro ω hω hωs
    obtain ⟨A, hA⟩ := hωs.exists_bound_of_continuous hω.continuous
    have hb := hasSum_planePathOneFormEval_eq_zero F K hF c hMass hCancel hω.continuous hA
    have hf (j : J) : (∫ p, w j p * planarExteriorDerivativeCoefficient ω p) = c j * planePathOneFormEval (F j) ω := by
      rw [← hbd j ω hω hωs, ← integral_const_mul]
      apply integral_congr_ae
      filter_upwards [Lp.coeFn_smul (c j) (u j)] with p hp
      change w j p = c j * u j p at hp
      rw [hp, mul_assoc]
    simpa only [hf] using hb
  have H := ((Summable.of_norm hArea).hasSum.mapL (projectPlanarDensityL1 basis))
  rw [hsum, map_zero] at H
  simpa only [w, map_smul] using H

theorem summable_abs_mul_sq_of_integer_weights {J : Type*} {l : J → ℝ}
    (hl : ∀ j, 0 ≤ l j) (c : J → ℤ)
    (hc : Summable fun j => |(c j : ℝ)| * l j) : Summable fun j => |(c j : ℝ)| * (l j)^2 := by
  let a (j : J) := |(c j : ℝ)| * l j
  let S := ∑' j, a j
  have ha (j : J) : 0 ≤ a j := mul_nonneg (abs_nonneg _) (hl j)
  apply Summable.of_nonneg_of_le (fun _ => mul_nonneg (abs_nonneg _) (sq_nonneg _)) _ (hc.mul_left S)
  intro j
  by_cases hj : c j = 0
  · simp [hj]
  have hC : 1 ≤ |(c j : ℝ)| := by
    have h : 1 ≤ |c j| := by
      rcases lt_or_gt_of_ne hj with hp | hp
      · rw [abs_of_neg hp]; omega
      · rw [abs_of_pos hp]; omega
    exact_mod_cast h
  have hAJ : a j ≤ S := by
    classical
    simpa only [Finset.sum_singleton] using hc.sum_le_tsum {j} (fun i _ => ha i)
  have hL : l j ≤ S := (le_mul_of_one_le_left (hl j) hC).trans hAJ
  calc
    _ = l j * a j := by dsimp [a]; ring
    _ ≤ S * a j := mul_le_mul_of_nonneg_right hL (ha j)

/-- Coherently lifted cancelling loops have a family of integer planar
fillings whose projections cancel. For integer weights, summable weighted
lengths suffice for summability of the filling masses. -/
theorem exists_integer_fillings_of_coherent_torus_cancellation
    {basis : LatticeBasis} {J : Type*} [Countable J] (x : J → Plane)
    (γ : ∀ j, Path (x j : Torus basis) (x j : Torus basis)) (K : J → ℝ≥0)
    (hγ : ∀ j, LipschitzWith (K j) (γ j)) (c : J → ℤ)
    (hLength : Summable fun j => |(c j : ℝ)| * (eVariationOn (γ j) univ).toReal)
    {L : Torus basis → Plane} (hL : Measurable L)
    (hCoherent : ∀ j, L ∘ γ j = liftTorusLoop basis (x j) (γ j))
    (hZero : ∀ s : Set (Torus basis), MeasurableSet s →
      HasSum (fun j => ((c j : ℝ) • torusLoopVectorMeasure (x j) (γ j)) s) 0) :
    ∃ u : J → Lp ℝ 1 (volume : Measure Plane), (∀ j, ∀ᵐ p ∂(volume : Measure Plane), ∃ k : ℤ, u j p = k) ∧
      (∀ j, ‖u j‖ ≤ (eVariationOn (γ j) univ).toReal ^ 2 / (4 * Real.pi)) ∧
      (∀ j ω, ContDiff ℝ 1 ω →
        (∫ p, u j p * planarExteriorDerivativeCoefficient ω p) =
          planePathOneFormEval (liftTorusLoop basis (x j) (γ j)) ω) ∧
      HasSum (fun j => (c j : ℝ) • projectPlanarDensityL1 basis (u j)) 0 := by
  classical
  have hclosed (j : J) : liftTorusLoop basis (x j) (γ j) 0 = liftTorusLoop basis (x j) (γ j) 1 := by
    rw [← hCoherent j, Function.comp_apply, Function.comp_apply, (γ j).source, (γ j).target]
  choose u hu hm _ hbd using fun j => exists_integralDensity_of_closed_planePath_length
    (lipschitzWith_liftTorusLoop basis (x j) (γ j) (hγ j)) (hclosed j)
  have hm' (j : J) : ‖u j‖ ≤ (eVariationOn (γ j) univ).toReal ^ 2 / (4 * Real.pi) := by
    simpa only [eVariationOn_liftTorusLoop] using hm j
  refine ⟨u, hu, hm', hbd, ?_⟩
  have hSquare := summable_abs_mul_sq_of_integer_weights (fun _ => ENNReal.toReal_nonneg) c hLength
  have hMass : Summable fun j => ‖(c j : ℝ) • u j‖ := by
    apply Summable.of_nonneg_of_le (fun _ => norm_nonneg _) _ (hSquare.div_const (4 * Real.pi))
    intro j
    rw [norm_smul, Real.norm_eq_abs, mul_div_assoc]
    exact mul_le_mul_of_nonneg_left (hm' j) (abs_nonneg _)
  exact hasSum_projected_fillings_eq_zero_of_coherent_torus_cancellation x γ K hγ (fun j => (c j : ℝ)) hLength hL hCoherent
    hZero u hMass (fun j ω hω _ => hbd j ω hω)

end MinMax.FlatTorus
