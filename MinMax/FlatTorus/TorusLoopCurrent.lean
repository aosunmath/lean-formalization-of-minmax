import MinMax.FlatTorus.FourierCurrent
import MinMax.FlatTorus.PlanarArcLengthParametrization
import MinMax.FlatTorus.Winding
import MinMax.VolumeSpectrum.SimpleArcMeasure
import Mathlib.Analysis.Calculus.Rademacher
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import Mathlib.MeasureTheory.SpecificCodomains.WithLp
import Mathlib.MeasureTheory.VectorMeasure.Variation.Basic
import Mathlib.MeasureTheory.VectorMeasure.WithDensity
import Mathlib.MeasureTheory.VectorMeasure.WithDensityVec

/-!
# The current of a Lipschitz torus loop

Integrating the covering-plane velocity represents the loop as a vector
measure. Evaluation on constant one-forms gives its lattice winding.
-/

namespace MinMax.FlatTorus

open MeasureTheory Set Topology unitInterval
open scoped ENNReal NNReal

private noncomputable abbrev loopParameterMeasure : Measure ℝ := volume.restrict (Ioc 0 1)

/-- Extend a path to the real line by clamping the parameter to the unit interval. -/
noncomputable def pathExtension (F : C(I, Plane)) (t : ℝ) : Plane := F (projIcc 0 1 zero_le_one t)

@[simp] theorem pathExtension_zero (F : C(I, Plane)) : pathExtension F 0 = F 0 := by
  have h : projIcc (0 : ℝ) 1 zero_le_one 0 = (0 : I) := by apply Subtype.ext; simp [projIcc]
  rw [pathExtension, h]

@[simp] theorem pathExtension_one (F : C(I, Plane)) : pathExtension F 1 = F 1 := by
  have h : projIcc (0 : ℝ) 1 zero_le_one 1 = (1 : I) := by apply Subtype.ext; simp [projIcc]
  rw [pathExtension, h]

/-- Clamping the real parameter to the unit interval preserves a path's Lipschitz bound. -/
theorem lipschitzWith_pathExtension {F : C(I, Plane)} {K : ℝ≥0} (hF : LipschitzWith K F) :
    LipschitzWith K (pathExtension F) := by
  change LipschitzWith K ((F : I → Plane) ∘ projIcc 0 1 zero_le_one)
  simpa only [mul_one] using hF.comp (LipschitzWith.projIcc (by norm_num : (0 : ℝ) ≤ 1))

/-- The velocity of the real extension of a path in the covering plane,
given by the two scalar derivatives in the orthonormal coordinates. -/
noncomputable def planePathVelocity (F : C(I, Plane)) (t : ℝ) : Plane :=
  WithLp.toLp 2 fun i => deriv (fun s => pathExtension F s i) t

theorem planePathVelocity_eq_of_add_const {F G : C(I, Plane)} {z : Plane}
    (h : ∀ t, G t = F t + z) : planePathVelocity G = planePathVelocity F := by
  have he (i : Fin 2) : (fun t => pathExtension G t i) = fun t => pathExtension F t i + z i := by
    funext t
    exact congrArg (fun p : Plane => p i) (h (projIcc 0 1 zero_le_one t))
  funext t
  ext i
  change deriv (fun s => pathExtension G s i) t = deriv (fun s => pathExtension F s i) t
  rw [he, deriv_add_const]

private theorem absolutelyContinuous_pathExtension_coord {F : C(I, Plane)} {K : ℝ≥0}
    (hF : LipschitzWith K F) (i : Fin 2) :
    AbsolutelyContinuousOnInterval (fun t => pathExtension F t i) 0 1 := by
  let p : Plane →L[ℝ] ℝ := PiLp.proj 2 (fun _ : Fin 2 => ℝ) i
  exact (p.lipschitzWith.comp (lipschitzWith_pathExtension hF)).lipschitzOnWith.absolutelyContinuousOnInterval

/-- The almost-everywhere velocity of a Lipschitz path is integrable on its parameter interval. -/
theorem integrable_planePathVelocity {F : C(I, Plane)} {K : ℝ≥0} (hF : LipschitzWith K F) :
    Integrable (planePathVelocity F) loopParameterMeasure := by
  apply Integrable.of_eval_piLp
  intro i
  change IntegrableOn (deriv (fun t => pathExtension F t i)) (Ioc (0 : ℝ) 1)
  exact (absolutelyContinuous_pathExtension_coord hF i).intervalIntegrable_deriv.1

/-- The two coordinate velocities give the derivative of the clamped path almost everywhere. -/
theorem ae_hasDerivAt_planePathVelocity {F : C(I, Plane)} {K : ℝ≥0} (hF : LipschitzWith K F) :
    ∀ᵐ t ∂(volume : Measure ℝ), HasDerivAt (pathExtension F) (planePathVelocity F t) t := by
  filter_upwards [(lipschitzWith_pathExtension hF).ae_differentiableAt (μ := volume)] with t ht
  have hv : deriv (pathExtension F) t = planePathVelocity F t := by
    ext i
    let p : Plane →L[ℝ] ℝ := PiLp.proj 2 (fun _ : Fin 2 => ℝ) i
    change p (deriv (pathExtension F) t) = deriv (fun s => p (pathExtension F s)) t
    exact ((p.hasFDerivAt.comp_hasDerivAt t ht.hasDerivAt).deriv).symm
  rw [← hv]
  exact ht.hasDerivAt

private theorem integral_planePathVelocity {F : C(I, Plane)} {K : ℝ≥0} (hF : LipschitzWith K F) :
    ∫ t, planePathVelocity F t ∂loopParameterMeasure = F 1 - F 0 := by
  ext i
  rw [eval_integral_piLp (fun j => (integrable_planePathVelocity hF).eval_piLp j)]
  change (∫ t in Ioc (0 : ℝ) 1, deriv (fun s => pathExtension F s i) t) = (F 1) i - (F 0) i
  rw [← intervalIntegral.integral_of_le zero_le_one,
    (absolutelyContinuous_pathExtension_coord hF i).integral_deriv_eq_sub]
  simp only [pathExtension_one, pathExtension_zero]

variable {basis : LatticeBasis}

/-- The oriented vector measure obtained by integrating the velocity of a plane path. -/
noncomputable def planePathVectorMeasure (F : C(I, Plane)) : VectorMeasure Plane Plane :=
  (loopParameterMeasure.withDensityᵥ (planePathVelocity F)).map (pathExtension F)

/-- The oriented vector measure of a torus path in the flat trivialization. -/
noncomputable def torusPathVectorMeasure (x : Plane) {a b : Torus basis} (γ : Path a b)
    (hx : (x : Torus basis) = a) : VectorMeasure (Torus basis) Plane :=
  (loopParameterMeasure.withDensityᵥ (planePathVelocity (liftTorusPath basis x γ hx))).map γ.extend

/-- Projecting the measure of a lifted path gives its torus path measure. -/
theorem map_planePathVectorMeasure_liftTorusPath (x : Plane) {a b : Torus basis} (γ : Path a b)
    (hx : (x : Torus basis) = a) :
    (planePathVectorMeasure (liftTorusPath basis x γ hx)).map (fun y : Plane => (y : Torus basis)) =
      torusPathVectorMeasure x γ hx := by
  let F := liftTorusPath basis x γ hx
  have hπ : Measurable (fun y : Plane => (y : Torus basis)) := QuotientAddGroup.continuous_mk.measurable
  have hF : Measurable (pathExtension F) := (F.continuous.comp continuous_projIcc).measurable
  apply VectorMeasure.ext
  intro s hs
  have hPre : pathExtension F ⁻¹' ((fun y : Plane => (y : Torus basis)) ⁻¹' s) = γ.extend ⁻¹' s := by
    ext t
    change (pathExtension F t : Torus basis) ∈ s ↔ γ.extend t ∈ s
    rw [show (pathExtension F t : Torus basis) = γ.extend t from
      congrFun (liftTorusPath_lifts basis x γ hx) (projIcc 0 1 zero_le_one t)]
  rw [VectorMeasure.map_apply _ hπ hs, planePathVectorMeasure, VectorMeasure.map_apply _ hF (hπ hs),
    torusPathVectorMeasure, VectorMeasure.map_apply _ γ.extend.continuous.measurable hs, hPre]

theorem torusPathVectorMeasure_cast (x : Plane) {a b a' b' : Torus basis} (γ : Path a b)
    (hx : (x : Torus basis) = a) (ha : a' = a) (hb : b' = b) :
    torusPathVectorMeasure x (γ.cast ha hb) (hx.trans ha.symm) = torusPathVectorMeasure x γ hx := by
  subst a' b'
  rfl

/-- The arc current is independent of the chosen covering-plane lift of
its source. Adding a constant lattice vector leaves the velocity unchanged. -/
theorem torusPathVectorMeasure_eq_of_same_source (x y : Plane) {a b : Torus basis} (γ : Path a b)
    (hx : (x : Torus basis) = a) (hy : (y : Torus basis) = a) :
    torusPathVectorMeasure x γ hx = torusPathVectorMeasure y γ hy := by
  let X := liftTorusPath basis x γ hx
  let Y := liftTorusPath basis y γ hy
  have hV : planePathVelocity Y = planePathVelocity X :=
    planePathVelocity_eq_of_add_const (liftTorusPath_add_of_same_source basis x y γ hx hy)
  change (loopParameterMeasure.withDensityᵥ (planePathVelocity X)).map γ.extend =
    (loopParameterMeasure.withDensityᵥ (planePathVelocity Y)).map γ.extend
  rw [hV]

/-- The oriented vector measure of a based loop in the flat trivialization. -/
noncomputable def torusLoopVectorMeasure (x : Plane) (γ : Path (x : Torus basis) (x : Torus basis)) :
    VectorMeasure (Torus basis) Plane := torusPathVectorMeasure x γ rfl

/-- Clamping the real parameter preserves the variation on the unit interval. -/
theorem eVariationOn_pathExtension (F : C(I, Plane)) :
    eVariationOn (pathExtension F) (Icc 0 1) = eVariationOn F univ := by
  change eVariationOn ((F : I → Plane) ∘ projIcc 0 1 zero_le_one) (Icc 0 1) = eVariationOn F univ
  rw [eVariationOn.comp_eq_of_monotoneOn F _ ((monotone_projIcc zero_le_one).monotoneOn _)]
  congr 1
  apply eq_univ_of_forall
  intro t
  exact ⟨t.val, t.property, projIcc_of_mem zero_le_one t.property⟩

/-- Integrating the speed of a Lipschitz plane path gives its arc length. -/
theorem ofReal_integral_planePathVelocity_norm_eq_length {F : C(I, Plane)}
    {K : ℝ≥0} (hF : LipschitzWith K F) :
    ENNReal.ofReal (∫ t, ‖planePathVelocity F t‖ ∂loopParameterMeasure) =
      eVariationOn F univ := by
  have hvi : IntervalIntegrable (planePathVelocity F) volume 0 1 :=
    ⟨integrable_planePathVelocity hF, by simp⟩
  rw [← intervalIntegral.integral_of_le zero_le_one,
    ofReal_integral_speed_eq_variation (lipschitzWith_pathExtension hF) zero_le_one
      (ae_hasDerivAt_planePathVelocity hF) hvi, eVariationOn_pathExtension]

private theorem variation_velocity_univ_eq_length {F : C(I, Plane)} {K : ℝ≥0}
    (hF : LipschitzWith K F) :
    (loopParameterMeasure.withDensityᵥ (planePathVelocity F)).variation univ =
      eVariationOn F univ := by
  have hInt := integrable_planePathVelocity hF
  rw [Measure.variation_withDensityᵥ hInt, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    ← ofReal_integral_norm_eq_lintegral_enorm hInt, ofReal_integral_planePathVelocity_norm_eq_length hF]

private theorem measure_withDensity_planePathVelocity_Icc {F : C(I, Plane)} {K : ℝ≥0}
    (hF : LipschitzWith K F) {u v : ℝ} (hu : 0 ≤ u) (huv : u ≤ v) (hv : v ≤ 1) :
    ((volume : Measure ℝ).withDensity (fun t => ‖planePathVelocity F t‖ₑ)) (Icc u v) =
      eVariationOn (pathExtension F) (Icc u v) := by
  have hInt : IntervalIntegrable (planePathVelocity F) volume 0 1 :=
    ⟨integrable_planePathVelocity hF, by simp⟩
  have hSub : IntervalIntegrable (planePathVelocity F) volume u v := hInt.mono_set (by
    rw [uIcc_of_le huv, uIcc_of_le zero_le_one]
    exact Icc_subset_Icc hu hv)
  rw [withDensity_apply _ measurableSet_Icc, ← Measure.restrict_congr_set (Ioc_ae_eq_Icc (μ := volume)),
    ← ofReal_integral_norm_eq_lintegral_enorm hSub.1, ← intervalIntegral.integral_of_le huv]
  exact ofReal_integral_speed_eq_variation (lipschitzWith_pathExtension hF) huv
    (ae_hasDerivAt_planePathVelocity hF) hSub

private theorem variation_map_velocity_univ_le_length {X : Type*} [MeasurableSpace X]
    {F : C(I, Plane)} {K : ℝ≥0} (hF : LipschitzWith K F) {p : ℝ → X} (hp : Measurable p) :
    ((loopParameterMeasure.withDensityᵥ (planePathVelocity F)).map p).variation univ ≤
      eVariationOn F univ := by
  calc
    _ ≤ ((loopParameterMeasure.withDensityᵥ (planePathVelocity F)).variation.map p) univ :=
      VectorMeasure.variation_map_le univ
    _ = eVariationOn F univ := by
      rw [Measure.map_apply hp MeasurableSet.univ, preimage_univ, variation_velocity_univ_eq_length hF]

private theorem variation_map_velocity_eq_map_withDensity_of_injOn {X : Type*} [MeasurableSpace X]
    [MeasurableSpace.CountablySeparated X] {F : C(I, Plane)} {K : ℝ≥0} (hF : LipschitzWith K F)
    {p : ℝ → X} (hp : Measurable p) (hinj : InjOn p (Ioo 0 1)) :
    ((loopParameterMeasure.withDensityᵥ (planePathVelocity F)).map p).variation =
      (loopParameterMeasure.withDensity (fun t => ‖planePathVelocity F t‖ₑ)).map p := by
  let D := Ioo (0 : ℝ) 1
  have hD : MeasurableSet D := measurableSet_Ioo
  let : StandardBorelSpace D := hD.standardBorel
  let c : D → ℝ := Subtype.val
  let μ := Measure.comap c (volume : Measure ℝ)
  have hc : MeasurableEmbedding c := MeasurableEmbedding.subtype_coe hD
  have hpres : MeasurePreserving c μ loopParameterMeasure := by
    rw [loopParameterMeasure, ← restrict_Ioo_eq_restrict_Ioc]
    exact measurePreserving_subtype_coe hD
  have hpc : MeasurableEmbedding (p ∘ c) := (hp.comp hc.measurable).measurableEmbedding
    (fun x y hxy => Subtype.ext (hinj x.property y.property hxy))
  let ν := μ.withDensityᵥ (planePathVelocity F ∘ c)
  have hInt := integrable_planePathVelocity hF
  have hsrc : ν.map c = loopParameterMeasure.withDensityᵥ (planePathVelocity F) := by
    apply VectorMeasure.ext
    intro s hs
    rw [VectorMeasure.map_apply _ hc.measurable hs,
      withDensityᵥ_apply (hpres.integrable_comp_of_integrable hInt) (hc.measurable hs),
      withDensityᵥ_apply hInt hs, ← integral_indicator (hc.measurable hs), ← integral_indicator hs]
    simpa only [← indicator_comp_right, Function.comp_def] using
      hpres.integral_comp hc (s.indicator (planePathVelocity F))
  have hmap : (ν.map c).map p = ν.map (p ∘ c) := by
    apply VectorMeasure.ext
    intro s hs
    rw [VectorMeasure.map_apply _ hp hs, VectorMeasure.map_apply _ hc.measurable (hp hs),
      VectorMeasure.map_apply _ hpc.measurable hs]
    rfl
  rw [← Measure.variation_withDensityᵥ hInt, ← hsrc, hmap, hpc.variation_map, hc.variation_map,
    Measure.map_map hp hc.measurable]

private theorem variation_map_velocity_univ_eq_length_of_injOn {X : Type*} [MeasurableSpace X]
    [MeasurableSpace.CountablySeparated X] {F : C(I, Plane)} {K : ℝ≥0} (hF : LipschitzWith K F)
    {p : ℝ → X} (hp : Measurable p) (hinj : InjOn p (Ioo 0 1)) :
    ((loopParameterMeasure.withDensityᵥ (planePathVelocity F)).map p).variation univ =
      eVariationOn F univ := by
  rw [variation_map_velocity_eq_map_withDensity_of_injOn hF hp hinj,
    Measure.map_apply hp MeasurableSet.univ, preimage_univ,
    ← Measure.variation_withDensityᵥ (integrable_planePathVelocity hF), variation_velocity_univ_eq_length hF]

private theorem injOn_clampedExtension {X : Type*} {p : I → X}
    (hinj : InjOn p {t : I | 0 < t.val ∧ t.val < 1}) :
    InjOn (p ∘ projIcc 0 1 zero_le_one) (Ioo 0 1) := by
  intro s hs t ht hst
  have hs' := projIcc_of_mem zero_le_one (Ioo_subset_Icc_self hs)
  have ht' := projIcc_of_mem zero_le_one (Ioo_subset_Icc_self ht)
  have he := hinj (show projIcc 0 1 zero_le_one s ∈ _ from hs' ▸ hs)
    (show projIcc 0 1 zero_le_one t ∈ _ from ht' ▸ ht) hst
  rwa [hs', ht', Subtype.mk.injEq] at he

/-- The variation of a simple path current is the pushforward of its speed measure. -/
theorem variation_torusPathVectorMeasure_eq_map_speed (x : Plane) {a b : Torus basis}
    (γ : Path a b) (hx : (x : Torus basis) = a) {K : ℝ≥0} (hγ : LipschitzWith K γ)
    (hinj : InjOn γ {t : I | 0 < t.val ∧ t.val < 1}) :
    (torusPathVectorMeasure x γ hx).variation =
      (((volume : Measure ℝ).restrict (Ioo 0 1)).withDensity
        (fun t => ‖planePathVelocity (liftTorusPath basis x γ hx) t‖ₑ)).map γ.extend := by
  rw [restrict_Ioo_eq_restrict_Ioc]
  exact variation_map_velocity_eq_map_withDensity_of_injOn
    (lipschitzWith_liftTorusPath basis x γ hx hγ) γ.extend.continuous.measurable
    (injOn_clampedExtension hinj)

/-- A density of a simple torus path with respect to its variation pulls back to
its covering-plane velocity divided by speed wherever that speed is nonzero. -/
theorem ae_planePathVelocity_eq_smul_of_torusPath_polar (x : Plane) {a b : Torus basis}
    (γ : Path a b) (hx : (x : Torus basis) = a) {K : ℝ≥0} (hγ : LipschitzWith K γ)
    (hinj : InjOn γ {t : I | 0 < t.val ∧ t.val < 1})
    {g : Torus basis → Plane} (hg : Integrable g (torusPathVectorMeasure x γ hx).variation)
    (hU : (torusPathVectorMeasure x γ hx).variation.withDensityᵥ g =
      torusPathVectorMeasure x γ hx) :
    ∀ᵐ t ∂(volume : Measure ℝ).restrict (Ioo 0 1),
      planePathVelocity (liftTorusPath basis x γ hx) t =
        ‖planePathVelocity (liftTorusPath basis x γ hx) t‖ • g (γ.extend t) := by
  let D := Ioo (0 : ℝ) 1
  let μ := (volume : Measure ℝ).restrict D
  let p := γ.extend
  let v := planePathVelocity (liftTorusPath basis x γ hx)
  let ρ (t : ℝ) := ‖v t‖₊
  let ν := μ.withDensity (fun t => ρ t)
  let w (t : ℝ) := (ρ t : ℝ) • g (p t)
  have hD : MeasurableSet D := measurableSet_Ioo
  have hp : Measurable p := γ.extend.continuous.measurable
  have hμ : μ = loopParameterMeasure := restrict_Ioo_eq_restrict_Ioc
  have hv : Integrable v μ := by
    rw [hμ]
    exact integrable_planePathVelocity (lipschitzWith_liftTorusPath basis x γ hx hγ)
  have hρ : AEMeasurable ρ μ := hv.aemeasurable.nnnorm
  have hvar : (torusPathVectorMeasure x γ hx).variation = ν.map p :=
    variation_torusPathVectorMeasure_eq_map_speed x γ hx hγ hinj
  rw [hvar] at hg hU
  have hg' : Integrable (g ∘ p) ν :=
    (integrable_map_measure hg.aestronglyMeasurable hp.aemeasurable).mp hg
  have hw : Integrable w μ := (integrable_withDensity_iff_integrable_smul₀ hρ).mp hg'
  have hmap : (μ.withDensityᵥ v).map p = (ν.map p).withDensityᵥ g := by
    rw [hU, hμ]
    rfl
  let : StandardBorelSpace D := hD.standardBorel
  let c : D → ℝ := Subtype.val
  let e : D → Torus basis := p ∘ c
  have hc : Measurable c := (MeasurableEmbedding.subtype_coe hD).measurable
  have he : MeasurableEmbedding e := (hp.comp hc).measurableEmbedding
    (fun s t hst => Subtype.ext (injOn_clampedExtension hinj s.property t.property hst))
  apply hv.ae_eq_of_withDensityᵥ_eq hw
  apply VectorMeasure.ext
  intro B hB
  let A := e '' (c ⁻¹' B)
  have hA : MeasurableSet A := he.measurableSet_image.mpr (hc hB)
  have hPre : p ⁻¹' A ∩ D = B ∩ D := by
    ext t
    constructor
    · rintro ⟨⟨s, hs, hst⟩, ht⟩
      have heq : s = (⟨t, ht⟩ : D) := he.injective hst
      rw [heq] at hs
      exact ⟨hs, ht⟩
    · rintro ⟨htB, htD⟩
      exact ⟨⟨⟨t, htD⟩, htB, rfl⟩, htD⟩
  have hSet := congrArg (fun M : VectorMeasure (Torus basis) Plane => M A) hmap
  rw [VectorMeasure.map_apply _ hp hA, withDensityᵥ_apply hv (hp hA), withDensityᵥ_apply hg hA,
    setIntegral_map hA hg.aestronglyMeasurable hp.aemeasurable] at hSet
  change (∫ t in p ⁻¹' A, v t ∂μ) = ∫ t in p ⁻¹' A, g (p t) ∂ν at hSet
  rw [show ν = μ.withDensity (fun t => ρ t) from rfl,
    setIntegral_withDensity_eq_setIntegral_smul₀ hρ.restrict _ (hp hA)] at hSet
  change (∫ t in p ⁻¹' A, v t ∂μ) = ∫ t in p ⁻¹' A, w t ∂μ at hSet
  rw [withDensityᵥ_apply hv hB, withDensityᵥ_apply hw hB]
  unfold μ at hSet ⊢
  simpa only [Measure.restrict_restrict (hp hA), Measure.restrict_restrict hB, hPre] using hSet

/-- At almost every point for the variation of a simple torus path, a lifted
interior parameter has nonzero speed and tangent in the given polar direction. -/
theorem ae_exists_torusPath_derivative_of_polar (x : Plane) {a b : Torus basis}
    (γ : Path a b) (hx : (x : Torus basis) = a) {K : ℝ≥0} (hγ : LipschitzWith K γ)
    (hinj : InjOn γ {t : I | 0 < t.val ∧ t.val < 1})
    {g : Torus basis → Plane} (hg : Integrable g (torusPathVectorMeasure x γ hx).variation)
    (hU : (torusPathVectorMeasure x γ hx).variation.withDensityᵥ g =
      torusPathVectorMeasure x γ hx) :
    ∀ᵐ y ∂(torusPathVectorMeasure x γ hx).variation,
      ∃ t ∈ Ioo (0 : ℝ) 1, γ.extend t = y ∧ ∃ r : ℝ, 0 < r ∧
        HasDerivAt (pathExtension (liftTorusPath basis x γ hx)) (r • g y) t := by
  let F := liftTorusPath basis x γ hx
  let v := planePathVelocity F
  let D := Ioo (0 : ℝ) 1
  let μ := (volume : Measure ℝ).restrict D
  let ν := μ.withDensity (fun t => ‖v t‖ₑ)
  let p := γ.extend
  have hp : Measurable p := p.continuous.measurable
  have hD : MeasurableSet D := measurableSet_Ioo
  have hF := lipschitzWith_liftTorusPath basis x γ hx hγ
  have hv : Integrable v μ := by
    rw [show μ = loopParameterMeasure from restrict_Ioo_eq_restrict_Ioc]
    exact integrable_planePathVelocity hF
  have hGood : ∀ᵐ t ∂ν,
      t ∈ D ∧ 0 < ‖v t‖ ∧ HasDerivAt (pathExtension F) (‖v t‖ • g (p t)) t := by
    apply (ae_withDensity_iff' hv.aemeasurable.enorm).mpr
    filter_upwards [ae_restrict_mem hD,
      ae_mono Measure.restrict_le_self (ae_hasDerivAt_planePathVelocity hF),
      ae_planePathVelocity_eq_smul_of_torusPath_polar x γ hx hγ hinj hg hU] with t ht hd he hspeed
    exact ⟨ht, norm_pos_iff.mpr (fun hz => hspeed (by simp [hz])), he ▸ hd⟩
  let B := {t | ¬ (t ∈ D ∧ 0 < ‖v t‖ ∧
    HasDerivAt (pathExtension F) (‖v t‖ • g (p t)) t)}
  obtain ⟨N, hBN, hN, hνN⟩ := exists_measurable_superset_of_null (s := B) (ae_iff.mp hGood)
  let : StandardBorelSpace D := hD.standardBorel
  let c : D → ℝ := Subtype.val
  have hc : Measurable c := (MeasurableEmbedding.subtype_coe hD).measurable
  have he : MeasurableEmbedding (p ∘ c) := (hp.comp hc).measurableEmbedding
    (fun s t hst => Subtype.ext (injOn_clampedExtension hinj s.property t.property hst))
  let A := (p ∘ c) '' (c ⁻¹' Nᶜ)
  have hA : MeasurableSet A := he.measurableSet_image.mpr (hc hN.compl)
  rw [variation_torusPathVectorMeasure_eq_map_speed x γ hx hγ hinj]
  change ∀ᵐ y ∂ν.map p, _
  have hIn : ∀ᵐ t ∂ν, p t ∈ A := by
    filter_upwards [hGood, show ∀ᵐ t ∂ν, t ∉ N from ae_iff.mpr (by simpa using hνN)]
      with t ht htN
    exact ⟨⟨t, ht.1⟩, htN, rfl⟩
  filter_upwards [(ae_map_iff hp.aemeasurable hA).mpr hIn] with y hy
  obtain ⟨t, ht, rfl⟩ := hy
  have hNot : c t ∉ B := fun h => ht (hBN h)
  have h := not_not.mp hNot
  exact ⟨c t, h.1, rfl, ‖v (c t)‖, h.2.1, h.2.2⟩

/-- The plane path current has mass at most the path's arc length. -/
theorem variation_planePathVectorMeasure_univ_le_length {F : C(I, Plane)}
    {K : ℝ≥0} (hF : LipschitzWith K F) :
    (planePathVectorMeasure F).variation univ ≤ eVariationOn F univ :=
  variation_map_velocity_univ_le_length hF (F.continuous.comp continuous_projIcc).measurable

/-- The torus loop current has mass at most the arc length of the loop. -/
theorem variation_torusLoopVectorMeasure_univ_le_length (x : Plane)
    (γ : Path (x : Torus basis) (x : Torus basis)) {K : ℝ≥0} (hγ : LipschitzWith K γ) :
    (torusLoopVectorMeasure x γ).variation univ ≤ eVariationOn γ univ := by
  have hF := lipschitzWith_liftTorusLoop basis x γ hγ
  have h := variation_map_velocity_univ_le_length hF γ.extend.continuous.measurable
  exact h.trans (eVariationOn_liftTorusLoop basis x γ).le

/-- A simple plane path, possibly closed at its endpoints, has mass equal to its length. -/
theorem variation_planePathVectorMeasure_univ_eq_length_of_injOn {F : C(I, Plane)}
    {K : ℝ≥0} (hF : LipschitzWith K F)
    (hinj : InjOn F {t : I | 0 < t.val ∧ t.val < 1}) :
    (planePathVectorMeasure F).variation univ = eVariationOn F univ :=
  variation_map_velocity_univ_eq_length_of_injOn hF
    (F.continuous.comp continuous_projIcc).measurable (injOn_clampedExtension hinj)

/-- A simple Lipschitz torus path has mass equal to its length. -/
theorem variation_torusPathVectorMeasure_univ_eq_length_of_injOn (x : Plane) {a b : Torus basis}
    (γ : Path a b) (hx : (x : Torus basis) = a) {K : ℝ≥0} (hγ : LipschitzWith K γ)
    (hinj : InjOn γ {t : I | 0 < t.val ∧ t.val < 1}) :
    (torusPathVectorMeasure x γ hx).variation univ = eVariationOn γ univ := by
  have hF := lipschitzWith_liftTorusPath basis x γ hx hγ
  rw [← eVariationOn_liftTorusPath basis x γ hx]
  exact variation_map_velocity_univ_eq_length_of_injOn hF γ.extend.continuous.measurable
    (injOn_clampedExtension hinj)

/-- A simple Lipschitz torus loop has mass equal to its length. -/
theorem variation_torusLoopVectorMeasure_univ_eq_length_of_injOn (x : Plane)
    (γ : Path (x : Torus basis) (x : Torus basis)) {K : ℝ≥0} (hγ : LipschitzWith K γ)
    (hinj : InjOn γ {t : I | 0 < t.val ∧ t.val < 1}) :
    (torusLoopVectorMeasure x γ).variation univ = eVariationOn γ univ :=
  variation_torusPathVectorMeasure_univ_eq_length_of_injOn x γ rfl hγ hinj

private theorem image_clampedExtension_Icc {X : Type*} (p : I → X) :
    (p ∘ projIcc 0 1 zero_le_one) '' (Icc 0 1 : Set ℝ) = range p := by
  rw [image_comp]
  have hr : projIcc 0 1 zero_le_one '' (Icc 0 1 : Set ℝ) = univ := by
    apply eq_univ_of_forall
    intro t
    exact ⟨t.val, t.property, projIcc_of_mem zero_le_one t.property⟩
  rw [hr, image_univ]

/-- The mass measure of an injective plane arc is length measure on its image. -/
theorem variation_planePathVectorMeasure_eq_hausdorffMeasure {F : C(I, Plane)}
    {K : ℝ≥0} (hF : LipschitzWith K F)
    (hinj : InjOn F {t : I | 0 < t.val ∧ t.val < 1}) :
    (planePathVectorMeasure F).variation = (μH[1] : Measure Plane).restrict (range F) := by
  change ((loopParameterMeasure.withDensityᵥ (planePathVelocity F)).map (pathExtension F)).variation = _
  rw [variation_map_velocity_eq_map_withDensity_of_injOn hF (lipschitzWith_pathExtension hF).continuous.measurable
      (injOn_clampedExtension hinj), loopParameterMeasure, ← restrict_Ioo_eq_restrict_Ioc,
    ← restrict_withDensity measurableSet_Ioo]
  have h := map_restrict_eq_hausdorffMeasure_of_subinterval_length (lipschitzWith_pathExtension hF)
    zero_le_one (injOn_clampedExtension hinj) (fun _ _ => measure_withDensity_planePathVelocity_Icc hF)
  change _ = (μH[1] : Measure Plane).restrict ((F ∘ projIcc 0 1 zero_le_one) '' Icc 0 1) at h
  rwa [image_clampedExtension_Icc] at h

/-- If a simple planar path measure is carried by a closed set, its
whole image lies in that set. -/
theorem range_subset_of_variation_planePathVectorMeasure_compl_eq_zero {F : C(I, Plane)}
    {K : ℝ≥0} (hF : LipschitzWith K F) (hSimple : InjOn F {t : I | 0 < t.val ∧ t.val < 1})
    {s : Set Plane} (hs : IsClosed s) (hZero : (planePathVectorMeasure F).variation sᶜ = 0) : range F ⊆ s := by
  let f := pathExtension F
  have hf : Continuous f := (lipschitzWith_pathExtension hF).continuous
  have hIn (t : ℝ) (ht : t ∈ Ioo (0 : ℝ) 1) : f t ∈ s := by
    by_contra hNot
    let U := f ⁻¹' sᶜ ∩ Ioo (0 : ℝ) 1
    have hOpen : IsOpen U := (hs.isOpen_compl.preimage hf).inter isOpen_Ioo
    obtain ⟨ε, hε, hBall⟩ := Metric.isOpen_iff.mp hOpen t ⟨hNot, ht⟩
    let a := t - ε / 2
    let b := t + ε / 2
    have hab : a < b := by dsimp [a, b]; linarith
    have hSub : Icc a b ⊆ U := by
      intro x hx
      apply hBall
      rw [Metric.mem_ball, Real.dist_eq, abs_lt]
      have h₁ := hx.1
      have h₂ := hx.2
      dsimp [a, b] at h₁ h₂
      constructor <;> linarith
    have ha := hSub (left_mem_Icc.mpr hab.le)
    have hb := hSub (right_mem_Icc.mpr hab.le)
    have hNe : f a ≠ f b :=
      (injOn_clampedExtension hSimple).ne ha.2 hb.2 hab.ne
    let μ := (volume : Measure ℝ).withDensity (fun t => ‖planePathVelocity F t‖ₑ)
    have hPos : 0 < μ (Icc a b) := by
      change 0 < (volume.withDensity fun t => ‖planePathVelocity F t‖ₑ) (Icc a b)
      rw [measure_withDensity_planePathVelocity_Icc hF ha.2.1.le hab.le hb.2.2.le]
      exact (edist_pos.mpr hNe).trans_le (eVariationOn.edist_le f
        (left_mem_Icc.mpr hab.le) (right_mem_Icc.mpr hab.le))
    have hMap : (planePathVectorMeasure F).variation = (μ.restrict (Ioc 0 1)).map f := by
      change ((loopParameterMeasure.withDensityᵥ (planePathVelocity F)).map f).variation = _
      rw [variation_map_velocity_eq_map_withDensity_of_injOn hF hf.measurable (injOn_clampedExtension hSimple),
        loopParameterMeasure, ← restrict_withDensity measurableSet_Ioc]
    rw [hMap, Measure.map_apply hf.measurable hs.measurableSet.compl] at hZero
    have hLe : (μ.restrict (Ioc 0 1)) (Icc a b) ≤ (μ.restrict (Ioc 0 1)) (f ⁻¹' sᶜ) :=
      measure_mono (fun _ hp => (hSub hp).1)
    rw [hZero, Measure.restrict_apply measurableSet_Icc,
      inter_eq_left.mpr (fun _ hp => Ioo_subset_Ioc_self (hSub hp).2)] at hLe
    exact hPos.not_ge hLe
  have hAll : Icc (0 : ℝ) 1 ⊆ f ⁻¹' s := by
    rw [← closure_Ioo (by norm_num : (0 : ℝ) ≠ 1)]
    exact closure_minimal hIn (hs.preimage hf)
  rintro p ⟨t, rfl⟩
  have he : f t.val = F t := congrArg F (projIcc_of_mem zero_le_one t.property)
  exact he ▸ hAll t.property

/-- The mass measure of a torus arc injective on the interior is length
measure restricted to the arc image. -/
theorem variation_torusPathVectorMeasure_eq_hausdorffMeasure (x : Plane) {a b : Torus basis}
    (γ : Path a b) (hx : (x : Torus basis) = a) {K : ℝ≥0} (hγ : LipschitzWith K γ)
    (hinj : InjOn γ {t : I | 0 < t.val ∧ t.val < 1}) :
    (torusPathVectorMeasure x γ hx).variation = (μH[1] : Measure (Torus basis)).restrict (range γ) := by
  let F := liftTorusPath basis x γ hx
  have hF := lipschitzWith_liftTorusPath basis x γ hx hγ
  have hp : LipschitzWith K γ.extend := by
    change LipschitzWith K ((γ : I → Torus basis) ∘ projIcc 0 1 zero_le_one)
    simpa only [mul_one] using hγ.comp (LipschitzWith.projIcc (by norm_num : (0 : ℝ) ≤ 1))
  have hv (a b : ℝ) : eVariationOn (pathExtension F) (Icc a b) = eVariationOn γ.extend (Icc a b) := by
    let c := projIcc (0 : ℝ) 1 zero_le_one
    have hm := (monotone_projIcc zero_le_one : Monotone c).monotoneOn (Icc a b)
    have hc : (c '' Icc a b).OrdConnected :=
      (isPreconnected_Icc.image c continuous_projIcc.continuousOn).ordConnected
    have he := eVariationOn_projectedPath_eq_on basis F hc
    rw [liftTorusPath_lifts basis x γ hx] at he
    change eVariationOn ((F : I → Plane) ∘ c) (Icc a b) =
      eVariationOn ((γ : I → Torus basis) ∘ c) (Icc a b)
    rw [eVariationOn.comp_eq_of_monotoneOn F c hm, eVariationOn.comp_eq_of_monotoneOn γ c hm]
    exact he.symm
  change ((loopParameterMeasure.withDensityᵥ (planePathVelocity F)).map γ.extend).variation = _
  rw [variation_map_velocity_eq_map_withDensity_of_injOn hF hp.continuous.measurable (injOn_clampedExtension hinj),
    loopParameterMeasure, ← restrict_Ioo_eq_restrict_Ioc, ← restrict_withDensity measurableSet_Ioo]
  have h := map_restrict_eq_hausdorffMeasure_of_subinterval_length hp zero_le_one (injOn_clampedExtension hinj)
    (fun a b ha hab hb => (measure_withDensity_planePathVelocity_Icc hF ha hab hb).trans (hv a b))
  change _ = (μH[1] : Measure (Torus basis)).restrict (((γ : I → Torus basis) ∘ projIcc 0 1 zero_le_one) '' Icc 0 1) at h
  rwa [image_clampedExtension_Icc] at h

/-- For a simple Lipschitz torus loop, the current mass measure is the
one-dimensional Hausdorff measure restricted to the loop image. -/
theorem variation_torusLoopVectorMeasure_eq_hausdorffMeasure (x : Plane)
    (γ : Path (x : Torus basis) (x : Torus basis)) {K : ℝ≥0} (hγ : LipschitzWith K γ)
    (hinj : InjOn γ {t : I | 0 < t.val ∧ t.val < 1}) :
    (torusLoopVectorMeasure x γ).variation = (μH[1] : Measure (Torus basis)).restrict (range γ) :=
  variation_torusPathVectorMeasure_eq_hausdorffMeasure x γ rfl hγ hinj

/-- Integration of the path velocity gives the displacement of its lift. -/
theorem torusPathVectorMeasure_univ (x : Plane) {a b : Torus basis} (γ : Path a b)
    (hx : (x : Torus basis) = a) {K : ℝ≥0} (hγ : LipschitzWith K γ) :
    torusPathVectorMeasure x γ hx univ = liftTorusPath basis x γ hx 1 - x := by
  have hF := lipschitzWith_liftTorusPath basis x γ hx hγ
  rw [torusPathVectorMeasure, VectorMeasure.map_apply _ γ.extend.continuous.measurable MeasurableSet.univ,
    preimage_univ, withDensityᵥ_apply (integrable_planePathVelocity hF) MeasurableSet.univ,
    Measure.restrict_univ, integral_planePathVelocity hF, liftTorusPath_zero]

/-- Integrating the loop velocity yields exactly its lifted lattice winding. -/
theorem torusLoopVectorMeasure_univ (x : Plane) (γ : Path (x : Torus basis) (x : Torus basis))
    {K : ℝ≥0} (hγ : LipschitzWith K γ) :
    torusLoopVectorMeasure x γ univ = (torusLoopWinding basis x γ : Plane) :=
  torusPathVectorMeasure_univ x γ rfl hγ

/-- The mass of the loop current bounds the norm of its lattice winding. -/
theorem torusLoopWinding_enorm_le_variation (x : Plane) (γ : Path (x : Torus basis) (x : Torus basis))
    {K : ℝ≥0} (hγ : LipschitzWith K γ) :
    ‖(torusLoopWinding basis x γ : Plane)‖ₑ ≤ (torusLoopVectorMeasure x γ).variation univ := by
  rw [← torusLoopVectorMeasure_univ x γ hγ]
  exact (torusLoopVectorMeasure x γ).enorm_measure_le_variation univ

/-- A closed plane path admits an integer density on its initial-point
ball with the sharp mass bound and the velocity integral as boundary. -/
theorem exists_integralDensity_of_closed_planePath {F : C(I, Plane)} {K : ℝ≥0}
    (hF : LipschitzWith K F) (hclosed : F 0 = F 1) :
    ∃ U : Lp ℝ 1 (volume : Measure Plane), (∀ᵐ p ∂(volume : Measure Plane), ∃ k : ℤ, U p = k) ∧
      ‖U‖ ≤ (K : ℝ)^2 / (4 * Real.pi) ∧
      (∀ᵐ p ∂(volume : Measure Plane), p ∉ Metric.closedBall (F 0) K → U p = 0) ∧
      ∀ ω : Plane → Plane →L[ℝ] ℝ, ContDiff ℝ 1 ω →
        (∫ p, U p * planarExteriorDerivativeCoefficient ω p) =
          ∫ t in Ioc (0 : ℝ) 1, ω (F (projIcc 0 1 zero_le_one t)) (planePathVelocity F t) := by
  have hc : pathExtension F 0 = pathExtension F 1 := by rwa [pathExtension_zero, pathExtension_one]
  have hInt : IntervalIntegrable (planePathVelocity F) volume 0 1 :=
    ⟨integrable_planePathVelocity hF, by simp⟩
  obtain ⟨u, hu, hm, hs, hbd⟩ := exists_integral_planar_filling_of_closed_lipschitz_sharp
    (lipschitzWith_pathExtension hF) hc (ae_hasDerivAt_planePathVelocity hF) hInt
  refine ⟨u, hu, hm, ?_, fun ω hω => ?_⟩
  · simpa only [pathExtension_zero] using hs
  · simpa only [intervalIntegral.integral_of_le zero_le_one, pathExtension] using hbd ω hω

/-- The closed path's integer filling is supported within one arc length
of its initial point, with mass at most length squared divided by `4π`. -/
theorem exists_integralDensity_of_closed_planePath_length {F : C(I, Plane)} {K : ℝ≥0}
    (hF : LipschitzWith K F) (hclosed : F 0 = F 1) :
    let L := (eVariationOn F univ).toReal
    ∃ U : Lp ℝ 1 (volume : Measure Plane), (∀ᵐ p ∂(volume : Measure Plane), ∃ k : ℤ, U p = k) ∧
      ‖U‖ ≤ L^2 / (4 * Real.pi) ∧
      (∀ᵐ p ∂(volume : Measure Plane), p ∉ Metric.closedBall (F 0) L → U p = 0) ∧
      ∀ ω : Plane → Plane →L[ℝ] ℝ, ContDiff ℝ 1 ω →
        (∫ p, U p * planarExteriorDerivativeCoefficient ω p) =
          ∫ t in Ioc (0 : ℝ) 1, ω (F (projIcc 0 1 zero_le_one t)) (planePathVelocity F t) := by
  have hc : pathExtension F 0 = pathExtension F 1 := by rwa [pathExtension_zero, pathExtension_one]
  obtain ⟨u, hu, hm, hs, hbd⟩ := exists_integral_planar_filling_of_closed_lipschitz_length
    (lipschitzWith_pathExtension hF) hc (ae_hasDerivAt_planePathVelocity hF)
  refine ⟨u, hu, ?_, ?_, fun ω hω => ?_⟩
  · simpa only [eVariationOn_pathExtension] using hm
  · simpa only [eVariationOn_pathExtension, pathExtension_zero] using hs
  · simpa only [intervalIntegral.integral_of_le zero_le_one, pathExtension] using hbd ω hω

/-- The plane lift of a zero-winding Lipschitz torus loop bounds an
integer density. Lattice projection gives a torus density with the loop
as boundary and mass at most the square of its length divided by `4π`. -/
theorem exists_integralDensity_of_zero_winding_torusLoop_length (x : Plane)
    (γ : Path (x : Torus basis) (x : Torus basis)) {K : ℝ≥0} (hγ : LipschitzWith K γ)
    (hw : torusLoopWinding basis x γ = 0) :
    ∃ U : Lp ℝ 1 (latticeArea basis), (∀ᵐ q ∂latticeArea basis, ∃ k : ℤ, U q = k) ∧
      ‖U‖ ≤ (eVariationOn γ univ).toReal^2 / (4 * Real.pi) ∧
      ∀ ω : ContinuousOneForm basis, ContDiff ℝ 1 (fun p : Plane => ω (p : Torus basis)) →
        (∫ q, U q * exteriorDerivativeCoefficient ω q ∂latticeArea basis) =
          ∫ t, ω (γ.extend t) (planePathVelocity (liftTorusLoop basis x γ) t) ∂loopParameterMeasure := by
  let F := liftTorusLoop basis x γ
  have hF := lipschitzWith_liftTorusLoop basis x γ hγ
  have hw' := congrArg Subtype.val hw
  change F 1 - x = 0 at hw'
  have hc : F 0 = F 1 := (liftTorusLoop_zero basis x γ).trans (sub_eq_zero.mp hw').symm
  obtain ⟨u, hu, hm, _, hbd⟩ := exists_integralDensity_of_closed_planePath_length hF hc
  refine ⟨projectPlanarDensityL1 basis u, ae_projectPlanarDensityL1_integer basis u hu,
    (norm_projectPlanarDensityL1_le basis u).trans (by simpa only [F, eVariationOn_liftTorusLoop] using hm), ?_⟩
  intro ω hω
  let ω₀ (p : Plane) := ω (p : Torus basis)
  let ψ : C(Torus basis, ℝ) := ⟨exteriorDerivativeCoefficient ω,
    LatticePolygon.continuous_exteriorDerivativeCoefficient ω hω⟩
  have hD (p : Plane) : ψ (p : Torus basis) = planarExteriorDerivativeCoefficient ω₀ p := by
    simp only [ψ, ContinuousMap.coe_mk, exteriorDerivativeCoefficient, testDerivative_coe,
      planarExteriorDerivativeCoefficient, ω₀]
  have hproj (t : ℝ) : (pathExtension F t : Torus basis) = γ.extend t :=
    congrFun (liftTorusLoop_lifts basis x γ) (projIcc 0 1 zero_le_one t)
  change (∫ q, projectPlanarDensityL1 basis u q * ψ q ∂latticeArea basis) = _
  rw [integral_projectPlanarDensityL1_mul basis u ψ]
  simp_rw [hD]
  rw [hbd ω₀ hω]
  change (∫ t, ω (pathExtension F t : Torus basis) (planePathVelocity F t) ∂loopParameterMeasure) = _
  exact integral_congr_ae (Filter.Eventually.of_forall fun t =>
    congrArg (fun q : Torus basis => ω q (planePathVelocity F t)) (hproj t))

/-- The length-based filling bound also gives the squared Lipschitz bound. -/
theorem exists_integralDensity_of_zero_winding_torusLoop (x : Plane)
    (γ : Path (x : Torus basis) (x : Torus basis)) {K : ℝ≥0} (hγ : LipschitzWith K γ)
    (hw : torusLoopWinding basis x γ = 0) :
    ∃ U : Lp ℝ 1 (latticeArea basis), (∀ᵐ q ∂latticeArea basis, ∃ k : ℤ, U q = k) ∧
      ‖U‖ ≤ (K : ℝ)^2 / (4 * Real.pi) ∧
      ∀ ω : ContinuousOneForm basis, ContDiff ℝ 1 (fun p : Plane => ω (p : Torus basis)) →
        (∫ q, U q * exteriorDerivativeCoefficient ω q ∂latticeArea basis) =
          ∫ t, ω (γ.extend t) (planePathVelocity (liftTorusLoop basis x γ) t) ∂loopParameterMeasure := by
  obtain ⟨u, hu, hm, hbd⟩ := exists_integralDensity_of_zero_winding_torusLoop_length x γ hγ hw
  have hL : (eVariationOn γ univ).toReal ≤ (K : ℝ) := by
    have h := eVariationOn_Icc_le_of_lipschitz
      (lipschitzWith_pathExtension (lipschitzWith_liftTorusLoop basis x γ hγ)) 0 1
    rw [eVariationOn_pathExtension, eVariationOn_liftTorusLoop, sub_zero, ENNReal.ofReal_one, mul_one] at h
    exact ENNReal.toReal_mono ENNReal.coe_ne_top h
  exact ⟨u, hu, hm.trans (div_le_div_of_nonneg_right ((sq_le_sq₀ ENNReal.toReal_nonneg K.coe_nonneg).2 hL)
    (by positivity)), hbd⟩

/-- An exact one-form evaluates on a Lipschitz torus path by its endpoint difference. -/
theorem integral_planePathVelocity_exact_torusPath_eq_sub (x : Plane) {a b : Torus basis}
    (γ : Path a b) (hx : (x : Torus basis) = a) {K : ℝ≥0} (hγ : LipschitzWith K γ)
    (ψ : C(Torus basis, ℝ)) (hψ : ψ ∈ differentiableTestAlgebra basis) :
    (∫ t in Ioc (0 : ℝ) 1, testDerivative ψ (γ.extend t) (planePathVelocity (liftTorusPath basis x γ hx) t)) =
      ψ b - ψ a := by
  let F := liftTorusPath basis x γ hx
  have hF : LipschitzWith K F := lipschitzWith_liftTorusPath basis x γ hx hγ
  let d : C(Torus basis, Plane →L[ℝ] ℝ) := ⟨testDerivative ψ, continuous_testDerivative hψ⟩
  have hψ' : ContDiff ℝ 1 (fun u : Plane => ψ (u : Torus basis)) := hψ
  have hLip : LipschitzWith ‖d‖₊ (fun u : Plane => ψ (u : Torus basis)) := by
    apply lipschitzWith_of_nnnorm_fderiv_le (hψ'.differentiable one_ne_zero)
    intro u
    rw [← testDerivative_coe ψ u, ← NNReal.coe_le_coe]
    exact d.norm_coe_le_norm (u : Torus basis)
  let H (t : ℝ) := ψ ((pathExtension F t : Plane) : Torus basis)
  have hAC : AbsolutelyContinuousOnInterval H 0 1 :=
    (hLip.comp (lipschitzWith_pathExtension hF)).lipschitzOnWith.absolutelyContinuousOnInterval
  have hproj (t : ℝ) : (pathExtension F t : Torus basis) = γ.extend t :=
    congrFun (liftTorusPath_lifts basis x γ hx) (projIcc 0 1 zero_le_one t)
  have hEq : (fun t => testDerivative ψ (γ.extend t) (planePathVelocity F t))
      =ᵐ[loopParameterMeasure] deriv H := by
    filter_upwards [ae_restrict_of_ae (ae_hasDerivAt_planePathVelocity hF)] with t ht
    rw [← hproj t]
    exact ((hasFDerivAt_testDerivative hψ (pathExtension F t)).comp_hasDerivAt t ht).deriv.symm
  rw [integral_congr_ae hEq, ← intervalIntegral.integral_of_le zero_le_one, hAC.integral_deriv_eq_sub]
  change ψ (pathExtension F 1 : Torus basis) - ψ (pathExtension F 0 : Torus basis) = ψ b - ψ a
  rw [hproj, hproj, γ.extend_one, γ.extend_zero]

/-- A Lipschitz torus loop evaluates to zero on exact one-forms. -/
theorem integral_planePathVelocity_exact_torusLoop_eq_zero (x : Plane)
    (γ : Path (x : Torus basis) (x : Torus basis)) {K : ℝ≥0} (hγ : LipschitzWith K γ)
    (ψ : C(Torus basis, ℝ)) (hψ : ψ ∈ differentiableTestAlgebra basis) :
    ∫ t in Ioc (0 : ℝ) 1, testDerivative ψ (γ.extend t) (planePathVelocity (liftTorusLoop basis x γ) t) = 0 := by
  simpa only [sub_self, liftTorusLoop] using integral_planePathVelocity_exact_torusPath_eq_sub x γ rfl hγ ψ hψ

/-- Pushing a torus loop measure forward by a measurable lift that agrees
with the path lift gives the vector measure of the lifted plane path. -/
theorem map_torusLoopVectorMeasure_eq_planePathVectorMeasure (x : Plane)
    (γ : Path (x : Torus basis) (x : Torus basis)) {L : Torus basis → Plane} (hL : Measurable L)
    (hCoherent : L ∘ γ = liftTorusLoop basis x γ) :
    (torusLoopVectorMeasure x γ).map L = planePathVectorMeasure (liftTorusLoop basis x γ) := by
  let F := liftTorusLoop basis x γ
  have hF : Continuous (pathExtension F) := F.continuous.comp continuous_projIcc
  apply VectorMeasure.ext
  intro s hs
  rw [VectorMeasure.map_apply _ hL hs, torusLoopVectorMeasure, torusPathVectorMeasure,
    VectorMeasure.map_apply _ γ.extend.continuous.measurable (hL hs), planePathVectorMeasure,
    VectorMeasure.map_apply _ hF.measurable hs]
  congr 1
  ext t
  change L (γ (projIcc 0 1 zero_le_one t)) ∈ s ↔ F (projIcc 0 1 zero_le_one t) ∈ s
  have he : L (γ (projIcc 0 1 zero_le_one t)) = F (projIcc 0 1 zero_le_one t) :=
    congrFun hCoherent (projIcc 0 1 zero_le_one t)
  rw [he]

/-- Cancellation of torus loop vector measures is preserved by a single
measurable lift agreeing with the lift on each loop. -/
theorem hasSum_planePathVectorMeasure_eq_zero_of_coherent_torus_cancellation {J : Type*}
    (x : J → Plane) (γ : ∀ j, Path (x j : Torus basis) (x j : Torus basis))
    {L : Torus basis → Plane} (hL : Measurable L)
    (hCoherent : ∀ j, L ∘ γ j = liftTorusLoop basis (x j) (γ j))
    (hzero : ∀ s : Set (Torus basis), MeasurableSet s → HasSum (fun j => torusLoopVectorMeasure (x j) (γ j) s) 0)
    (s : Set Plane) (hs : MeasurableSet s) :
    HasSum (fun j => planePathVectorMeasure (liftTorusLoop basis (x j) (γ j)) s) 0 := by
  have he : (fun j => planePathVectorMeasure (liftTorusLoop basis (x j) (γ j)) s) =
      fun j => torusLoopVectorMeasure (x j) (γ j) (L ⁻¹' s) := by
    funext j
    rw [← map_torusLoopVectorMeasure_eq_planePathVectorMeasure _ _ hL (hCoherent j),
      VectorMeasure.map_apply _ hL hs]
  rw [he]
  exact hzero _ (hL hs)

end MinMax.FlatTorus
