import MinMax.FlatTorus.PlanarLiftedLoopFamilies
import MinMax.VolumeSpectrum.SignedRiesz
import Mathlib.Analysis.Normed.Module.HahnBanach
import Mathlib.Topology.Compactification.OnePoint.Basic

/-!
# The vector measure boundary of a planar BV density

Extend the bounded directional derivative functionals to continuous
tests on the one-point compactification. The signed Riesz measures give
the coordinates of the planar boundary.
-/

namespace MinMax.FlatTorus

open Filter Function MeasureTheory Metric Set Topology
open scoped ENNReal

local instance : MeasurableSpace (OnePoint Plane) := borel _
local instance : BorelSpace (OnePoint Plane) := ⟨rfl⟩

private def planarSmoothTests : Submodule ℝ (Plane → ℝ) where
  carrier := {ψ | ContDiff ℝ 1 ψ ∧ HasCompactSupport ψ}
  zero_mem' := ⟨contDiff_const, HasCompactSupport.zero⟩
  add_mem' hf hg := ⟨hf.1.add hg.1, hf.2.add hg.2⟩
  smul_mem' a _ hf := ⟨hf.1.const_smul a, hf.2.comp_left (g := fun t : ℝ => a • t) (smul_zero a)⟩

private noncomputable def extendPlanarTest (ψ : planarSmoothTests) : C(OnePoint Plane, ℝ) :=
  OnePoint.continuousMapMk ⟨ψ, ψ.property.1.continuous⟩ 0
    (tendsto_const_nhds.congr' (hasCompactSupport_iff_eventuallyEq.mp ψ.property.2).symm)

@[simp] private theorem extendPlanarTest_apply_coe (ψ : planarSmoothTests) (p : Plane) :
    extendPlanarTest ψ (p : OnePoint Plane) = ψ.val p := rfl

@[simp] private theorem extendPlanarTest_apply_infty (ψ : planarSmoothTests) :
    extendPlanarTest ψ OnePoint.infty = 0 := rfl

private noncomputable def extendPlanarTestLinear : planarSmoothTests →ₗ[ℝ] C(OnePoint Plane, ℝ) where
  toFun := extendPlanarTest
  map_add' ψ φ := by
    ext p
    cases p using OnePoint.rec
    · simp only [extendPlanarTest_apply_infty, ContinuousMap.add_apply, add_zero]
    · rfl
  map_smul' a ψ := by
    ext p
    cases p using OnePoint.rec
    · simp only [extendPlanarTest_apply_infty, ContinuousMap.smul_apply, smul_zero]
    · rfl

private theorem extendPlanarTestLinear_injective : Injective extendPlanarTestLinear := by
  intro ψ φ h
  apply Subtype.ext
  funext p
  exact congrArg (fun ω : C(OnePoint Plane, ℝ) => ω (p : OnePoint Plane)) h

private theorem integrable_planarTestDirectionalDerivative (u : Lp ℝ 1 (volume : Measure Plane))
    (ψ : planarSmoothTests) (v : Plane) : Integrable (fun x => u x * fderiv ℝ ψ.val x v) volume := by
  have hd : Continuous (fun x => fderiv ℝ ψ.val x v) :=
    (ψ.property.1.continuous_fderiv one_ne_zero).clm_apply continuous_const
  obtain ⟨A, hA⟩ := (ψ.property.2.fderiv_apply (𝕜 := ℝ) v).exists_bound_of_continuous hd
  exact (L1.integrable_coeFn u).mul_bdd hd.aestronglyMeasurable (Eventually.of_forall hA)

private noncomputable def planarTestDirectionalAction (u : Lp ℝ 1 (volume : Measure Plane))
    (v : Plane) : planarSmoothTests →ₗ[ℝ] ℝ where
  toFun ψ := ∫ x, u x * fderiv ℝ ψ.val x v
  map_add' ψ φ := by
    have he (x : Plane) : fderiv ℝ (ψ + φ).val x v = fderiv ℝ ψ.val x v + fderiv ℝ φ.val x v := by
      change fderiv ℝ (ψ.val + φ.val) x v = _
      rw [fderiv_add (ψ.property.1.differentiable one_ne_zero x) (φ.property.1.differentiable one_ne_zero x), add_apply]
    simp_rw [he, mul_add]
    exact integral_add (integrable_planarTestDirectionalDerivative u ψ v) (integrable_planarTestDirectionalDerivative u φ v)
  map_smul' a ψ := by
    have he (x : Plane) : fderiv ℝ (a • ψ).val x v = a * fderiv ℝ ψ.val x v := by
      change fderiv ℝ (a • ψ.val) x v = _
      rw [fderiv_const_smul (ψ.property.1.differentiable one_ne_zero x) a, smul_apply, smul_eq_mul]
    simp_rw [he]
    change (∫ x, u x * (a * fderiv ℝ ψ.val x v)) = a * ∫ x, u x * fderiv ℝ ψ.val x v
    rw [← integral_const_mul]
    exact integral_congr_ae (Eventually.of_forall fun x => by ring)

private theorem norm_planarTestDirectionalAction_le (u : Lp ℝ 1 (volume : Measure Plane))
    {B : ℝ} (hV : PlanarVariationBound u B) (v : Plane) (ψ : planarSmoothTests) :
    ‖planarTestDirectionalAction u v ψ‖ ≤ (B * ‖v‖) * ‖extendPlanarTestLinear ψ‖ := by
  let C := ‖extendPlanarTestLinear ψ‖
  rcases eq_or_lt_of_le (norm_nonneg (extendPlanarTestLinear ψ)) with hZero | hC
  · have he : extendPlanarTestLinear ψ = 0 := norm_eq_zero.mp hZero.symm
    have hψ := extendPlanarTestLinear_injective (he.trans (map_zero extendPlanarTestLinear).symm)
    simp only [hψ, map_zero, norm_zero, mul_zero, le_refl]
  let φ : planarSmoothTests := C⁻¹ • ψ
  have hφ (x : Plane) : |φ.val x| ≤ 1 := by
    have h := (extendPlanarTestLinear ψ).norm_coe_le_norm (x : OnePoint Plane)
    change ‖ψ.val x‖ ≤ C at h
    change |C⁻¹ * ψ.val x| ≤ 1
    rw [abs_mul, abs_of_pos (inv_pos.mpr hC), inv_mul_eq_div]
    exact (div_le_one hC).2 (by simpa only [Real.norm_eq_abs] using h)
  have h := hV φ.val φ.property.1 φ.property.2 hφ v
  change |planarTestDirectionalAction u v (C⁻¹ • ψ)| ≤ B * ‖v‖ at h
  rw [map_smul, smul_eq_mul, abs_mul, abs_of_pos (inv_pos.mpr hC), inv_mul_eq_div] at h
  exact (div_le_iff₀ hC).mp (by simpa only [Real.norm_eq_abs] using h)

set_option maxHeartbeats 530000 in
private theorem exists_signedMeasure_of_planarDirectionalAction (u : Lp ℝ 1 (volume : Measure Plane))
    {B : ℝ} (hV : PlanarVariationBound u B) (v : Plane) :
    ∃ m : SignedMeasure (OnePoint Plane), ∀ ψ : planarSmoothTests,
      (∫ᵛ x, extendPlanarTest ψ x ∂<•m) = ∫ p, u p * fderiv ℝ ψ.val p v := by
  let T := LinearEquiv.ofInjective extendPlanarTestLinear extendPlanarTestLinear_injective
  let raw := (planarTestDirectionalAction u v).comp T.symm.toLinearMap
  let L := raw.mkContinuous (B * ‖v‖) fun φ => by
    have h := norm_planarTestDirectionalAction_le u hV v (T.symm φ)
    have he : extendPlanarTestLinear (T.symm φ) = φ.val := congrArg Subtype.val (T.apply_symm_apply φ)
    change ‖planarTestDirectionalAction u v (T.symm φ)‖ ≤ _
    rw [he] at h
    exact h
  obtain ⟨Λ, hΛ, _⟩ := exists_extension_norm_eq (LinearMap.range extendPlanarTestLinear) L
  refine ⟨signedRiesz Λ, fun ψ => ?_⟩
  rw [integral_signedRiesz]
  have h := hΛ (T ψ)
  change Λ (extendPlanarTest ψ) = planarTestDirectionalAction u v (T.symm (T ψ)) at h
  rw [T.symm_apply_apply] at h
  exact h

private theorem curl_eq_coordinate_directionalDerivatives {ω : Plane → Plane →L[ℝ] ℝ}
    (hω : ContDiff ℝ 1 ω) (p : Plane) :
    planarExteriorDerivativeCoefficient ω p =
      fderiv ℝ (fun x => ω x (coordinateVector 0)) p (-coordinateVector 1) +
        fderiv ℝ (fun x => ω x (coordinateVector 1)) p (coordinateVector 0) := by
  have he (i : Fin 2) : fderiv ℝ (fun x => ω x (coordinateVector i)) p =
      (ContinuousLinearMap.apply ℝ ℝ (coordinateVector i)).comp (fderiv ℝ ω p) :=
    ((ContinuousLinearMap.apply ℝ ℝ (coordinateVector i)).hasFDerivAt.comp p
      (hω.differentiable one_ne_zero p).hasFDerivAt).fderiv
  rw [planarExteriorDerivativeCoefficient, he, he, map_neg]
  change _ = -(fderiv ℝ ω p (coordinateVector 1) (coordinateVector 0)) +
    fderiv ℝ ω p (coordinateVector 0) (coordinateVector 1)
  ring

set_option maxHeartbeats 850000 in
/-- A planar integrable density with bounded distributional variation has
a finite vector measure as its distributional boundary. -/
theorem exists_planarDensityBoundary_of_planarVariation (u : Lp ℝ 1 (volume : Measure Plane))
    {B : ℝ} (hV : PlanarVariationBound u B) :
    ∃ U : VectorMeasure Plane Plane, IsFiniteMeasure U.variation ∧ HasPlanarDensityBoundary u U := by
  let d : Fin 2 → Plane := ![-coordinateVector 1, coordinateVector 0]
  choose m hm using fun i : Fin 2 => exists_signedMeasure_of_planarDirectionalAction u hV (d i)
  let ν := (m 0).variation + (m 1).variation
  let : ∀ i, IsFiniteMeasure (m i).variation := fun i => by
    rw [← SignedMeasure.totalVariation_eq_variation]
    infer_instance
  let : IsFiniteMeasure ν := inferInstanceAs (IsFiniteMeasure ((m 0).variation + (m 1).variation))
  let G (x : OnePoint Plane) : Plane := WithLp.toLp 2 fun i => (m i).rnDeriv ν x
  have hG : Measurable G := (PiLp.continuous_toLp 2 (fun _ : Fin 2 => ℝ)).measurable.comp
    (Measurable.of_eval fun i => SignedMeasure.measurable_rnDeriv (m i) ν)
  have hGI : Integrable G ν := Integrable.of_eval_piLp fun i => SignedMeasure.integrable_rnDeriv (m i) ν
  have hmDensity (i : Fin 2) : ν.withDensityᵥ (fun x => G x i) = m i := by
    apply SignedMeasure.withDensityᵥ_rnDeriv_eq
    rw [SignedMeasure.absolutelyContinuous_ennreal_iff, SignedMeasure.totalVariation_eq_variation,
      VectorMeasure.ennrealToMeasure_toENNRealVectorMeasure]
    apply Measure.absolutelyContinuous_of_le
    fin_cases i
    · exact Measure.le_add_right le_rfl
    · exact Measure.le_add_left le_rfl
  let ι (p : Plane) := (p : OnePoint Plane)
  have hEmb : MeasurableEmbedding ι := OnePoint.isOpenEmbedding_coe.measurableEmbedding
  let μ := Measure.comap ι ν
  have hMap : μ.map ι = ν.restrict (range ι) := hEmb.map_comap ν
  let g : Plane → Plane := G ∘ ι
  have hg : Measurable g := hG.comp hEmb.measurable
  have hgI : Integrable g μ := hEmb.integrable_map_iff.mp (hMap.symm ▸ hGI.restrict)
  let U := μ.withDensityᵥ g
  have hU : IsFiniteMeasure U.variation := by
    change IsFiniteMeasure (μ.withDensityᵥ g).variation
    rw [Measure.variation_withDensityᵥ hgI]
    exact isFiniteMeasure_withDensity (hasFiniteIntegral_iff_enorm.mp hgI.2).ne
  have hComp (ψ : planarSmoothTests) (i : Fin 2) :
      (∫ p, ψ.val p * g p i ∂μ) = ∫ p, u p * fderiv ℝ ψ.val p (d i) := by
    let φ := extendPlanarTest ψ
    let a (x : OnePoint Plane) := φ x * G x i
    have ha : Measurable a := φ.continuous.measurable.mul ((PiLp.continuous_apply 2 _ i).measurable.comp hG)
    have hind : (range ι).indicator a = a := by
      funext x
      cases x using OnePoint.rec
      · rw [indicator_of_notMem (show OnePoint.infty ∉ range ι by
          rintro ⟨p, hp⟩; exact OnePoint.coe_ne_infty p hp)]
        simp only [a, φ, extendPlanarTest_apply_infty, zero_mul]
      · rw [indicator_of_mem (mem_range_self _)]
    calc
      _ = ∫ x, a x ∂μ.map ι := (integral_map hEmb.measurable.aemeasurable ha.aestronglyMeasurable).symm
      _ = ∫ x, φ x * G x i ∂ν := by
        rw [hMap, ← integral_indicator hEmb.measurableSet_range, hind]
      _ = ∫ᵛ x, φ x ∂<•m i := by
        rw [← hmDensity i]
        exact (LatticePolygon.integral_signedDensity_of_bounded_measurable (hGI.eval_piLp i)
          ((PiLp.continuous_apply 2 _ i).measurable.comp hG) φ.continuous.measurable φ.norm_coe_le_norm).symm
      _ = _ := hm i ψ
  refine ⟨U, hU, ?_⟩
  intro ω hω hωS
  obtain ⟨A, hA⟩ := hωS.exists_bound_of_continuous hω.continuous
  let ψ (i : Fin 2) : planarSmoothTests := ⟨fun p => ω p (coordinateVector i),
    (ContinuousLinearMap.apply ℝ ℝ (coordinateVector i)).contDiff.comp hω,
    by exact hωS.comp_left (g := fun ℓ : Plane →L[ℝ] ℝ => ℓ (coordinateVector i)) rfl⟩
  have hInt (i : Fin 2) : Integrable (fun p => (ψ i).val p * g p i) μ := by
    have h := (ψ i).property.1.continuous
    obtain ⟨C, hC⟩ := (ψ i).property.2.exists_bound_of_continuous h
    exact (hgI.eval_piLp i).bdd_mul h.aestronglyMeasurable (Eventually.of_forall hC)
  rw [vectorMeasureOneFormEval_eq_integral_of_density hg hgI (show μ.withDensityᵥ g = U from rfl)
    hω.continuous.measurable hA]
  calc
    _ = (∫ p, u p * fderiv ℝ (ψ 0).val p (d 0)) + ∫ p, u p * fderiv ℝ (ψ 1).val p (d 1) := by
      simp_rw [curl_eq_coordinate_directionalDerivatives hω, mul_add]
      exact integral_add (integrable_planarTestDirectionalDerivative u (ψ 0) (d 0))
        (integrable_planarTestDirectionalDerivative u (ψ 1) (d 1))
    _ = (∫ p, (ψ 0).val p * g p 0 ∂μ) + ∫ p, (ψ 1).val p * g p 1 ∂μ := by rw [hComp, hComp]
    _ = _ := by
      rw [← integral_add (hInt 0) (hInt 1)]
      exact integral_congr_ae (Eventually.of_forall fun p => (oneForm_apply_eq_coordinate_sum (ω p) (g p)).symm)

/-- Strong convergence of planar densities implies convergence of their
boundary actions on compactly supported smooth one-forms. -/
theorem tendsto_planarDensityBoundary_eval {u : ℕ → Lp ℝ 1 (volume : Measure Plane)}
    {v : Lp ℝ 1 (volume : Measure Plane)} (hL : Tendsto u atTop (𝓝 v))
    {U : ℕ → VectorMeasure Plane Plane} {V : VectorMeasure Plane Plane}
    (hU : ∀ n, HasPlanarDensityBoundary (u n) (U n)) (hV : HasPlanarDensityBoundary v V)
    {ω : Plane → Plane →L[ℝ] ℝ} (hω : ContDiff ℝ 1 ω) (hωS : HasCompactSupport ω) :
    Tendsto (fun n => vectorMeasureOneFormEval (U n) ω) atTop (𝓝 (vectorMeasureOneFormEval V ω)) := by
  rw [← hV ω hω hωS]
  simp_rw [← fun n => hU n ω hω hωS]
  let d := planarExteriorDerivativeCoefficient ω
  have hd := continuous_planarExteriorDerivativeCoefficient hω
  obtain ⟨C, hC⟩ := (hasCompactSupport_planarExteriorDerivativeCoefficient hωS).exists_bound_of_continuous hd
  let Λ := integralAgainstBoundedTest (volume : Measure Plane) d hd.aestronglyMeasurable (Eventually.of_forall hC)
  exact (Λ.continuous.tendsto v).comp hL

/-- The strong limit of planar densities with finite measure boundaries has a
finite vector measure boundary. Its mass is bounded by any limit of upper
bounds for the masses of the approximating boundaries. -/
theorem exists_planarBoundaryLimit_of_tendsto {u : ℕ → Lp ℝ 1 (volume : Measure Plane)}
    {v : Lp ℝ 1 (volume : Measure Plane)} (hL : Tendsto u atTop (𝓝 v))
    {U : ℕ → VectorMeasure Plane Plane} [∀ n, IsFiniteMeasure (U n).variation]
    (hU : ∀ n, HasPlanarDensityBoundary (u n) (U n)) {B : ℕ → ℝ} {b : ℝ}
    (hB : ∀ n, (U n).variation.real univ ≤ B n) (hLim : Tendsto B atTop (𝓝 b)) :
    ∃ V : VectorMeasure Plane Plane, IsFiniteMeasure V.variation ∧ HasPlanarDensityBoundary v V ∧
      V.variation.real univ ≤ b := by
  have hv : PlanarVariationBound v b := planarVariationBound_of_planarCurl_bound v
    fun _ hω hωS _ hA => abs_integral_planarCurl_le_of_tendsto hL hU hB hLim hω hωS hA
  obtain ⟨V, hVFin, hV⟩ := exists_planarDensityBoundary_of_planarVariation v hv
  let := hVFin
  exact ⟨V, hVFin, hV, planeVectorMeasure_variation_le_of_weak_convergence U V hB hLim
    (fun _ hω hωS => tendsto_planarDensityBoundary_eval hL hU hV hω hωS)⟩

set_option maxHeartbeats 700000 in
/-- The boundary of a planar density carried by a closed set is carried by the same set. -/
theorem variation_planarDensityBoundary_compl_eq_zero {u : Lp ℝ 1 (volume : Measure Plane)}
    {U : VectorMeasure Plane Plane} [IsFiniteMeasure U.variation] (hU : HasPlanarDensityBoundary u U)
    {s : Set Plane} (hs : IsClosed s) (hu : ∀ᵐ x ∂(volume : Measure Plane), x ∉ s → u x = 0) :
    U.variation sᶜ = 0 := by
  obtain ⟨ρ, hρ, hρRange, hρSupport, _⟩ := exists_contDiff_support_eq_eq_one_iff (n := 1)
    hs.isOpen_compl isClosed_empty (empty_subset sᶜ)
  have hρNonneg (x : Plane) : 0 ≤ ρ x := (hρRange (mem_range_self x)).1
  have hρNorm (x : Plane) : ‖ρ x‖ ≤ 1 := by
    rw [Real.norm_eq_abs, abs_of_nonneg (hρNonneg x)]
    exact (hρRange (mem_range_self x)).2
  have hρZero (x : Plane) (hx : x ∈ s) : ρ x = 0 := by
    rw [← notMem_support, hρSupport, mem_compl_iff, not_not]
    exact hx
  have hρDeriv (x : Plane) (hx : x ∈ s) : fderiv ℝ ρ x = 0 := by
    have hmin : IsLocalMin ρ x := Eventually.of_forall fun y => (hρZero x hx).symm ▸ hρNonneg y
    exact hmin.fderiv_eq_zero
  obtain ⟨g, hg, hgI, hgDensity, hgn⟩ := exists_planeVectorMeasure_polar U
  let G (x : Plane) := ρ x • g x
  have hG : Measurable G := hρ.continuous.measurable.smul hg
  have hGI : Integrable G U.variation := by
    change Integrable (ρ • g) U.variation
    exact hgI.bdd_smul (φ := ρ) 1 hρ.continuous.aestronglyMeasurable (Eventually.of_forall hρNorm)
  let V := U.variation.withDensityᵥ G
  have hVar : V.variation = U.variation.withDensity (fun x => ‖G x‖ₑ) := Measure.variation_withDensityᵥ hGI
  let : IsFiniteMeasure V.variation := hVar.symm ▸ isFiniteMeasure_withDensity
    (hasFiniteIntegral_iff_enorm.mp hGI.2).ne
  let : IsFiniteMeasure (0 : VectorMeasure Plane Plane).variation := by
    rw [VectorMeasure.variation_zero]
    infer_instance
  have hV : V = 0 := by
    apply planeVectorMeasure_ext_of_smooth_tests
    intro ω hω hωS
    let η (x : Plane) := ρ x • ω x
    have hη : ContDiff ℝ 1 η := hρ.smul hω
    have hηS : HasCompactSupport η := by
      change HasCompactSupport (ρ • ω)
      exact hωS.smul_left (f := ρ)
    obtain ⟨A, hA⟩ := hωS.exists_bound_of_continuous hω.continuous
    obtain ⟨B, hB⟩ := hηS.exists_bound_of_continuous hη.continuous
    have hPair : vectorMeasureOneFormEval V ω = vectorMeasureOneFormEval U η := by
      rw [vectorMeasureOneFormEval_eq_integral_of_density (U := V) hG hGI rfl hω.continuous.measurable hA,
        vectorMeasureOneFormEval_eq_integral_of_density hg hgI hgDensity hη.continuous.measurable hB]
      exact integral_congr_ae (Eventually.of_forall fun x => by simp [G, η])
    rw [hPair, ← hU η hη hηS, vectorMeasureOneFormEval_zero]
    apply integral_eq_zero_of_ae
    filter_upwards [hu] with x hx
    by_cases hxs : x ∈ s
    · have hd : fderiv ℝ η x = 0 := by
        change fderiv ℝ (fun y => ρ y • ω y) x = 0
        rw [fderiv_fun_smul (hρ.differentiable one_ne_zero x) (hω.differentiable one_ne_zero x),
          hρZero x hxs, hρDeriv x hxs]
        simp
      simp [planarExteriorDerivativeCoefficient, hd]
    · simp only [hx hxs, zero_mul, Pi.zero_apply]
  have hDensityZero : U.variation.withDensity (fun x => ‖G x‖ₑ) = 0 := by
    rw [← hVar, hV, VectorMeasure.variation_zero]
  have hGZero := (withDensity_eq_zero_iff hG.enorm.aemeasurable).mp hDensityZero
  have hAE : ∀ᵐ x ∂U.variation, x ∈ s := by
    filter_upwards [hGZero, hgn] with x hx hn
    have he : ‖G x‖ = 0 := by
      simpa only [toReal_enorm, Pi.zero_apply, ENNReal.toReal_zero] using congrArg ENNReal.toReal hx
    have hρx : ρ x = 0 := by
      simpa only [G, norm_smul, hn, mul_one, Real.norm_eq_abs, abs_eq_zero] using he
    rwa [← notMem_support, hρSupport, mem_compl_iff, not_not] at hρx
  exact ae_iff.mp hAE

/-- Compactly supported densities and their boundaries can be tested
against bounded continuously differentiable forms on the whole plane. -/
theorem HasPlanarDensityBoundary.eval_of_ae_zero_outside_closedBall {u : Lp ℝ 1 (volume : Measure Plane)}
    {U : VectorMeasure Plane Plane} [IsFiniteMeasure U.variation] (hU : HasPlanarDensityBoundary u U)
    {R : ℝ} (hu : ∀ᵐ p ∂(volume : Measure Plane), p ∉ closedBall (0 : Plane) R → u p = 0)
    {ω : Plane → Plane →L[ℝ] ℝ} (hω : ContDiff ℝ 1 ω) {A : ℝ} (hA : ∀ p, ‖ω p‖ ≤ A) :
    (∫ p, u p * planarExteriorDerivativeCoefficient ω p) = vectorMeasureOneFormEval U ω := by
  let K := closedBall (0 : Plane) R
  have hInner : closedBall (0 : Plane) (R + 1) ⊆ ball 0 (R + 2) := fun _ hx =>
    mem_ball.mpr ((mem_closedBall.mp hx).trans_lt (by linarith))
  obtain ⟨ρ, hρ, _, hρSupport, hρOne⟩ := exists_contDiff_support_eq_eq_one_iff (n := 1)
    isOpen_ball isClosed_closedBall hInner
  have hρS : HasCompactSupport ρ := HasCompactSupport.of_support_subset_isCompact
    (isCompact_closedBall (0 : Plane) (R + 2)) (by rw [hρSupport]; exact ball_subset_closedBall)
  let η (p : Plane) := ρ p • ω p
  have hη : ContDiff ℝ 1 η := hρ.smul hω
  have hηS : HasCompactSupport η := hρS.smul_right
  have hEq (p : Plane) (hp : p ∈ ball 0 (R + 1)) : η p = ω p := by
    simp only [η, (hρOne p).mp (ball_subset_closedBall hp), one_smul]
  have hNhd (p : Plane) (hp : p ∈ K) : η =ᶠ[𝓝 p] ω := by
    have hp' : p ∈ ball 0 (R + 1) := mem_ball.mpr ((mem_closedBall.mp hp).trans_lt (by linarith))
    filter_upwards [isOpen_ball.mem_nhds hp'] with q hq
    exact hEq q hq
  have hCurl : (∫ p, u p * planarExteriorDerivativeCoefficient ω p) =
      ∫ p, u p * planarExteriorDerivativeCoefficient η p := by
    apply integral_congr_ae
    filter_upwards [hu] with p hp
    by_cases hK : p ∈ K
    · simp only [planarExteriorDerivativeCoefficient, (hNhd p hK).fderiv_eq]
    · simp only [hp hK, zero_mul]
  rw [hCurl, hU η hη hηS]
  have hUk : ∀ᵐ p ∂U.variation, p ∈ K := ae_iff.mpr
    (variation_planarDensityBoundary_compl_eq_zero hU isClosed_closedBall hu)
  obtain ⟨g, hg, hgI, hgDensity, _⟩ := exists_planeVectorMeasure_polar U
  obtain ⟨B, hB⟩ := hηS.exists_bound_of_continuous hη.continuous
  rw [vectorMeasureOneFormEval_eq_integral_of_density hg hgI hgDensity hη.continuous.measurable hB,
    vectorMeasureOneFormEval_eq_integral_of_density hg hgI hgDensity hω.continuous.measurable hA]
  exact integral_congr_ae (hUk.mono fun p hp => congrArg (fun ℓ : Plane →L[ℝ] ℝ => ℓ (g p))
    ((hNhd p hp).eq_of_nhds))

variable {basis : LatticeBasis}

/-- The pushforward of a compactly supported planar boundary is the boundary
of the periodized density on the flat torus. -/
theorem HasPlanarDensityBoundary.project_eval {u : Lp ℝ 1 (volume : Measure Plane)}
    {U : VectorMeasure Plane Plane} [IsFiniteMeasure U.variation] (hU : HasPlanarDensityBoundary u U)
    {R : ℝ} (hu : ∀ᵐ p ∂(volume : Measure Plane), p ∉ closedBall (0 : Plane) R → u p = 0)
    (ω : ContinuousOneForm basis) (hω : ContDiff ℝ 1 (fun p : Plane => ω (p : Torus basis))) :
    (∫ q, projectPlanarDensityL1 basis u q * exteriorDerivativeCoefficient ω q ∂latticeArea basis) =
      vectorMeasureOneFormEval (U.map fun p : Plane => (p : Torus basis)) ω := by
  let ψ : C(Torus basis, ℝ) := ⟨exteriorDerivativeCoefficient ω,
    LatticePolygon.continuous_exteriorDerivativeCoefficient ω hω⟩
  change (∫ q, projectPlanarDensityL1 basis u q * ψ q ∂latticeArea basis) = _
  rw [integral_projectPlanarDensityL1_mul basis u ψ]
  have hD (p : Plane) : ψ (p : Torus basis) =
      planarExteriorDerivativeCoefficient (fun x : Plane => ω (x : Torus basis)) p := by
    simp only [ψ, ContinuousMap.coe_mk, exteriorDerivativeCoefficient, testDerivative_coe,
      planarExteriorDerivativeCoefficient]
  simp_rw [hD]
  have hπ : Measurable (fun p : Plane => (p : Torus basis)) := QuotientAddGroup.continuous_mk.measurable
  rw [hU.eval_of_ae_zero_outside_closedBall hu hω (fun p => ω.norm_coe_le_norm (p : Torus basis)),
    vectorMeasureOneFormEval_map U hπ ω.continuous.measurable ω.norm_coe_le_norm]
  rfl

/-- Smooth periodic one-forms separate vector measures on the flat torus. -/
theorem torusVectorMeasure_ext_of_smooth_tests {U V : VectorMeasure (Torus basis) Plane}
    (h : ∀ ω : ContinuousOneForm basis, ContDiff ℝ 1 (fun p : Plane => ω (p : Torus basis)) →
      vectorMeasureOneFormEval U ω = vectorMeasureOneFormEval V ω) : U = V := by
  have hCoord (i : Fin 2) : vectorMeasureCoordinate U i = vectorMeasureCoordinate V i := by
    apply signedMeasure_eq_of_integral_eq
    have hc := isClosed_eq (continuous_integral_signedMeasure (vectorMeasureCoordinate U i))
      (continuous_integral_signedMeasure (vectorMeasureCoordinate V i))
    have hSub : (differentiableTestAlgebra basis : Set C(Torus basis, ℝ)) ⊆
        {f : C(Torus basis, ℝ) | (∫ᵛ x, f x ∂<•vectorMeasureCoordinate U i) =
          ∫ᵛ x, f x ∂<•vectorMeasureCoordinate V i} := by
      intro f hf
      let ℓ : Plane →L[ℝ] ℝ := PiLp.proj 2 (fun _ : Fin 2 => ℝ) i
      let ω : ContinuousOneForm basis := ⟨fun q => f q • ℓ, f.continuous.smul continuous_const⟩
      have hd : ContDiff ℝ 1 (fun p : Plane => f (p : Torus basis)) := hf
      have hω : ContDiff ℝ 1 (fun p : Plane => ω (p : Torus basis)) := hd.smul contDiff_const
      have he (j : Fin 2) (q : Torus basis) : ω q (coordinateVector j) = if i = j then f q else 0 := by
        fin_cases i <;> fin_cases j <;> simp [ω, ℓ, coordinateVector]
      have hEq := h ω hω
      unfold vectorMeasureOneFormEval at hEq
      simp_rw [he] at hEq
      fin_cases i <;> simpa using hEq
    have hDense := (dense_differentiableTestAlgebra basis).closure_eq
    intro f
    exact (closure_minimal hSub hc) (by rw [hDense]; exact mem_univ f)
  apply VectorMeasure.ext
  intro s _
  ext i
  exact congrArg (fun m : SignedMeasure (Torus basis) => m s) (hCoord i)

/-- Under convergence of masses, lifting a convergent family of torus
boundaries preserves the entire variation measure in the limit. -/
theorem exists_planarBoundaryLift_of_tendsto {u : ℕ → Lp ℝ 1 (volume : Measure Plane)}
    {v : Lp ℝ 1 (volume : Measure Plane)} (hL : Tendsto u atTop (𝓝 v))
    {R : ℝ} (hSupport : ∀ n, ∀ᵐ p ∂(volume : Measure Plane), p ∉ closedBall (0 : Plane) R → u n p = 0)
    {V : ℕ → VectorMeasure Plane Plane} [∀ n, IsFiniteMeasure (V n).variation]
    (hV : ∀ n, HasPlanarDensityBoundary (u n) (V n))
    {U : VectorMeasure (Torus basis) Plane} {B : ℕ → ℝ}
    (hB : ∀ n, (V n).variation.real univ ≤ B n) (hLim : Tendsto B atTop (𝓝 (U.variation.real univ)))
    (hWeak : ∀ ω : ContinuousOneForm basis, ContDiff ℝ 1 (fun p : Plane => ω (p : Torus basis)) →
      Tendsto (fun n => vectorMeasureOneFormEval ((V n).map fun p : Plane => (p : Torus basis)) ω)
        atTop (𝓝 (vectorMeasureOneFormEval U ω))) :
    ∃ W : VectorMeasure Plane Plane, IsFiniteMeasure W.variation ∧ HasPlanarDensityBoundary v W ∧
      W.variation (closedBall (0 : Plane) R)ᶜ = 0 ∧
      W.map (fun p : Plane => (p : Torus basis)) = U ∧
      U.variation = W.variation.map (fun p : Plane => (p : Torus basis)) := by
  obtain ⟨W, hWFin, hW, hMass⟩ := exists_planarBoundaryLimit_of_tendsto hL hV hB hLim
  let := hWFin
  have hv : ∀ᵐ p ∂(volume : Measure Plane), p ∉ closedBall (0 : Plane) R → v p = 0 :=
    (isClosed_ae_zero_outside volume (closedBall (0 : Plane) R)).mem_of_tendsto hL
      (Eventually.of_forall hSupport)
  have hProj : W.map (fun p : Plane => (p : Torus basis)) = U := by
    apply torusVectorMeasure_ext_of_smooth_tests
    intro ω hω
    rw [← hW.project_eval hv ω hω]
    exact projected_boundary_eq_of_tendsto hL ω hω
      (fun n => (hV n).project_eval (hSupport n) ω hω) (hWeak ω hω)
  have hMass' : W.variation univ ≤ ENNReal.ofReal (U.variation.real univ) := by
    rw [← ENNReal.ofReal_toReal (measure_ne_top W.variation univ), ← measureReal_def]
    exact ENNReal.ofReal_le_ofReal hMass
  exact ⟨W, hWFin, hW, variation_planarDensityBoundary_compl_eq_zero hW isClosed_closedBall hv,
    hProj, variation_eq_map_of_planar_lift_mass_le hProj hMass'⟩

end MinMax.FlatTorus
