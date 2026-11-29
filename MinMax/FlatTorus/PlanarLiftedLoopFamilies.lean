import MinMax.FlatTorus.LoopFamilyFilling
import MinMax.FlatTorus.PlanarBVCompactness
import MinMax.FlatTorus.ArcInessentialProjection
import MinMax.FlatTorus.PlaneVectorMeasurePolar

/-!
# Planar lifts of loop-family fillings

Lifting each loop from a bounded set and summing its planar filling gives
a compactly supported density. The lifted boundary projects to the
original vector measure, with equality of masses for mass-additive families.
-/

namespace MinMax.FlatTorus

open Filter Function MeasureTheory Metric Set Topology unitInterval
open scoped ENNReal NNReal

/-- A vector measure is the distributional boundary of an `L¹` planar density. -/
def HasPlanarDensityBoundary (u : Lp ℝ 1 (volume : Measure Plane)) (V : VectorMeasure Plane Plane) : Prop :=
  ∀ ω : Plane → Plane →L[ℝ] ℝ, ContDiff ℝ 1 ω → HasCompactSupport ω →
    (∫ p, u p * planarExteriorDerivativeCoefficient ω p) = vectorMeasureOneFormEval V ω

/-- A bounded one-form pairs with a path by at most its bound times the path length. -/
theorem abs_planePathOneFormEval_le_length {F : C(I, Plane)} {K : ℝ≥0} (hF : LipschitzWith K F)
    {ω : Plane → Plane →L[ℝ] ℝ} {A : ℝ} (hA : ∀ p, ‖ω p‖ ≤ A) :
    |planePathOneFormEval F ω| ≤ A * (eVariationOn F univ).toReal := by
  have hSpeed := ofReal_integral_planePathVelocity_norm_eq_length hF
  have hLen : (∫ t in Ioc (0 : ℝ) 1, ‖planePathVelocity F t‖) = (eVariationOn F univ).toReal := by
    rw [← hSpeed, ENNReal.toReal_ofReal (integral_nonneg fun _ => norm_nonneg _)]
  rw [planePathOneFormEval, ← hLen, ← integral_const_mul, ← Real.norm_eq_abs]
  refine norm_integral_le_of_norm_le ((integrable_planePathVelocity hF).norm.const_mul _) ?_
  filter_upwards with t
  exact ((ω _).le_opNorm _).trans (mul_le_mul_of_nonneg_right (hA _) (norm_nonneg _))

/-- Testing the boundary action bounds the directional variation of its density. -/
theorem planarVariationBound_of_planarCurl_bound (u : Lp ℝ 1 (volume : Measure Plane)) {B : ℝ}
    (hB : ∀ (ω : Plane → Plane →L[ℝ] ℝ), ContDiff ℝ 1 ω → HasCompactSupport ω →
      ∀ A : ℝ, (∀ p, ‖ω p‖ ≤ A) → |∫ p, u p * planarExteriorDerivativeCoefficient ω p| ≤ A * B) :
    PlanarVariationBound u B := by
  intro ψ hψ hψS hψ₁ v
  obtain ⟨ℓ, hℓNorm, hℓ⟩ := exists_exterior_contraction_with_norm v
  let ω (x : Plane) := ψ x • ℓ
  have hω : ContDiff ℝ 1 ω := hψ.smul contDiff_const
  have he (x : Plane) : planarExteriorDerivativeCoefficient ω x = fderiv ℝ ψ x v := by
    have hd : fderiv ℝ ω x = (fderiv ℝ ψ x).smulRight ℓ :=
      ((hψ.differentiable one_ne_zero x).hasFDerivAt.smul_const ℓ).fderiv
    rw [planarExteriorDerivativeCoefficient, hd]
    exact hℓ (fderiv ℝ ψ x)
  have hωNorm (x : Plane) : ‖ω x‖ ≤ ‖v‖ := by
    change ‖ψ x • ℓ‖ ≤ ‖v‖
    rw [norm_smul, hℓNorm, Real.norm_eq_abs]
    exact mul_le_of_le_one_left (norm_nonneg _) (hψ₁ x)
  simpa only [he, mul_comm ‖v‖ B] using hB ω hω hψS.smul_right ‖v‖ hωNorm

/-- The variation of the planar filling is bounded by its loop length. -/
theorem planarVariationBound_closedPlanePathFilling {F : C(I, Plane)} {K : ℝ≥0}
    (hF : LipschitzWith K F) (hc : F 0 = F 1) :
    PlanarVariationBound (closedPlanePathFilling hF hc) (eVariationOn F univ).toReal := by
  apply planarVariationBound_of_planarCurl_bound
  intro ω hω _ A hA
  rw [(closedPlanePathFilling_spec hF hc).2.2 ω hω]
  exact abs_planePathOneFormEval_le_length hF hA

private theorem planarVariationBound_of_hasSum {J : Type*} {u : J → Lp ℝ 1 (volume : Measure Plane)}
    {S : Lp ℝ 1 (volume : Measure Plane)} (hSum : HasSum u S) {L : J → ℝ} {T : ℝ} (hL : HasSum L T)
    (hVar : ∀ j, PlanarVariationBound (u j) (L j)) : PlanarVariationBound S T := by
  intro ψ hψ hψS hψ₁ v
  let d (p : Plane) := fderiv ℝ ψ p v
  have hd : Continuous d := (hψ.continuous_fderiv one_ne_zero).clm_apply continuous_const
  obtain ⟨A, hA⟩ := (hψS.fderiv_apply (𝕜 := ℝ) v).exists_bound_of_continuous hd
  let Λ := integralAgainstBoundedTest (volume : Measure Plane) d hd.aestronglyMeasurable (Eventually.of_forall hA)
  have h := (hSum.mapL Λ).norm_le_of_bounded (hL.mul_right ‖v‖) (fun j => by
    simpa only [Λ, integralAgainstBoundedTest_apply, Real.norm_eq_abs] using hVar j ψ hψ hψS hψ₁ v)
  simpa only [Λ, integralAgainstBoundedTest_apply, Real.norm_eq_abs] using h

private theorem ae_zero_outside_of_hasSum {J : Type*} [Countable J]
    {μ : Measure Plane} {u : J → Lp ℝ 1 μ} {S : Lp ℝ 1 μ} (hSum : HasSum u S) {K : Set Plane}
    (hK : ∀ j, ∀ᵐ p ∂μ, p ∉ K → u j p = 0) : ∀ᵐ p ∂μ, p ∉ K → S p = 0 := by
  apply (isClosed_ae_zero_outside μ K).mem_of_tendsto hSum
  refine Eventually.of_forall fun s => ?_
  change ∀ᵐ p ∂μ, p ∉ K → (∑ j ∈ s, u j) p = 0
  have hAll : ∀ᵐ p ∂μ, ∀ j, p ∉ K → u j p = 0 := ae_all_iff.mpr hK
  filter_upwards [hAll, Lp.coeFn_finsetSum s u] with p hp hs
  intro hout
  change (∑ j ∈ s, u j) p = _ at hs
  rw [hs]
  simp only [Finset.sum_apply, hp _ hout, Finset.sum_const_zero]

private theorem hasPlanarDensityBoundary_of_hasSum {J : Type*} [Countable J]
    {u : J → Lp ℝ 1 (volume : Measure Plane)} {S : Lp ℝ 1 (volume : Measure Plane)} (hSum : HasSum u S)
    {m : J → VectorMeasure Plane Plane} {V : VectorMeasure Plane Plane}
    (hMass : Summable fun j => (m j).variation.real univ) (hFinite : ∀ j, (m j).variation univ < ∞)
    (hSet : ∀ s : Set Plane, HasSum (fun j => m j s) (V s))
    (hBd : ∀ j, HasPlanarDensityBoundary (u j) (m j)) : HasPlanarDensityBoundary S V := by
  intro ω hω hωS
  let d := planarExteriorDerivativeCoefficient ω
  have hd : Continuous d := continuous_planarExteriorDerivativeCoefficient hω
  obtain ⟨C, hC⟩ := (hasCompactSupport_planarExteriorDerivativeCoefficient hωS).exists_bound_of_continuous hd
  let Λ := integralAgainstBoundedTest (volume : Measure Plane) d hd.aestronglyMeasurable (Eventually.of_forall hC)
  obtain ⟨A, hA⟩ := hωS.exists_bound_of_continuous hω.continuous
  have h₁ (j : J) : Λ (u j) = vectorMeasureOneFormEval (m j) ω := hBd j ω hω hωS
  have h₂ := hasSum_vectorMeasureOneFormEval m V hFinite hMass (fun s _ => hSet s) hω.continuous.measurable hA
  exact (hSum.mapL Λ).unique (by simpa only [h₁] using h₂)

variable {basis : LatticeBasis} {H : Set (Torus basis)}

/-- A uniform radius containing the chosen lattice fundamental parallelogram. -/
noncomputable def latticeFundamentalRadius (basis : LatticeBasis) : ℝ := ∑ i, ‖basis i‖

theorem latticeFundamentalRadius_nonneg (basis : LatticeBasis) : 0 ≤ latticeFundamentalRadius basis :=
  Finset.sum_nonneg fun _ _ => norm_nonneg _

set_option maxHeartbeats 1000000 in
/-- A represented loop family admits a planar lift of its canonical
filling with uniform support and mass bounds. Its planar boundary is a
vector measure that projects to the represented torus measure. -/
theorem exists_planarLiftedFilling_and_loops_of_represents {D : SupportedLoopFamily H} {U : VectorMeasure (Torus basis) Plane}
    (hD : D.Represents U) (hH : (μH[1] : Measure (Torus basis)) H < ∞) (hI : ArcInessential H) :
    ∃ (u : Lp ℝ 1 (volume : Measure Plane)) (V : VectorMeasure Plane Plane) (F : D.Index → C(I, Plane)),
      (∀ᵐ p ∂(volume : Measure Plane), ∃ k : ℤ, u p = k) ∧
      ‖u‖ ≤ D.totalLength ^ 2 / (4 * Real.pi) ∧ PlanarVariationBound u D.totalLength ∧
      (∀ᵐ p ∂(volume : Measure Plane), p ∉ closedBall (0 : Plane) (latticeFundamentalRadius basis + D.totalLength) → u p = 0) ∧
      projectPlanarDensityL1 basis u = D.filling hH hI ∧ HasPlanarDensityBoundary u V ∧
      V.map (fun p : Plane => (p : Torus basis)) = U ∧ V.variation univ ≤ ENNReal.ofReal D.totalLength ∧
      (∀ j, LipschitzWith (D.lipschitzBound j) (F j) ∧ F j 0 = F j 1 ∧
        range (F j) ⊆ closedBall (0 : Plane) (latticeFundamentalRadius basis + D.totalLength) ∧
        (eVariationOn (F j) univ).toReal = D.length j ∧ 0 < D.length j) ∧
      ∀ s : Set Plane, HasSum (fun j => planePathVectorMeasure (F j) s) (V s) := by
  obtain ⟨sec, _, hSec, hSecProj⟩ := exists_measurable_fundamentalDomain_section basis
  let x (j : D.Index) := sec (D.base j)
  have hx (j : D.Index) : (x j : Torus basis) = D.base j := hSecProj _
  have hxNorm (j : D.Index) : ‖x j‖ ≤ latticeFundamentalRadius basis := by
    have h := ZSpan.norm_fract_le basis (x j)
    rwa [ZSpan.fract_eq_self.mpr (hSec (D.base j))] at h
  let F (j : D.Index) := liftTorusPath basis (x j) (D.loop j) (hx j)
  have hF (j : D.Index) : LipschitzWith (D.lipschitzBound j) (F j) :=
    lipschitzWith_liftTorusPath basis (x j) (D.loop j) (hx j) (D.lipschitz j)
  have hFc (j : D.Index) : F j 0 = F j 1 :=
    liftTorusPath_closed_of_supportedArcPath hH hI (x j) (D.loop j) (hx j)
      (.arc (D.lipschitz j) (D.simple j) (D.supported j))
  have hFin (j : D.Index) : eVariationOn (F j) univ < ∞ := by
    rw [← ofReal_integral_planePathVelocity_norm_eq_length (hF j)]
    exact ENNReal.ofReal_lt_top
  have hLen (j : D.Index) : (eVariationOn (F j) univ).toReal = D.length j :=
    congrArg ENNReal.toReal (eVariationOn_liftTorusPath basis (x j) (D.loop j) (hx j))
  have hSimple (j : D.Index) : InjOn (F j) {t : I | 0 < t.val ∧ t.val < 1} := by
    intro a ha b hb hab
    apply D.simple j ha hb
    have h := congrArg (fun p : Plane => (p : Torus basis)) hab
    rwa [congrFun (liftTorusPath_lifts basis (x j) (D.loop j) (hx j)) a,
      congrFun (liftTorusPath_lifts basis (x j) (D.loop j) (hx j)) b] at h
  have hPos (j : D.Index) : 0 < D.length j := by
    let a : I := ⟨1 / 3, by constructor <;> norm_num⟩
    let b : I := ⟨2 / 3, by constructor <;> norm_num⟩
    have hNe : F j a ≠ F j b := fun h => by
      have he := hSimple j (by dsimp [a]; norm_num) (by dsimp [b]; norm_num) h
      have hv := congrArg Subtype.val he
      norm_num [a, b] at hv
    rw [← hLen j]
    exact ENNReal.toReal_pos ((edist_pos.mpr hNe).trans_le
      (eVariationOn.edist_le (F j) (mem_univ a) (mem_univ b))).ne' (hFin j).ne
  have hBall (j : D.Index) : closedBall (F j 0) (eVariationOn (F j) univ).toReal ⊆
      closedBall (0 : Plane) (latticeFundamentalRadius basis + D.totalLength) := by
    intro p hp
    rw [hLen j] at hp
    apply mem_closedBall.mpr
    calc
      _ ≤ dist p (F j 0) + dist (F j 0) 0 := dist_triangle _ _ _
      _ ≤ D.length j + latticeFundamentalRadius basis := add_le_add hp (by
        rw [dist_zero_right, show F j 0 = x j from liftTorusPath_zero basis (x j) (D.loop j) (hx j)]
        exact hxNorm j)
      _ ≤ _ := by linarith [D.length_le_totalLength j]
  have hPathBall (j : D.Index) : range (F j) ⊆ closedBall (0 : Plane)
      (latticeFundamentalRadius basis + D.totalLength) := by
    rintro _ ⟨t, rfl⟩
    apply hBall j
    have h := ENNReal.toReal_mono (hFin j).ne (eVariationOn.edist_le (F j) (mem_univ t) (mem_univ 0))
    simpa only [mem_closedBall, edist_dist, ENNReal.toReal_ofReal dist_nonneg] using h
  let f (j : D.Index) := closedPlanePathFilling (hF j) (hFc j)
  let u := ∑' j, f j
  have hfBound (j : D.Index) : ‖f j‖ ≤ (D.length j) ^ 2 / (4 * Real.pi) := by
    simpa only [hLen] using (closedPlanePathFilling_spec (hF j) (hFc j)).2.1
  have hfSum : HasSum f u := (Summable.of_norm
    (Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hfBound (D.summable_sq_length.div_const _))).hasSum
  let m (j : D.Index) := planePathVectorMeasure (F j)
  have hMass (j : D.Index) : (m j).variation univ = ENNReal.ofReal (D.length j) := by
    change (planePathVectorMeasure (F j)).variation univ = _
    rw [variation_planePathVectorMeasure_univ_eq_length_of_injOn (hF j) (hSimple j),
      ← hLen j, ENNReal.ofReal_toReal (hFin j).ne]
  have hMassSum : (∑' j, (m j).variation univ) = ENNReal.ofReal D.totalLength := by
    simp_rw [hMass]
    exact (ENNReal.ofReal_tsum_of_nonneg D.length_nonneg D.summableLength).symm
  obtain ⟨V, hV, hVvar⟩ := exists_vectorMeasure_hasSum_of_variation_summable m (hMassSum.trans_lt ENNReal.ofReal_lt_top)
  refine ⟨u, V, F, ae_integer_of_hasSum_L1 (fun j => (closedPlanePathFilling_spec (hF j) (hFc j)).1) hfSum,
    D.norm_tsum_le_of_component_filling_bounds _ hfBound, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hV⟩
  · apply planarVariationBound_of_hasSum hfSum (L := D.length) D.summableLength.hasSum
    intro j
    simpa only [hLen] using planarVariationBound_closedPlanePathFilling (hF j) (hFc j)
  · apply ae_zero_outside_of_hasSum hfSum
    intro j
    exact (closedPlanePathFilling_eq_zero_outside (hF j) (hFc j)).mono fun _ hp hout => hp (fun hin => hout (hBall j hin))
  · have hproj (j : D.Index) : projectPlanarDensityL1 basis (f j) = D.fillingTerm hH hI j :=
      projectedLoopFilling_eq_of_same_source (x j) (D.initialLift j) (D.loop j) (hx j) (D.initialLift_coe j)
        (D.lipschitz j) (D.lipschitz j) (hFc j) (D.closedLift hH hI j)
    exact (hfSum.mapL (projectPlanarDensityL1 basis)).unique (by simpa only [hproj] using D.hasSum_filling hH hI)
  · have hReal : Summable fun j => (m j).variation.real univ := by
      simp_rw [Measure.real_def, hMass, ENNReal.toReal_ofReal (D.length_nonneg _)]
      exact D.summableLength
    apply hasPlanarDensityBoundary_of_hasSum hfSum hReal (fun j => (hMass j).trans_lt ENNReal.ofReal_lt_top) hV
    intro j ω hω hωS
    obtain ⟨A, hA⟩ := hωS.exists_bound_of_continuous hω.continuous
    exact ((closedPlanePathFilling_spec (hF j) (hFc j)).2.2 ω hω).trans
      (vectorMeasureOneFormEval_planePath (hF j) hω.continuous hA).symm
  · let π (p : Plane) := (p : Torus basis)
    have hπ : Measurable π := QuotientAddGroup.continuous_mk.measurable
    have hmProj (j : D.Index) : (m j).map π = D.loopMeasure j :=
      (map_planePathVectorMeasure_liftTorusPath (x j) (D.loop j) (hx j)).trans
        (torusPathVectorMeasure_eq_of_same_source (x j) (D.initialLift j) (D.loop j) (hx j) (D.initialLift_coe j))
    apply VectorMeasure.ext
    intro s hs
    rw [VectorMeasure.map_apply _ hπ hs]
    exact (hV (π ⁻¹' s)).unique (by simpa only [← hmProj, VectorMeasure.map_apply _ hπ hs] using hD s hs)
  · exact (hVvar univ).trans_eq (by rw [Measure.sum_apply _ MeasurableSet.univ, hMassSum])
  · intro j
    exact ⟨hF j, hFc j, hPathBall j, hLen j, hPos j⟩

/-- A represented loop family admits a compactly supported planar filling
and a finite boundary that pushes forward to the represented measure. -/
theorem exists_planarLiftedFilling_of_represents {D : SupportedLoopFamily H} {U : VectorMeasure (Torus basis) Plane}
    (hD : D.Represents U) (hH : (μH[1] : Measure (Torus basis)) H < ∞) (hI : ArcInessential H) :
    ∃ (u : Lp ℝ 1 (volume : Measure Plane)) (V : VectorMeasure Plane Plane),
      (∀ᵐ p ∂(volume : Measure Plane), ∃ k : ℤ, u p = k) ∧
      ‖u‖ ≤ D.totalLength ^ 2 / (4 * Real.pi) ∧ PlanarVariationBound u D.totalLength ∧
      (∀ᵐ p ∂(volume : Measure Plane), p ∉ closedBall (0 : Plane) (latticeFundamentalRadius basis + D.totalLength) → u p = 0) ∧
      projectPlanarDensityL1 basis u = D.filling hH hI ∧ HasPlanarDensityBoundary u V ∧
      V.map (fun p : Plane => (p : Torus basis)) = U ∧ V.variation univ ≤ ENNReal.ofReal D.totalLength := by
  obtain ⟨u, V, _, huI, huMass, huVar, huSupport, huProj, huBd, hVProj, hVMass, _, _⟩ :=
    exists_planarLiftedFilling_and_loops_of_represents hD hH hI
  exact ⟨u, V, huI, huMass, huVar, huSupport, huProj, huBd, hVProj, hVMass⟩

/-- Projection preserves the entire variation measure whenever the
lifted variation is bounded by the mass of the projected measure. -/
theorem variation_eq_map_of_planar_lift_mass_le {V : VectorMeasure Plane Plane}
    {U : VectorMeasure (Torus basis) Plane}
    (hProj : V.map (fun p : Plane => (p : Torus basis)) = U)
    (hMass : V.variation univ ≤ ENNReal.ofReal (U.variation.real univ)) :
    U.variation = V.variation.map (fun p : Plane => (p : Torus basis)) := by
  let π (p : Plane) := (p : Torus basis)
  have hπ : Measurable π := QuotientAddGroup.continuous_mk.measurable
  have hle : U.variation ≤ V.variation.map π := hProj ▸ VectorMeasure.variation_map_le
  have hMap : V.variation.map π univ = V.variation univ := by rw [Measure.map_apply hπ MeasurableSet.univ, preimage_univ]
  have hFin : U.variation univ < ∞ := (hle univ).trans_lt (hMap.trans_lt (hMass.trans_lt ENNReal.ofReal_lt_top))
  let : IsFiniteMeasure U.variation := ⟨hFin⟩
  apply Measure.eq_of_le_of_measure_univ_eq hle
  rw [hMap]
  exact le_antisymm (hMap ▸ hle univ) (by simpa only [Measure.real_def, ENNReal.ofReal_toReal hFin.ne] using hMass)

set_option maxHeartbeats 620000 in
/-- Uniformly length-bounded loop families admit planar fillings with an
`L¹`-convergent subsequence, and the projected fillings converge along it. -/
theorem exists_subseq_planarLiftedFillings {H : ℕ → Set (Torus basis)}
    (D : ∀ n, SupportedLoopFamily (H n)) (U : ℕ → VectorMeasure (Torus basis) Plane)
    (hD : ∀ n, (D n).Represents (U n)) (hH : ∀ n, (μH[1] : Measure (Torus basis)) (H n) < ∞)
    (hI : ∀ n, ArcInessential (H n)) {B : ℝ} (hB : 0 ≤ B) (hLength : ∀ n, (D n).totalLength ≤ B) :
    ∃ (u : ℕ → Lp ℝ 1 (volume : Measure Plane)) (v : Lp ℝ 1 (volume : Measure Plane)) (k : ℕ → ℕ),
      (∀ n, projectPlanarDensityL1 basis (u n) = (D n).filling (hH n) (hI n)) ∧
      (∀ᵐ p ∂(volume : Measure Plane), ∃ l : ℤ, v p = l) ∧ StrictMono k ∧
      Tendsto (u ∘ k) atTop (𝓝 v) ∧
      Tendsto (fun n => (D (k n)).filling (hH (k n)) (hI (k n))) atTop (𝓝 (projectPlanarDensityL1 basis v)) := by
  choose u _ huI huMass huVar huSupport huProj _ _ _ using
    fun n => exists_planarLiftedFilling_of_represents (hD n) (hH n) (hI n)
  let R := latticeFundamentalRadius basis + B
  let M := B ^ 2 / (4 * Real.pi)
  have hTotLen (n : ℕ) : 0 ≤ (D n).totalLength := tsum_nonneg (D n).length_nonneg
  have huM (n : ℕ) : ‖u n‖ ≤ M := (huMass n).trans (div_le_div_of_nonneg_right
    ((sq_le_sq₀ (hTotLen n) hB).mpr (hLength n)) (by positivity))
  have huB (n : ℕ) : PlanarVariationBound (u n) B := by
    intro ψ hψ hψS hψ₁ v
    exact (huVar n ψ hψ hψS hψ₁ v).trans (mul_le_mul_of_nonneg_right (hLength n) (norm_nonneg _))
  have huR (n : ℕ) : ∀ᵐ p ∂(volume : Measure Plane), p ∉ closedBall (0 : Plane) R → u n p = 0 :=
    (huSupport n).mono fun _ hx hp => hx (fun h => hp (closedBall_subset_closedBall (by dsimp [R]; linarith [hLength n]) h))
  have hM : 0 ≤ M := by dsimp [M]; positivity
  obtain ⟨v, hv, k, hk, huv⟩ := (isCompact_planarIntegralDensities R M B hM hB).tendsto_subseq
    (x := u) (fun n => ⟨huM n, huB n, huR n, huI n⟩)
  refine ⟨u, v, k, huProj, hv.2.2.2, hk, huv, ?_⟩
  simpa only [Function.comp_def, huProj] using
    ((projectPlanarDensityL1 basis).continuous.tendsto v).comp huv

/-- A strong limit of lifted densities has the weak limit boundary after projection. -/
theorem projected_boundary_eq_of_tendsto {u : ℕ → Lp ℝ 1 (volume : Measure Plane)}
    {v : Lp ℝ 1 (volume : Measure Plane)} (hL : Tendsto u atTop (𝓝 v))
    {U : ℕ → VectorMeasure (Torus basis) Plane} {V : VectorMeasure (Torus basis) Plane}
    (ω : ContinuousOneForm basis) (hω : ContDiff ℝ 1 (fun p : Plane => ω (p : Torus basis)))
    (hBd : ∀ n, (∫ q, projectPlanarDensityL1 basis (u n) q * exteriorDerivativeCoefficient ω q ∂latticeArea basis) =
      vectorMeasureOneFormEval (U n) ω)
    (hV : Tendsto (fun n => vectorMeasureOneFormEval (U n) ω) atTop (𝓝 (vectorMeasureOneFormEval V ω))) :
    (∫ q, projectPlanarDensityL1 basis v q * exteriorDerivativeCoefficient ω q ∂latticeArea basis) =
      vectorMeasureOneFormEval V ω := by
  let ψ : C(Torus basis, ℝ) := ⟨exteriorDerivativeCoefficient ω,
    LatticePolygon.continuous_exteriorDerivativeCoefficient ω hω⟩
  let Λ := integralAgainstBoundedTest (latticeArea basis) ψ ψ.continuous.aestronglyMeasurable
    (Eventually.of_forall ψ.norm_coe_le_norm)
  have h := (Λ.comp (projectPlanarDensityL1 basis)).continuous.tendsto v |>.comp hL
  change Tendsto (fun n => ∫ q, projectPlanarDensityL1 basis (u n) q * exteriorDerivativeCoefficient ω q ∂latticeArea basis)
    atTop (𝓝 (∫ q, projectPlanarDensityL1 basis v q * exteriorDerivativeCoefficient ω q ∂latticeArea basis)) at h
  simp_rw [hBd] at h
  exact tendsto_nhds_unique h hV

/-- A strong planar density limit preserves the upper bound on boundary
action supplied by the limiting masses. -/
theorem abs_integral_planarCurl_le_of_tendsto {u : ℕ → Lp ℝ 1 (volume : Measure Plane)}
    {v : Lp ℝ 1 (volume : Measure Plane)} (hL : Tendsto u atTop (𝓝 v))
    {U : ℕ → VectorMeasure Plane Plane} [∀ n, IsFiniteMeasure (U n).variation]
    (hBd : ∀ n, HasPlanarDensityBoundary (u n) (U n)) {B : ℕ → ℝ} {b : ℝ}
    (hB : ∀ n, (U n).variation.real univ ≤ B n) (hLim : Tendsto B atTop (𝓝 b))
    {ω : Plane → Plane →L[ℝ] ℝ} (hω : ContDiff ℝ 1 ω) (hωS : HasCompactSupport ω)
    {A : ℝ} (hA : ∀ p, ‖ω p‖ ≤ A) :
    |∫ p, v p * planarExteriorDerivativeCoefficient ω p| ≤ A * b := by
  let d := planarExteriorDerivativeCoefficient ω
  have hd : Continuous d := continuous_planarExteriorDerivativeCoefficient hω
  obtain ⟨C, hC⟩ := (hasCompactSupport_planarExteriorDerivativeCoefficient hωS).exists_bound_of_continuous hd
  let Λ := integralAgainstBoundedTest (volume : Measure Plane) d hd.aestronglyMeasurable (Eventually.of_forall hC)
  have hT := ((Λ.continuous.tendsto v).comp hL).abs
  apply le_of_tendsto_of_tendsto' hT (hLim.const_mul A)
  intro n
  change |∫ p, u n p * planarExteriorDerivativeCoefficient ω p| ≤ A * B n
  rw [hBd n ω hω hωS]
  exact (abs_vectorMeasureOneFormEval_le (U n) hω.continuous.measurable hA).trans
    (mul_le_mul_of_nonneg_left (hB n) ((norm_nonneg _).trans (hA 0)))

set_option maxHeartbeats 900000 in
/-- A planar density whose boundary has a summable simple-loop representation
projects to the canonical filling on an arc-inessential set carrying the
projected loop images. -/
theorem projectPlanarDensity_eq_familyFilling_of_loop_representation
    {u : Lp ℝ 1 (volume : Measure Plane)} {V : VectorMeasure Plane Plane}
    (hu : HasPlanarDensityBoundary u V) {J : Type} [Countable J] (F : J → C(I, Plane)) {K : J → ℝ≥0}
    (hF : ∀ j, LipschitzWith (K j) (F j)) (hClosed : ∀ j, F j 0 = F j 1)
    (hSimple : ∀ j, InjOn (F j) {t : I | 0 < t.val ∧ t.val < 1})
    (hLength : Summable fun j => (eVariationOn (F j) univ).toReal)
    (hSum : ∀ s : Set Plane, HasSum (fun j => planePathVectorMeasure (F j) s) (V s))
    (hH : (μH[1] : Measure (Torus basis)) H < ∞) (hI : ArcInessential H)
    (hSupp : ∀ j, range (fun t : I => (F j t : Torus basis)) ⊆ H) :
    ∃ D : SupportedLoopFamily H, D.Represents (V.map (fun p : Plane => (p : Torus basis))) ∧
      projectPlanarDensityL1 basis u = D.filling hH hI := by
  let π (p : Plane) := (p : Torus basis)
  have hπ : Continuous π := QuotientAddGroup.continuous_mk
  let γ (j : J) : Path (π (F j 0)) (π (F j 0)) :=
    ⟨⟨π ∘ F j, hπ.comp (F j).continuous⟩, rfl, congrArg π (hClosed j).symm⟩
  have hγ (j : J) : LipschitzWith (K j) (γ j) := by
    change LipschitzWith (K j) ((fun p : Plane => (p : Torus basis)) ∘ (F j : I → Plane))
    simpa only [one_mul] using (lipschitzWith_torusProjection basis).comp (hF j)
  have hγSimple (j : J) : InjOn (γ j) {t : I | 0 < t.val ∧ t.val < 1} := by
    intro a ha b hb hab
    exact hSimple j ha hb (injOn_torusProjection_of_arcInessential hH hI (hF j) (hSimple j) (hSupp j)
      (mem_range_self a) (mem_range_self b) hab)
  have hγLen (j : J) : eVariationOn (γ j) univ = eVariationOn (F j) univ :=
    eVariationOn_projectedPath_eq basis (F j)
  let D : SupportedLoopFamily H :=
    { Index := J, countable := inferInstance, base := fun j => π (F j 0), loop := γ,
      lipschitzBound := K, lipschitz := hγ, simple := hγSimple, supported := hSupp,
      summableLength := by simpa only [hγLen] using hLength }
  let cov := (torusProjection_isAddQuotientCoveringMap basis).isCoveringMap
  have hLift (j : J) : liftTorusPath basis (F j 0) (γ j) rfl = F j :=
    ((cov.eq_liftPath_iff' _).mpr ⟨rfl, rfl⟩).symm
  have hm (j : D.Index) : (planePathVectorMeasure (F j)).map π = D.loopMeasure j := by
    rw [← hLift j, map_planePathVectorMeasure_liftTorusPath]
    exact torusPathVectorMeasure_eq_of_same_source (F j 0) (D.initialLift j) (γ j) rfl (D.initialLift_coe j)
  refine ⟨D, ?_, ?_⟩
  · intro s hs
    rw [VectorMeasure.map_apply _ hπ.measurable hs]
    simpa only [← hm, VectorMeasure.map_apply _ hπ.measurable hs] using hSum (π ⁻¹' s)
  · let f (j : D.Index) := closedPlanePathFilling (hF j) (hClosed j)
    let v := ∑' j, f j
    have hLen (j : D.Index) : D.length j = (eVariationOn (F j) univ).toReal := congrArg ENNReal.toReal (hγLen j)
    have hf (j : D.Index) : ‖f j‖ ≤ (D.length j) ^ 2 / (4 * Real.pi) := by
      simpa only [hLen] using (closedPlanePathFilling_spec (hF j) (hClosed j)).2.1
    have hfSum : HasSum f v := (Summable.of_norm
      (Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hf (D.summable_sq_length.div_const _))).hasSum
    let m (j : D.Index) := planePathVectorMeasure (F j)
    have hVar (j : D.Index) : (m j).variation univ = eVariationOn (F j) univ :=
      variation_planePathVectorMeasure_univ_eq_length_of_injOn (hF j) (hSimple j)
    have hFin (j : D.Index) : (m j).variation univ < ∞ := by
      rw [hVar, ← ofReal_integral_planePathVelocity_norm_eq_length (hF j)]
      exact ENNReal.ofReal_lt_top
    have hMass : Summable fun j => (m j).variation.real univ := by
      simpa only [Measure.real_def, hVar] using hLength
    have hBoundary : HasPlanarDensityBoundary v V := by
      apply hasPlanarDensityBoundary_of_hasSum hfSum hMass hFin hSum
      intro j ω hω hωS
      obtain ⟨A, hA⟩ := hωS.exists_bound_of_continuous hω.continuous
      exact ((closedPlanePathFilling_spec (hF j) (hClosed j)).2.2 ω hω).trans
        (vectorMeasureOneFormEval_planePath (hF j) hω.continuous hA).symm
    have he : u = v := eq_planarDensity_of_same_boundary fun ω hω hωS =>
      (hu ω hω hωS).trans (hBoundary ω hω hωS).symm
    have hProj (j : D.Index) : projectPlanarDensityL1 basis (f j) = D.fillingTerm hH hI j := by
      have hLc : liftTorusPath basis (F j 0) (γ j) rfl 0 = liftTorusPath basis (F j 0) (γ j) rfl 1 := by
        rw [hLift]; exact hClosed j
      have hFL := lipschitzWith_liftTorusPath basis (F j 0) (γ j) rfl (hγ j)
      have hSame : f j = closedPlanePathFilling hFL hLc := by
        apply eq_closedPlanePathFilling_of_boundary hFL hLc
        intro ω hω _
        rw [hLift]
        exact (closedPlanePathFilling_spec (hF j) (hClosed j)).2.2 ω hω
      rw [hSame]
      exact projectedLoopFilling_eq_of_same_source (F j 0) (D.initialLift j) (γ j) rfl (D.initialLift_coe j)
        (hγ j) (D.lipschitz j) hLc (D.closedLift hH hI j)
    rw [he]
    exact (hfSum.mapL (projectPlanarDensityL1 basis)).unique (by simpa only [hProj] using D.hasSum_filling hH hI)

end MinMax.FlatTorus
