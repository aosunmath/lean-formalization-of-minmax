import MinMax.FlatTorus.PlanarRankedLoopFamilies
import MinMax.FlatTorus.Systole

/-!
# Weak limits of ranked torus loops

Lift loops from a bounded fundamental domain, keeping their lattice-valued
endpoint displacements. All sufficiently short lifts close in the plane.
-/

namespace MinMax.FlatTorus

open Filter Function MeasureTheory Metric Set Topology unitInterval
open scoped ENNReal NNReal

variable {basis : LatticeBasis}

/-- The plane path vector measure pushed forward to the flat torus. -/
noncomputable def projectedPlanePathMeasure (F : C(I, Plane)) : VectorMeasure (Torus basis) Plane :=
  (planePathVectorMeasure F).map (fun p : Plane => (p : Torus basis))

theorem variation_projectedPlanePathMeasure_univ_le {F : C(I, Plane)} {K : ℝ≥0}
    (hF : LipschitzWith K F) :
    (projectedPlanePathMeasure (basis := basis) F).variation univ ≤ eVariationOn F univ := by
  have hq : Measurable (fun p : Plane => (p : Torus basis)) := QuotientAddGroup.continuous_mk.measurable
  have h := VectorMeasure.variation_map_le (μ := planePathVectorMeasure F)
    (φ := fun p : Plane => (p : Torus basis)) univ
  rw [Measure.map_apply hq MeasurableSet.univ, preimage_univ] at h
  exact h.trans (variation_planePathVectorMeasure_univ_le_length hF)

theorem projectedPlanePathMeasure_eval {F : C(I, Plane)} {K : ℝ≥0} (hF : LipschitzWith K F)
    (ω : ContinuousOneForm basis) :
    vectorMeasureOneFormEval (projectedPlanePathMeasure F) ω =
      planePathOneFormEval F (fun p : Plane => ω (p : Torus basis)) := by
  have hq : Continuous (fun p : Plane => (p : Torus basis)) := QuotientAddGroup.continuous_mk
  let : IsFiniteMeasure (planePathVectorMeasure F).variation :=
    ⟨(variation_planePathVectorMeasure_univ_le_length hF).trans_lt
      ((eVariationOn_planarPath_le hF).trans_lt ENNReal.coe_lt_top)⟩
  rw [projectedPlanePathMeasure, vectorMeasureOneFormEval_map _ hq.measurable ω.continuous.measurable ω.norm_coe_le_norm]
  exact vectorMeasureOneFormEval_planePath hF (ω.continuous.comp hq) fun p => ω.norm_coe_le_norm _

private theorem planePathOneFormEval_eq_of_eqOn_range (F : C(I, Plane))
    {ω η : Plane → Plane →L[ℝ] ℝ} (h : EqOn ω η (range F)) :
    planePathOneFormEval F ω = planePathOneFormEval F η := by
  apply integral_congr_ae
  refine Eventually.of_forall fun t => ?_
  exact congrArg (fun a : Plane →L[ℝ] ℝ => a (planePathVelocity F t))
    (h (mem_range_self (projIcc 0 1 zero_le_one t)))

/-- A mass-summable family of projected paths is identified by its total
evaluation on smooth periodic forms. -/
theorem projectedPathFamily_represents_of_eval_eq {J : Type*} [Countable J]
    (G : J → C(I, Plane)) {K : J → ℝ≥0} (hG : ∀ j, LipschitzWith (K j) (G j))
    (hLen : (∑' j, eVariationOn (G j) univ) < ∞) (V : VectorMeasure (Torus basis) Plane) [IsFiniteMeasure V.variation]
    (hEval : ∀ ω : ContinuousOneForm basis, ContDiff ℝ 1 (fun p : Plane => ω (p : Torus basis)) →
      (∑' j, planePathOneFormEval (G j) (fun p : Plane => ω (p : Torus basis))) = vectorMeasureOneFormEval V ω) :
    V.variation univ ≤ (∑' j, eVariationOn (G j) univ) ∧
      ∀ t : Set (Torus basis), HasSum (fun j => (projectedPlanePathMeasure (G j)) t) (V t) := by
  let m (j : J) := projectedPlanePathMeasure (basis := basis) (G j)
  have hm (j : J) : (m j).variation univ ≤ eVariationOn (G j) univ :=
    variation_projectedPlanePathMeasure_univ_le (hG j)
  have hMass : (∑' j, (m j).variation univ) < ∞ := (ENNReal.tsum_le_tsum hm).trans_lt hLen
  obtain ⟨M, hM, hMVar⟩ := exists_vectorMeasure_hasSum_of_variation_summable m hMass
  have hMassM : M.variation univ ≤ ∑' j, (m j).variation univ := by
    simpa only [Measure.sum_apply _ MeasurableSet.univ] using hMVar univ
  let : IsFiniteMeasure M.variation := ⟨hMassM.trans_lt hMass⟩
  have he : M = V := by
    apply torusVectorMeasure_ext_of_smooth_tests
    intro ω hω
    have hPair := hasSum_vectorMeasureOneFormEval m M
      (fun j => (ENNReal.le_tsum j).trans_lt hMass) (ENNReal.summable_toReal hMass.ne)
      (fun t _ => hM t) ω.continuous.measurable ω.norm_coe_le_norm
    rw [← hPair.tsum_eq]
    simpa only [m, projectedPlanePathMeasure_eval (hG _)] using hEval ω hω
  exact ⟨(he ▸ hMassM).trans (ENNReal.tsum_le_tsum hm), he ▸ hM⟩

set_option maxHeartbeats 850000 in
private theorem exists_ranked_latticePathLifts {H : Set (Torus basis)}
    {D : SupportedLoopFamily H} {U : VectorMeasure (Torus basis) Plane} (hD : D.Represents U)
    {R : ℝ≥0} (hR : D.totalLength ≤ (R : ℝ)) :
    let C := closedBall (0 : Plane) (latticeFundamentalRadius basis + (R : ℝ))
    ∃ F : ℕ → C(I, Plane),
      (∀ j : ℕ, LipschitzWith (R / (j + 1 : ℝ≥0)) (F j) ∧
        F j 1 - F j 0 ∈ lattice basis ∧ range (F j) ⊆ C) ∧
      (∑' j, eVariationOn (F j) univ) ≤ ENNReal.ofReal D.totalLength ∧
      ∀ ω : ContinuousOneForm basis, (∑' j, planePathOneFormEval (F j) (fun p : Plane => ω (p : Torus basis))) =
        vectorMeasureOneFormEval U ω := by
  let C₀ := closedBall (0 : Plane) (latticeFundamentalRadius basis + (R : ℝ))
  have hC₀ : (0 : Plane) ∈ C₀ := mem_closedBall_self (add_nonneg (latticeFundamentalRadius_nonneg basis) R.coe_nonneg)
  obtain ⟨sec, _, hSec, hSecProj⟩ := exists_measurable_fundamentalDomain_section basis
  let x (j : D.Index) := sec (D.base j)
  have hx (j : D.Index) : (x j : Torus basis) = D.base j := hSecProj _
  have hxNorm (j : D.Index) : ‖x j‖ ≤ latticeFundamentalRadius basis := by
    have h := ZSpan.norm_fract_le basis (x j)
    rwa [ZSpan.fract_eq_self.mpr (hSec (D.base j))] at h
  let F (j : D.Index) := liftTorusPath basis (x j) (D.loop j) (hx j)
  have hF (j : D.Index) := lipschitzWith_liftTorusPath basis (x j) (D.loop j) (hx j) (D.lipschitz j)
  have hZero (j : D.Index) : F j 0 = x j := liftTorusPath_zero basis (x j) (D.loop j) (hx j)
  have hDisp (j : D.Index) : F j 1 - F j 0 ∈ lattice basis := by
    rw [hZero j]
    exact QuotientAddGroup.eq_iff_sub_mem.mp ((coe_liftTorusPath_one basis (x j) (D.loop j) (hx j)).trans (hx j).symm)
  have hLen (j : D.Index) : eVariationOn (F j) univ = eVariationOn (D.loop j) univ :=
    eVariationOn_liftTorusPath basis (x j) (D.loop j) (hx j)
  have hFinite (j : D.Index) : eVariationOn (F j) univ < ∞ :=
    (eVariationOn_planarPath_le (hF j)).trans_lt ENNReal.coe_lt_top
  have hPos (j : D.Index) : 0 < (eVariationOn (F j) univ).toReal := by
    let a : I := ⟨1 / 3, by constructor <;> norm_num⟩
    let b : I := ⟨2 / 3, by constructor <;> norm_num⟩
    have hne : F j a ≠ F j b := by
      intro he
      have h := congrArg (fun p : Plane => (p : Torus basis)) he
      change (liftTorusPath basis (x j) (D.loop j) (hx j) a : Torus basis) =
        (liftTorusPath basis (x j) (D.loop j) (hx j) b : Torus basis) at h
      rw [congrFun (liftTorusPath_lifts basis (x j) (D.loop j) (hx j)) a,
        congrFun (liftTorusPath_lifts basis (x j) (D.loop j) (hx j)) b] at h
      have hab := D.simple j (by dsimp [a]; norm_num) (by dsimp [b]; norm_num) h
      have hev := congrArg Subtype.val hab
      norm_num [a, b] at hev
    exact ENNReal.toReal_pos ((edist_pos.mpr hne).trans_le
      (eVariationOn.edist_le (F j) (mem_univ a) (mem_univ b))).ne' (hFinite j).ne
  have hSupport (j : D.Index) : range (F j) ⊆ C₀ := by
    rintro _ ⟨t, rfl⟩
    apply mem_closedBall.mpr
    have hd := ENNReal.toReal_mono (hFinite j).ne (eVariationOn.edist_le (F j) (mem_univ t) (mem_univ 0))
    rw [← dist_edist, hZero j, hLen j] at hd
    exact (dist_triangle (F j t) (x j) 0).trans (by
      rw [dist_zero_right]
      exact (add_le_add (hd.trans ((D.length_le_totalLength j).trans hR)) (hxNorm j)).trans_eq (add_comm _ _))
  obtain ⟨G, hG, hL, _, hAct⟩ := exists_lengthRanked_planarPathFamily_of_displacement
    ⟨0, hC₀⟩ (lattice basis).zero_mem F hF hDisp hSupport hPos
    (by simpa only [hLen] using D.summableLength)
    (by simpa only [hLen, SupportedLoopFamily.totalLength, SupportedLoopFamily.length] using hR)
  refine ⟨G, hG, hL.trans_eq ?_, ?_⟩
  · rw [SupportedLoopFamily.totalLength, ENNReal.ofReal_tsum_of_nonneg D.length_nonneg D.summableLength]
    exact tsum_congr fun j => by rw [SupportedLoopFamily.length, ← hLen j, ENNReal.ofReal_toReal (hFinite j).ne]
  · intro ω
    let ω₀ (p : Plane) := ω (p : Torus basis)
    have hMass : Summable fun j => (D.loopMeasure j).variation.real univ := by
      simpa only [Measure.real_def, D.variation_loopMeasure_univ] using D.summableLength
    have hSum := hasSum_vectorMeasureOneFormEval D.loopMeasure U D.variation_loopMeasure_lt_top hMass hD
      ω.continuous.measurable ω.norm_coe_le_norm
    have hm (j : D.Index) : projectedPlanePathMeasure (F j) = D.loopMeasure j :=
      (map_planePathVectorMeasure_liftTorusPath (x j) (D.loop j) (hx j)).trans
        (torusPathVectorMeasure_eq_of_same_source (x j) (D.initialLift j) (D.loop j) (hx j) (D.initialLift_coe j))
    have he (j : D.Index) : planePathOneFormEval (F j) ω₀ = vectorMeasureOneFormEval (D.loopMeasure j) ω :=
      (projectedPlanePathMeasure_eval (hF j) ω).symm.trans (congrArg (fun m => vectorMeasureOneFormEval m ω) (hm j))
    rw [hAct ω₀ (ω.continuous.comp QuotientAddGroup.continuous_mk)]
    simp_rw [he]
    exact hSum.tsum_eq

/-- There is a length rank above which every lift with lattice endpoints
already closes in the plane. -/
theorem exists_ranked_latticePath_closed_threshold (basis : LatticeBasis) (R : ℝ≥0) :
    ∃ N : ℕ, ∀ j : ℕ, N ≤ j → ∀ F : C(I, Plane),
      LipschitzWith (R / (j + 1 : ℝ≥0)) F → F 1 - F 0 ∈ lattice basis → F 0 = F 1 := by
  obtain ⟨v, hne, hSys⟩ := exists_latticeSystole_eq basis
  have hNorm : 0 < ‖(v : Plane)‖ := norm_pos_iff.mpr (fun hv => hne (Subtype.ext hv))
  have hSmall : Tendsto (fun j : ℕ => (R : ℝ) / (j + 1 : ℝ)) atTop (𝓝 0) := by
    simpa only [mul_one_div, mul_zero] using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul (R : ℝ)
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hSmall.eventually (gt_mem_nhds hNorm))
  refine ⟨N, fun j hj F hF hDisp => ?_⟩
  by_contra hne'
  let z : lattice basis := ⟨F 1 - F 0, hDisp⟩
  have hz : z ≠ 0 := fun h => hne' ((sub_eq_zero.mp (congrArg Subtype.val h)).symm)
  have hSys' := latticeSystole_le_norm hz
  rw [hSys, ENNReal.ofReal_le_ofReal_iff (norm_nonneg _)] at hSys'
  have hd := hF.dist_le_mul (1 : I) 0
  have hUnit : dist (1 : I) 0 = 1 := by
    change dist (1 : ℝ) 0 = 1
    simp
  rw [hUnit, mul_one, dist_eq_norm, NNReal.coe_div, NNReal.coe_add, NNReal.coe_natCast, NNReal.coe_one] at hd
  exact (not_lt_of_ge (hSys'.trans hd)) (hN j hj)

/-- Coordinatewise convergence of ranked lifts preserves the series of evaluations
on smooth torus forms. The paths all stay in a fixed closed ball. -/
theorem tendsto_tsum_projectedPathOneFormEval_of_ranked {F : ℕ → ℕ → C(I, Plane)} {G : ℕ → C(I, Plane)}
    {R : ℝ≥0} {R₀ : ℝ} (hF : ∀ n j : ℕ, LipschitzWith (R / (j + 1 : ℝ≥0)) (F n j))
    {N : ℕ} (hClosed : ∀ n j : ℕ, N ≤ j → F n j 0 = F n j 1)
    (hG : ∀ j : ℕ, LipschitzWith (R / (j + 1 : ℝ≥0)) (G j))
    (hFRange : ∀ n j : ℕ, range (F n j) ⊆ closedBall (0 : Plane) R₀)
    (hGRange : ∀ j : ℕ, range (G j) ⊆ closedBall (0 : Plane) R₀)
    (hCoord : ∀ j, Tendsto (fun n => F n j) atTop (𝓝 (G j)))
    (ω : ContinuousOneForm basis) (hω : ContDiff ℝ 1 (fun p : Plane => ω (p : Torus basis))) :
    Tendsto (fun n => ∑' j, planePathOneFormEval (F n j) (fun p : Plane => ω (p : Torus basis))) atTop
      (𝓝 (∑' j, planePathOneFormEval (G j) (fun p : Plane => ω (p : Torus basis)))) := by
  let C := closedBall (0 : Plane) R₀
  have hInner : C ⊆ ball (0 : Plane) (R₀ + 1) := fun p hp =>
    mem_ball.mpr ((mem_closedBall.mp hp).trans_lt (lt_add_one _))
  obtain ⟨ρ, hρ, _, hρSupport, hρOne⟩ := exists_contDiff_support_eq_eq_one_iff (n := 1)
    isOpen_ball isClosed_closedBall hInner
  have hρS : HasCompactSupport ρ := HasCompactSupport.of_support_subset_isCompact
    (isCompact_closedBall (0 : Plane) (R₀ + 1)) (by rw [hρSupport]; exact ball_subset_closedBall)
  let η (p : Plane) := ρ p • ω (p : Torus basis)
  have hη : ContDiff ℝ 1 η := hρ.smul hω
  have hEq (p : Plane) (hp : p ∈ C) : η p = ω (p : Torus basis) := by
    simp only [η, (hρOne p).mp hp, one_smul]
  have hFAct (n j : ℕ) : planePathOneFormEval (F n j) η =
      planePathOneFormEval (F n j) (fun p : Plane => ω (p : Torus basis)) :=
    planePathOneFormEval_eq_of_eqOn_range _ (fun p hp => hEq p (hFRange n j hp))
  have hGAct (j : ℕ) : planePathOneFormEval (G j) η =
      planePathOneFormEval (G j) (fun p : Plane => ω (p : Torus basis)) :=
    planePathOneFormEval_eq_of_eqOn_range _ (fun p hp => hEq p (hGRange j hp))
  have hh := tendsto_tsum_planePathOneFormEval_of_ranked_eventually_closed hF hClosed hG hCoord hη hρS.smul_right
  simpa only [hFAct, hGAct] using hh

set_option maxHeartbeats 950000 in
/-- Weak limits of countable torus loop families of bounded total length
are sums of projections of Lipschitz paths with lattice endpoint displacement.
The total length is at most the limit of the original length bounds. -/
theorem exists_projectedPathFamily_of_weak_loopFamilies {H : ℕ → Set (Torus basis)}
    (D : ∀ n, SupportedLoopFamily (H n)) {U : ℕ → VectorMeasure (Torus basis) Plane}
    (hD : ∀ n, (D n).Represents (U n)) (V : VectorMeasure (Torus basis) Plane) [IsFiniteMeasure V.variation]
    {R : ℝ≥0} (hR : ∀ n, (D n).totalLength ≤ (R : ℝ)) {b : ℝ≥0∞} (hb : b < ∞)
    (hB : Tendsto (fun n => ENNReal.ofReal (D n).totalLength) atTop (𝓝 b))
    (hWeak : ∀ ω : ContinuousOneForm basis, ContDiff ℝ 1 (fun p : Plane => ω (p : Torus basis)) →
      Tendsto (fun n => vectorMeasureOneFormEval (U n) ω) atTop (𝓝 (vectorMeasureOneFormEval V ω))) :
    ∃ G : ℕ → C(I, Plane),
      (∀ j : ℕ, LipschitzWith (R / (j + 1 : ℝ≥0)) (G j) ∧ G j 1 - G j 0 ∈ lattice basis) ∧
      V.variation univ ≤ (∑' j, eVariationOn (G j) univ) ∧ (∑' j, eVariationOn (G j) univ) ≤ b ∧
      ∀ s : Set (Torus basis), HasSum (fun j => ((planePathVectorMeasure (G j)).map (fun p : Plane => (p : Torus basis))) s)
        (V s) := by
  let R₀ := latticeFundamentalRadius basis + (R : ℝ)
  choose F hF hLength hEval using fun n => exists_ranked_latticePathLifts (hD n) (hR n)
  obtain ⟨N, hN⟩ := exists_ranked_latticePath_closed_threshold basis R
  have hClosed (n j : ℕ) (hj : N ≤ j) : F n j 0 = F n j 1 :=
    hN j hj (F n j) (hF n j).1 (hF n j).2.1
  have hLattice : IsClosed ((lattice basis).toAddSubgroup : Set Plane) :=
    (lattice basis).toAddSubgroup.isClosed_of_discreteTopology
  obtain ⟨G, k, hk, hG, hCoord, hL, _⟩ := exists_subseq_planarLoopFamilies_of_displacement
    (isCompact_closedBall (0 : Plane) R₀) hLattice F hF hClosed hB hLength
  have hBoundary (ω : ContinuousOneForm basis) (hω : ContDiff ℝ 1 (fun p : Plane => ω (p : Torus basis))) :
      (∑' j, planePathOneFormEval (G j) (fun p : Plane => ω (p : Torus basis))) = vectorMeasureOneFormEval V ω := by
    have hh := tendsto_tsum_projectedPathOneFormEval_of_ranked (F := fun n => F (k n))
      (fun n j => (hF (k n) j).1) (fun n j hj => hClosed (k n) j hj) (fun j => (hG j).1)
      (fun n j => (hF (k n) j).2.2) (fun j => (hG j).2.2) hCoord ω hω
    simp_rw [hEval] at hh
    exact tendsto_nhds_unique hh ((hWeak ω hω).comp hk.tendsto_atTop)
  obtain ⟨hMass, hSum⟩ := projectedPathFamily_represents_of_eval_eq G (fun j => (hG j).1) (hL.trans_lt hb) V hBoundary
  exact ⟨G, fun j => ⟨(hG j).1, (hG j).2.1⟩, hMass, hL, hSum⟩

/-- When the original total lengths converge to the mass of the weak limit,
the limiting projected path representation has additive mass. -/
theorem exists_mass_additive_projectedPathFamily_of_weak_loopFamilies {H : ℕ → Set (Torus basis)}
    (D : ∀ n, SupportedLoopFamily (H n)) {U : ℕ → VectorMeasure (Torus basis) Plane}
    (hD : ∀ n, (D n).Represents (U n)) (V : VectorMeasure (Torus basis) Plane) [IsFiniteMeasure V.variation]
    {R : ℝ≥0} (hR : ∀ n, (D n).totalLength ≤ (R : ℝ))
    (hLength : Tendsto (fun n => ENNReal.ofReal (D n).totalLength) atTop (𝓝 (V.variation univ)))
    (hWeak : ∀ ω : ContinuousOneForm basis, ContDiff ℝ 1 (fun p : Plane => ω (p : Torus basis)) →
      Tendsto (fun n => vectorMeasureOneFormEval (U n) ω) atTop (𝓝 (vectorMeasureOneFormEval V ω))) :
    ∃ G : ℕ → C(I, Plane),
      (∀ j : ℕ, LipschitzWith (R / (j + 1 : ℝ≥0)) (G j) ∧ G j 1 - G j 0 ∈ lattice basis) ∧
      (∑' j, eVariationOn (G j) univ) = V.variation univ ∧
      V.variation = Measure.sum (fun j =>
        ((planePathVectorMeasure (G j)).map (fun p : Plane => (p : Torus basis))).variation) ∧
      ∀ s : Set (Torus basis), HasSum (fun j => ((planePathVectorMeasure (G j)).map (fun p : Plane => (p : Torus basis))) s)
        (V s) := by
  obtain ⟨G, hG, hMass, hL, hSum⟩ := exists_projectedPathFamily_of_weak_loopFamilies D hD V hR
    (measure_lt_top _ _) hLength hWeak
  let m (j : ℕ) := projectedPlanePathMeasure (basis := basis) (G j)
  have hle := variation_le_sum_of_vectorMeasure_hasSum m V (fun s _ => hSum s)
  have hTotal : (Measure.sum fun j => (m j).variation) univ ≤ V.variation univ := by
    rw [Measure.sum_apply _ MeasurableSet.univ]
    exact (ENNReal.tsum_le_tsum fun j => variation_projectedPlanePathMeasure_univ_le (hG j).1).trans hL
  exact ⟨G, hG, le_antisymm hL hMass, Measure.eq_of_le_of_measure_univ_eq hle (le_antisymm (hle univ) hTotal), hSum⟩

end MinMax.FlatTorus
