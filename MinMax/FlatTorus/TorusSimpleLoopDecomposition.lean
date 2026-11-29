import MinMax.FlatTorus.PlanarSimpleLoopDecomposition
import MinMax.FlatTorus.TorusRankedLoopClosure
import MinMax.FlatTorus.TorusVectorMeasureMass

/-!
# Simple-loop representations of torus vector measures

Ranked lifts can be based in a bounded fundamental domain. A minimum
of the squared length sum gives simple projected loops by splitting.
-/

namespace MinMax.FlatTorus

open Filter Function MeasureTheory Metric Set Topology unitInterval
open scoped ENNReal NNReal

variable {basis : LatticeBasis}

private def rankedTorusCarrier (basis : LatticeBasis) (R : ℝ≥0) : Set Plane :=
  closedBall 0 (latticeFundamentalRadius basis + (R : ℝ))

private theorem zero_mem_rankedTorusCarrier (basis : LatticeBasis) (R : ℝ≥0) :
    0 ∈ rankedTorusCarrier basis R :=
  mem_closedBall_self (add_nonneg (latticeFundamentalRadius_nonneg basis) R.coe_nonneg)

private def rankedTorusPaths (basis : LatticeBasis) (R : ℝ≥0) : Set (ℕ → C(I, Plane)) :=
  Set.pi univ fun j => {F | LipschitzWith (R / (j + 1 : ℝ≥0)) F ∧ F 1 - F 0 ∈ lattice basis ∧
    range F ⊆ rankedTorusCarrier basis R}

private def rankedTorusRepresentations (R : ℝ≥0) (V : VectorMeasure (Torus basis) Plane) : Set (ℕ → C(I, Plane)) :=
  {G | G ∈ rankedTorusPaths basis R ∧ (∑' j, eVariationOn (G j) univ) ≤ V.variation univ ∧
    ∀ ω : ContinuousOneForm basis, ContDiff ℝ 1 (fun p : Plane => ω (p : Torus basis)) →
      (∑' j, planePathOneFormEval (G j) (fun p : Plane => ω (p : Torus basis))) = vectorMeasureOneFormEval V ω}

private theorem isCompact_rankedTorusRepresentations (R : ℝ≥0) (V : VectorMeasure (Torus basis) Plane) :
    IsCompact (rankedTorusRepresentations R V) := by
  have hLattice : IsClosed ((lattice basis).toAddSubgroup : Set Plane) :=
    (lattice basis).toAddSubgroup.isClosed_of_discreteTopology
  have hPaths : IsCompact (rankedTorusPaths basis R) := isCompact_univ_pi
    fun j => isCompact_planarLipschitzPaths_of_displacement (isCompact_closedBall _ _) hLattice (R / (j + 1 : ℝ≥0))
  apply hPaths.of_isClosed_subset _ (fun _ h => h.1)
  apply isSeqClosed_iff_isClosed.mp
  intro F G hF hG
  have hGPath : G ∈ rankedTorusPaths basis R :=
    hPaths.isClosed.mem_of_tendsto hG (Eventually.of_forall fun n => (hF n).1)
  have hLen : LowerSemicontinuous (fun G : ℕ → C(I, Plane) => ∑' j, eVariationOn (G j) univ) :=
    lowerSemicontinuous_tsum fun j => lowerSemicontinuous_planarPathLength.comp (continuous_apply j)
  have hGLength : (∑' j, eVariationOn (G j) univ) ≤ V.variation univ :=
    (hLen.isClosed_preimage (V.variation univ)).mem_of_tendsto hG (Eventually.of_forall fun n => (hF n).2.1)
  refine ⟨hGPath, hGLength, ?_⟩
  intro ω hω
  obtain ⟨N, hN⟩ := exists_ranked_latticePath_closed_threshold basis R
  have hFj (n j : ℕ) := (hF n).1 j (mem_univ j)
  have hGj (j : ℕ) := hGPath j (mem_univ j)
  have hAct := tendsto_tsum_projectedPathOneFormEval_of_ranked (F := F) (G := G)
    (fun n j => (hFj n j).1) (fun n j hj => hN j hj (F n j) (hFj n j).1 (hFj n j).2.1)
    (fun j => (hGj j).1) (fun n j => (hFj n j).2.2) (fun j => (hGj j).2.2) (tendsto_pi_nhds.mp hG) ω hω
  simp_rw [fun n => (hF n).2.2 ω hω] at hAct
  exact tendsto_nhds_unique hAct tendsto_const_nhds

private theorem exists_rebasedPlanarPath {F : C(I, Plane)} {K R : ℝ≥0} (hF : LipschitzWith K F)
    (hL : eVariationOn F univ ≤ (R : ℝ≥0∞)) (hDisp : F 1 - F 0 ∈ lattice basis) :
    ∃ G : C(I, Plane), LipschitzWith K G ∧ G 1 - G 0 ∈ lattice basis ∧ range G ⊆ rankedTorusCarrier basis R ∧
      eVariationOn G univ = eVariationOn F univ ∧ ∀ ω : ContinuousOneForm basis,
        planePathOneFormEval G (fun p : Plane => ω (p : Torus basis)) =
          planePathOneFormEval F (fun p : Plane => ω (p : Torus basis)) := by
  obtain ⟨sec, _, hSec, hSecProj⟩ := exists_measurable_fundamentalDomain_section basis
  let x := sec (F 0 : Torus basis)
  let z := x - F 0
  have hz : z ∈ lattice basis := QuotientAddGroup.eq_iff_sub_mem.mp (hSecProj (F 0 : Torus basis))
  have hx : ‖x‖ ≤ latticeFundamentalRadius basis := by
    have h := ZSpan.norm_fract_le basis x
    rwa [ZSpan.fract_eq_self.mpr (hSec (F 0 : Torus basis))] at h
  let G : C(I, Plane) := ⟨fun t => F t + z, F.continuous.add continuous_const⟩
  have hG (t : I) : G t = F t + z := rfl
  have h0 : G 0 = x := by rw [hG]; dsimp [z]; abel
  have hGL : eVariationOn G univ = eVariationOn F univ := by
    simp only [eVariationOn, hG, edist_dist, dist_add_right]
  refine ⟨G, LipschitzWith.of_dist_le_mul (fun t u => by simpa only [hG, dist_add_right] using hF.dist_le_mul t u),
    ?_, ?_, hGL, ?_⟩
  · simpa only [hG, add_sub_add_right_eq_sub] using hDisp
  · rintro _ ⟨t, rfl⟩
    apply mem_closedBall.mpr
    have hd := (eVariationOn.edist_le G (mem_univ t) (mem_univ (0 : I))).trans (hGL.symm ▸ hL)
    have hd' := ENNReal.toReal_mono ENNReal.coe_ne_top hd
    rw [← dist_edist, h0, ENNReal.coe_toReal] at hd'
    exact (dist_triangle (G t) x 0).trans (by
      rw [dist_zero_right]
      exact (add_le_add hd' hx).trans_eq (add_comm _ _))
  · intro ω
    have hz0 : (z : Torus basis) = 0 := (QuotientAddGroup.eq_zero_iff (N := (lattice basis).toAddSubgroup) z).mpr hz
    simp only [planePathOneFormEval, planePathVelocity_eq_of_add_const hG, hG, QuotientAddGroup.mk_add, hz0, add_zero]

private theorem exists_rankedTorusRepresentation_of_paths {J : Type} [Countable J]
    (F : J → C(I, Plane)) {K : J → ℝ≥0} (hF : ∀ j, LipschitzWith (K j) (F j))
    (hDisp : ∀ j, F j 1 - F j 0 ∈ lattice basis) (V : VectorMeasure (Torus basis) Plane)
    {R : ℝ≥0} (hR : V.variation univ ≤ (R : ℝ≥0∞)) (hLen : (∑' j, eVariationOn (F j) univ) ≤ V.variation univ)
    (hEval : ∀ ω : ContinuousOneForm basis, ContDiff ℝ 1 (fun p : Plane => ω (p : Torus basis)) →
      (∑' j, planePathOneFormEval (F j) (fun p : Plane => ω (p : Torus basis))) = vectorMeasureOneFormEval V ω) :
    ∃ G ∈ rankedTorusRepresentations R V, squaredPlanarLoopLength G ≤ squaredPlanarLoopLength F := by
  have hBound (j : J) : eVariationOn (F j) univ ≤ (R : ℝ≥0∞) := (ENNReal.le_tsum j).trans (hLen.trans hR)
  choose P hP hPDisp hPSupp hPL hPA using fun j => exists_rebasedPlanarPath (hF j) (hBound j) (hDisp j)
  obtain ⟨G, hG, hGLength, hCost, hAction⟩ := exists_lengthRanked_planarPathFamily_of_length_bound
    ⟨0, zero_mem_rankedTorusCarrier basis R⟩ (lattice basis).zero_mem P hP hPDisp hPSupp
    (by simpa only [hPL] using hLen.trans hR)
  refine ⟨G, ⟨fun j _ => hG j, ?_, ?_⟩, ?_⟩
  · simpa only [hPL] using hGLength.trans (by simpa only [hPL] using hLen)
  · intro ω hω
    rw [hAction _ hω.continuous]
    simp_rw [hPA]
    exact hEval ω hω
  · simpa only [squaredPlanarLoopLength, hPL] using hCost

set_option maxHeartbeats 900000 in
private theorem rankedTorus_min_component_simple {R : ℝ≥0} (V : VectorMeasure (Torus basis) Plane)
    [IsFiniteMeasure V.variation] (hR : V.variation univ ≤ (R : ℝ≥0∞))
    {F : ℕ → C(I, Plane)} (hF : F ∈ rankedTorusRepresentations R V)
    (hMin : IsMinOn squaredPlanarLoopLength (rankedTorusRepresentations R V) F) (j : ℕ)
    (hLenPos : eVariationOn (F j) univ ≠ 0) {G : C(I, Plane)}
    (hG : LipschitzWith (eVariationOn (F j) univ).toNNReal G) (hDisp : G 1 - G 0 ∈ lattice basis)
    (hAct : ∀ ω : ContinuousOneForm basis,
      planePathOneFormEval G (fun p : Plane => ω (p : Torus basis)) =
        planePathOneFormEval (F j) (fun p : Plane => ω (p : Torus basis))) :
    InjOn (fun t : I => (G t : Torus basis)) {t : I | t.val < 1} := by
  let L := eVariationOn (F j) univ
  have hTotal := hF.2.1.trans_lt (measure_lt_top V.variation univ)
  have hL : L < ∞ := (ENNReal.le_tsum j).trans_lt hTotal
  have hK : ((L.toNNReal : ℝ≥0) : ℝ≥0∞) = L := ENNReal.coe_toNNReal hL.ne
  have hKPos : 0 < L.toNNReal := by
    apply pos_iff_ne_zero.mpr
    intro h
    exact hLenPos (by simpa only [h, ENNReal.coe_zero] using hK.symm)
  intro a ha b hb hab
  by_contra! hne
  obtain ⟨a', b', hb', hlt, hEq⟩ : ∃ a' b' : I, b'.val < 1 ∧ a' < b' ∧
      (G b' : Torus basis) = (G a' : Torus basis) := by
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · exact ⟨a, b, hb, hlt, hab.symm⟩
    · exact ⟨b, a, ha, hlt, hab⟩
  obtain ⟨P, Q, K₁, K₂, h₁, h₂, hKSum, hP, hQ, hPz, hQz, _, _, hSplit⟩ :=
    exists_split_planarPath_of_periods hKPos hG (lattice basis).toAddSubgroup hDisp hb' hlt
      (QuotientAddGroup.eq_iff_sub_mem.mp hEq)
  have hKSum' : (K₁ : ℝ≥0∞) + (K₂ : ℝ≥0∞) = L := by rw [← ENNReal.coe_add, hKSum, hK]
  obtain ⟨hYLength, hYCost, hYAction⟩ := splitPathFamily_length_cost_action F
    (fun i => (hF.1 i (mem_univ i)).1) hTotal j h₁ h₂ hP hQ hKSum'
  let Y := splitPathFamily F j P Q
  let K' : Fin 2 ⊕ {i : ℕ // i ≠ j} → ℝ≥0 :=
    Sum.elim (Fin.cases K₁ (fun _ => K₂)) (fun i => R / (i.val + 1 : ℝ≥0))
  have hY (i : Fin 2 ⊕ {i : ℕ // i ≠ j}) : LipschitzWith (K' i) (Y i) ∧ Y i 1 - Y i 0 ∈ lattice basis := by
    rcases i with i | i
    · fin_cases i
      · exact ⟨hP, hPz⟩
      · exact ⟨hQ, hQz⟩
    · exact ⟨(hF.1 i.val (mem_univ i.val)).1, (hF.1 i.val (mem_univ i.val)).2.1⟩
  have hYEval (ω : ContinuousOneForm basis) (hω : ContDiff ℝ 1 (fun p : Plane => ω (p : Torus basis))) :
      (∑' i, planePathOneFormEval (Y i) (fun p : Plane => ω (p : Torus basis))) = vectorMeasureOneFormEval V ω := by
    let ψ (p : Plane) := ω (p : Torus basis)
    have hB (p : Plane) : ‖ψ p‖ ≤ ‖ω‖ := ω.norm_coe_le_norm _
    have hz : ((G 1 - G 0 : Plane) : Torus basis) = 0 :=
      (QuotientAddGroup.eq_zero_iff (N := (lattice basis).toAddSubgroup) _).mpr hDisp
    have hp (p : Plane) : ψ (p + (G 1 - G 0)) = ψ p := by
      simp only [ψ, QuotientAddGroup.mk_add, hz, add_zero]
    have hEq := (hSplit ψ hω.continuous ⟨‖ω‖, hB⟩ hp).trans (hAct ω)
    exact (hYAction ψ hB hEq).trans (hF.2.2 ω hω)
  obtain ⟨Z, hZ, hZCost⟩ := exists_rankedTorusRepresentation_of_paths Y (fun i => (hY i).1)
    (fun i => (hY i).2) V hR (hYLength.trans hF.2.1) hYEval
  exact (hZCost.trans_lt hYCost).not_ge ((isMinOn_iff.mp hMin) Z hZ)

def projectedPlanarLoop {F : C(I, Plane)} (hF : F 1 - F 0 ∈ lattice basis) :
    Path (F 0 : Torus basis) (F 0 : Torus basis) where
  toFun t := (F t : Torus basis)
  continuous_toFun := QuotientAddGroup.continuous_mk.comp F.continuous
  source' := rfl
  target' := QuotientAddGroup.eq_iff_sub_mem.mpr hF

theorem lipschitzWith_projectedPlanarLoop {F : C(I, Plane)} (hDisp : F 1 - F 0 ∈ lattice basis)
    {K : ℝ≥0} (hF : LipschitzWith K F) : LipschitzWith K (projectedPlanarLoop hDisp) := by
  apply LipschitzWith.of_dist_le_mul
  intro s t
  apply le_trans _ (hF.dist_le_mul s t)
  change dist (F s : Torus basis) (F t : Torus basis) ≤ dist (F s) (F t)
  rw [dist_eq_norm, dist_eq_norm, ← QuotientAddGroup.mk_sub]
  exact QuotientAddGroup.norm_mk_le_norm

theorem projectedPlanePathMeasure_eq_loop {F : C(I, Plane)} (hDisp : F 1 - F 0 ∈ lattice basis) :
    projectedPlanePathMeasure (basis := basis) F = torusPathVectorMeasure (F 0) (projectedPlanarLoop hDisp) rfl := by
  let γ := projectedPlanarLoop hDisp
  have h : F = liftTorusPath basis (F 0) γ rfl :=
    (torusProjection_isAddQuotientCoveringMap basis).isCoveringMap.eq_liftPath_iff' (γ := γ) (e := F 0) γ.source |>.mpr
      ⟨rfl, rfl⟩
  rw [← map_planePathVectorMeasure_liftTorusPath (F 0) γ rfl, ← h]
  rfl

set_option maxHeartbeats 1250000 in
/-- A projected loop representation with additive mass admits a countable
representation by loops embedded modulo their endpoints with the same total length. -/
theorem exists_mass_additive_embeddedTorusLoopFamily {J : Type} [Countable J]
    (F : J → C(I, Plane)) {K : J → ℝ≥0} (hF : ∀ j, LipschitzWith (K j) (F j))
    (hDisp : ∀ j, F j 1 - F j 0 ∈ lattice basis)
    (V : VectorMeasure (Torus basis) Plane) [IsFiniteMeasure V.variation]
    (hLen : (∑' j, eVariationOn (F j) univ) = V.variation univ)
    (hRep : ∀ t : Set (Torus basis), HasSum (fun j => (projectedPlanePathMeasure (F j)) t) (V t)) :
    ∃ D : SupportedLoopFamily (univ : Set (Torus basis)), D.Represents V ∧ D.totalLength = V.variation.real univ ∧
      ∀ j, InjOn (D.loop j) {t : I | t.val < 1} := by
  let R := (V.variation univ).toNNReal
  have hR : V.variation univ ≤ R := (ENNReal.coe_toNNReal (measure_ne_top V.variation univ)).ge
  have hEval (ω : ContinuousOneForm basis) (hω : ContDiff ℝ 1 (fun p : Plane => ω (p : Torus basis))) :
      (∑' j, planePathOneFormEval (F j) (fun p : Plane => ω (p : Torus basis))) = vectorMeasureOneFormEval V ω := by
    let M (j : J) := projectedPlanePathMeasure (basis := basis) (F j)
    have hMass : (∑' j, (M j).variation univ) < ∞ :=
      (ENNReal.tsum_le_tsum fun j => variation_projectedPlanePathMeasure_univ_le (hF j)).trans_lt
        (hLen.trans_lt (measure_lt_top V.variation univ))
    have hPair := hasSum_vectorMeasureOneFormEval M V (fun j => (ENNReal.le_tsum j).trans_lt hMass)
      (ENNReal.summable_toReal hMass.ne) (fun t _ => hRep t) ω.continuous.measurable ω.norm_coe_le_norm
    simpa only [M, projectedPlanePathMeasure_eval (hF _)] using hPair.tsum_eq
  obtain ⟨G, hG, _⟩ := exists_rankedTorusRepresentation_of_paths F hF hDisp V hR hLen.le hEval
  obtain ⟨E, hE, hMin⟩ := LowerSemicontinuousOn.exists_isMinOn ⟨G, hG⟩
    (isCompact_rankedTorusRepresentations R V) (lowerSemicontinuous_squaredPlanarLoopLength.lowerSemicontinuousOn _)
  let B : Set ℕ := Function.support (fun j => eVariationOn (E j) univ)
  choose P hP hP0 hP1 _ hPA using fun j : B => exists_planarPath_arcLength (hE.1 j.val (mem_univ _)).1
  have hPDisp (j : B) : P j 1 - P j 0 ∈ lattice basis := by
    rw [hP0 j, hP1 j]
    exact (hE.1 j.val (mem_univ _)).2.1
  have hPLen : (∑' j : B, eVariationOn (P j) univ) ≤ V.variation univ := by
    refine (ENNReal.tsum_le_tsum fun j : B => (eVariationOn_planarPath_le (hP j)).trans ENNReal.coe_toNNReal_le_self).trans ?_
    rw [tsum_subtype_support]
    exact hE.2.1
  have hPEval (ω : ContinuousOneForm basis) (hω : ContDiff ℝ 1 (fun p : Plane => ω (p : Torus basis))) :
      (∑' j : B, planePathOneFormEval (P j) (fun p : Plane => ω (p : Torus basis))) = vectorMeasureOneFormEval V ω := by
    let ψ (p : Plane) := ω (p : Torus basis)
    change (∑' j : B, planePathOneFormEval (P j) ψ) = _
    simp_rw [fun j => hPA j ψ hω.continuous]
    rw [tsum_subtype_eq_of_support_subset (f := fun j => planePathOneFormEval (E j) ψ) (s := B)]
    · exact hE.2.2 ω hω
    · intro j hj
      by_contra hzero
      exact hj (planePathOneFormEval_eq_zero_of_eVariationOn_eq_zero (Function.notMem_support.mp hzero) ψ)
  obtain ⟨hPMass, hPSum⟩ := projectedPathFamily_represents_of_eval_eq P hP
    (hPLen.trans_lt (measure_lt_top V.variation univ)) V hPEval
  let γ (j : B) := projectedPlanarLoop (hPDisp j)
  have hγL (j : B) : eVariationOn (γ j) univ = eVariationOn (P j) univ := eVariationOn_projectedPath_eq basis _
  have hPSimple (j : B) : InjOn (γ j) {t : I | t.val < 1} :=
    rankedTorus_min_component_simple V hR hE hMin j.val j.property (hP j) (hPDisp j)
      (fun ω => hPA j _ (ω.continuous.comp QuotientAddGroup.continuous_mk))
  have hFin : (∑' j : B, eVariationOn (P j) univ) ≠ ∞ := (hPLen.trans_lt (measure_lt_top _ _)).ne
  let D : SupportedLoopFamily (univ : Set (Torus basis)) :=
    { Index := B
      countable := inferInstance
      base := fun j => (P j 0 : Torus basis)
      loop := γ
      lipschitzBound := fun j => (eVariationOn (E j.val) univ).toNNReal
      lipschitz := fun j => lipschitzWith_projectedPlanarLoop (hPDisp j) (hP j)
      simple := fun j => (hPSimple j).mono (fun _ ht => ht.2)
      supported := fun _ => subset_univ _
      summableLength := by
        change Summable (fun j : B => (eVariationOn (γ j) univ).toReal)
        simp only [hγL]
        exact ENNReal.summable_toReal hFin }
  refine ⟨D, ?_, ?_, hPSimple⟩
  · intro s _
    have he (j : B) : projectedPlanePathMeasure (P j) = D.loopMeasure j :=
      (projectedPlanePathMeasure_eq_loop (hPDisp j)).trans
        (torusPathVectorMeasure_eq_of_same_source (P j 0) (D.initialLift j) (γ j) rfl (D.initialLift_coe j))
    simpa only [he] using hPSum s
  · change (∑' j : B, (eVariationOn (γ j) univ).toReal) = (V.variation univ).toReal
    simp_rw [hγL]
    have hOneFin (j : B) : eVariationOn (P j) univ ≠ ∞ :=
      ((ENNReal.le_tsum j).trans_lt (lt_top_iff_ne_top.mpr hFin)).ne
    rw [← ENNReal.tsum_toReal_eq hOneFin, hPLen.antisymm hPMass]

/-- A projected loop representation with additive mass admits a countable
simple-loop representation with the same total length. -/
theorem exists_mass_additive_simpleTorusLoopFamily {J : Type} [Countable J]
    (F : J → C(I, Plane)) {K : J → ℝ≥0} (hF : ∀ j, LipschitzWith (K j) (F j))
    (hDisp : ∀ j, F j 1 - F j 0 ∈ lattice basis)
    (V : VectorMeasure (Torus basis) Plane) [IsFiniteMeasure V.variation]
    (hLen : (∑' j, eVariationOn (F j) univ) = V.variation univ)
    (hRep : ∀ t : Set (Torus basis), HasSum (fun j => (projectedPlanePathMeasure (F j)) t) (V t)) :
    ∃ D : SupportedLoopFamily (univ : Set (Torus basis)), D.Represents V ∧ D.totalLength = V.variation.real univ := by
  obtain ⟨D, hD, hDL, _⟩ := exists_mass_additive_embeddedTorusLoopFamily F hF hDisp V hLen hRep
  exact ⟨D, hD, hDL⟩

/-- A weak limit with matching total length has a mass-additive countable
simple-loop representation on the torus. -/
theorem exists_mass_additive_simpleTorusLoopFamily_of_weak {H : ℕ → Set (Torus basis)}
    (D : ∀ n, SupportedLoopFamily (H n)) {U : ℕ → VectorMeasure (Torus basis) Plane}
    (hD : ∀ n, (D n).Represents (U n)) (V : VectorMeasure (Torus basis) Plane) [IsFiniteMeasure V.variation]
    {R : ℝ≥0} (hR : ∀ n, (D n).totalLength ≤ (R : ℝ))
    (hLength : Tendsto (fun n => ENNReal.ofReal (D n).totalLength) atTop (𝓝 (V.variation univ)))
    (hWeak : ∀ ω : ContinuousOneForm basis, ContDiff ℝ 1 (fun p : Plane => ω (p : Torus basis)) →
      Tendsto (fun n => vectorMeasureOneFormEval (U n) ω) atTop (𝓝 (vectorMeasureOneFormEval V ω))) :
    ∃ E : SupportedLoopFamily (univ : Set (Torus basis)), E.Represents V ∧ E.totalLength = V.variation.real univ := by
  obtain ⟨G, hG, hL, _, hRep⟩ := exists_mass_additive_projectedPathFamily_of_weak_loopFamilies D hD V hR hLength hWeak
  exact exists_mass_additive_simpleTorusLoopFamily G (fun j => (hG j).1) (fun j => (hG j).2) V hL hRep

/-- In the loop model, a weak limit with the required lower mass bound
is a mass-additive simple-loop cycle with the eventual lattice label. -/
theorem exists_simpleLoopRepresentative_of_weak_mass_limit {H : ℕ → Set (Torus basis)}
    (D : ∀ n, SupportedLoopFamily (H n)) {U : ℕ → VectorMeasure (Torus basis) Plane}
    [∀ n, IsFiniteMeasure (U n).variation] (hD : ∀ n, (D n).Represents (U n))
    (hAdditive : ∀ n, (D n).totalLength = (U n).variation.real univ)
    (V : VectorMeasure (Torus basis) Plane) [IsFiniteMeasure V.variation]
    {R : ℝ≥0} (hR : ∀ n, (D n).totalLength ≤ (R : ℝ)) {m : ℝ}
    (hMass : Tendsto (fun n => (U n).variation.real univ) atTop (𝓝 m)) (hLower : m ≤ V.variation.real univ)
    (hWeak : ∀ ω : ContinuousOneForm basis, ContDiff ℝ 1 (fun p : Plane => ω (p : Torus basis)) →
      Tendsto (fun n => vectorMeasureOneFormEval (U n) ω) atTop (𝓝 (vectorMeasureOneFormEval V ω))) :
    ∃ E : SupportedLoopFamily (univ : Set (Torus basis)), E.Represents V ∧ E.totalLength = m ∧
      V.variation.real univ = m ∧ ∀ᶠ n in atTop, U n univ = V univ := by
  have hM : V.variation.real univ = m := le_antisymm
    (torusVectorMeasure_variation_le_of_weak_convergence U V (fun _ => le_rfl) hMass hWeak) hLower
  have hm : ENNReal.ofReal m = V.variation univ := by
    rw [← hM, Measure.real_def, ENNReal.ofReal_toReal (measure_ne_top _ _)]
  have hL : Tendsto (fun n => ENNReal.ofReal (D n).totalLength) atTop (𝓝 (V.variation univ)) := by
    simpa only [Function.comp_def, hAdditive, hm] using (ENNReal.continuous_ofReal.tendsto m).comp hMass
  obtain ⟨E, hE, hEL⟩ := exists_mass_additive_simpleTorusLoopFamily_of_weak D hD V hR hL hWeak
  exact ⟨E, hE, hEL.trans hM, hM, eventually_totalVector_eq_of_weak_loopFamilies D hD E hE hWeak⟩

end MinMax.FlatTorus
