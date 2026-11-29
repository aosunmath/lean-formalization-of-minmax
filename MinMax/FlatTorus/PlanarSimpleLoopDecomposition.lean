import MinMax.FlatTorus.PlanarLoopSplitting

/-!
# Simple-loop representations of planar boundaries

Among presentations of a fixed boundary with no excess total length,
minimize the sum of squared lengths. Splitting a non-simple component
preserves the boundary and strictly decreases that sum.
-/

namespace MinMax.FlatTorus

open Filter Function MeasureTheory Set Topology unitInterval
open scoped ENNReal NNReal

private def rankedPlanarLoops (s : Set Plane) (R : ℝ≥0) : Set (ℕ → C(I, Plane)) :=
  Set.pi univ fun j => {F | LipschitzWith (R / (j + 1 : ℝ≥0)) F ∧ F 0 = F 1 ∧ range F ⊆ s}

private def rankedPlanarRepresentations (s : Set Plane) (R : ℝ≥0) (V : VectorMeasure Plane Plane) :
    Set (ℕ → C(I, Plane)) :=
  {G | G ∈ rankedPlanarLoops s R ∧ (∑' j, eVariationOn (G j) univ) ≤ V.variation univ ∧
    ∀ ω : Plane → Plane →L[ℝ] ℝ, ContDiff ℝ 1 ω → HasCompactSupport ω →
      (∑' j, planePathOneFormEval (G j) ω) = vectorMeasureOneFormEval V ω}

private theorem isCompact_rankedPlanarRepresentations {s : Set Plane} (hs : IsCompact s) (R : ℝ≥0)
    (V : VectorMeasure Plane Plane) : IsCompact (rankedPlanarRepresentations s R V) := by
  have hPaths : IsCompact (rankedPlanarLoops s R) := isCompact_univ_pi
    fun j => isCompact_planarClosedLipschitzPaths hs (R / (j + 1 : ℝ≥0))
  apply hPaths.of_isClosed_subset _ (fun _ h => h.1)
  apply isSeqClosed_iff_isClosed.mp
  intro F G hF hG
  have hGPath : G ∈ rankedPlanarLoops s R :=
    hPaths.isClosed.mem_of_tendsto hG (Eventually.of_forall fun n => (hF n).1)
  have hLen : LowerSemicontinuous (fun G : ℕ → C(I, Plane) => ∑' j, eVariationOn (G j) univ) :=
    lowerSemicontinuous_tsum fun j => lowerSemicontinuous_planarPathLength.comp (continuous_apply j)
  have hGLength : (∑' j, eVariationOn (G j) univ) ≤ V.variation univ :=
    (hLen.isClosed_preimage (V.variation univ)).mem_of_tendsto hG (Eventually.of_forall fun n => (hF n).2.1)
  refine ⟨hGPath, hGLength, ?_⟩
  intro ω hω hωS
  have hFj (n j : ℕ) := (hF n).1 j (mem_univ j)
  have hGj (j : ℕ) := hGPath j (mem_univ j)
  have hAct := tendsto_tsum_planePathOneFormEval_of_ranked (F := F) (G := G)
    (fun n j => ⟨(hFj n j).1, (hFj n j).2.1⟩) (fun j => (hGj j).1) (tendsto_pi_nhds.mp hG) hω hωS
  simp_rw [fun n => (hF n).2.2 ω hω hωS] at hAct
  exact tendsto_nhds_unique hAct tendsto_const_nhds

/-- The sum of the squared lengths of the components. -/
noncomputable def squaredPlanarLoopLength {J : Type*} (G : J → C(I, Plane)) : ℝ≥0∞ :=
  ∑' j, (eVariationOn (G j) univ)^2

theorem lowerSemicontinuous_squaredPlanarLoopLength :
    LowerSemicontinuous (squaredPlanarLoopLength : (ℕ → C(I, Plane)) → ℝ≥0∞) := by
  apply lowerSemicontinuous_tsum
  intro j
  simp_rw [eVariationOn, ENNReal.iSup_pow_of_ne_zero (by decide : 2 ≠ 0)]
  apply lowerSemicontinuous_iSup
  intro p
  exact ((ENNReal.continuous_pow 2).comp (continuous_finsetSum _ fun _ _ =>
    ((continuous_eval_const _).comp (continuous_apply j)).edist
      ((continuous_eval_const _).comp (continuous_apply j)))).lowerSemicontinuous

/-- Replace one path by two paths, preserving the indices of the rest. -/
def splitPathFamily (F : ℕ → C(I, Plane)) (j : ℕ) (P Q : C(I, Plane)) :
    Fin 2 ⊕ {i : ℕ // i ≠ j} → C(I, Plane) :=
  Sum.elim (Fin.cases P (fun _ => Q)) (fun i => F i.val)

/-- Replacing one component by two preserves the sum of the actions and
strictly reduces the squared length cost if both new length bounds are positive. -/
theorem splitPathFamily_length_cost_action (F : ℕ → C(I, Plane)) {K : ℕ → ℝ≥0}
    (hF : ∀ i, LipschitzWith (K i) (F i)) (hTotal : (∑' i, eVariationOn (F i) univ) < ∞)
    (j : ℕ) {P Q : C(I, Plane)} {K₁ K₂ : ℝ≥0} (h₁ : 0 < K₁) (h₂ : 0 < K₂)
    (hP : LipschitzWith K₁ P) (hQ : LipschitzWith K₂ Q)
    (hKSum : (K₁ : ℝ≥0∞) + K₂ = eVariationOn (F j) univ) :
    let Y := splitPathFamily F j P Q
    (∑' i, eVariationOn (Y i) univ) ≤ (∑' i, eVariationOn (F i) univ) ∧
      squaredPlanarLoopLength Y < squaredPlanarLoopLength F ∧
      ∀ (ω : Plane → Plane →L[ℝ] ℝ) {A : ℝ}, (∀ p, ‖ω p‖ ≤ A) →
        planePathOneFormEval P ω + planePathOneFormEval Q ω = planePathOneFormEval (F j) ω →
        (∑' i, planePathOneFormEval (Y i) ω) = ∑' i, planePathOneFormEval (F i) ω := by
  classical
  let Y := splitPathFamily F j P Q
  let T : Set ℕ := {i | i ≠ j}
  let L (i : ℕ) := eVariationOn (F i) univ
  have hSplitSum {E : Type} [AddCommMonoid E] [TopologicalSpace E] [ContinuousAdd E] [T2Space E]
      (φ : C(I, Plane) → E) (hRest : Summable fun i : T => φ (F i.val)) :
      (∑' i, φ (Y i)) = (φ P + φ Q) + ∑' i : T, φ (F i.val) := by
    have hZero : Y (.inl 0) = P := rfl
    have hOne : Y (.inl 1) = Q := rfl
    have hPair : HasSum (fun i : Fin 2 => φ (Y (.inl i))) (φ P + φ Q) := by
      simpa only [Fin.sum_univ_two, hZero, hOne] using (hasSum_fintype (fun i : Fin 2 => φ (Y (.inl i))))
    exact (hPair.sum (f := fun i => φ (Y i)) hRest.hasSum).tsum_eq
  have hInd {E : Type} [Zero E] (φ : ℕ → E) : T.indicator φ = fun i => if i = j then 0 else φ i := by
    funext i
    by_cases hi : i = j <;> simp [T, hi]
  have hRestENN (φ : C(I, Plane) → ℝ≥0∞) :
      φ (F j) + (∑' i : T, φ (F i.val)) = ∑' i, φ (F i) := by
    conv_rhs => rw [ENNReal.tsum_eq_add_tsum_ite j]
    rw [tsum_subtype T (fun i => φ (F i)), hInd]
    congr 1
    apply tsum_congr
    intro i
    by_cases hi : i = j <;> simp [hi]
  have hPBound := eVariationOn_planarPath_le hP
  have hQBound := eVariationOn_planarPath_le hQ
  refine ⟨?_, ?_, ?_⟩
  · show (∑' i, eVariationOn (Y i) univ) ≤ _
    rw [hSplitSum (fun F => eVariationOn F univ) ENNReal.summable]
    calc
      _ ≤ ((K₁ : ℝ≥0∞) + K₂) + ∑' i : T, L i.val := add_le_add (add_le_add hPBound hQBound) le_rfl
      _ = _ := by rw [hKSum]; exact hRestENN (fun F => eVariationOn F univ)
  · show squaredPlanarLoopLength Y < squaredPlanarLoopLength F
    have hSqFinite : (∑' i : T, (L i.val)^2) ≠ ∞ := by
      have hRest : (∑' i : T, L i.val) < ∞ :=
        (ENNReal.tsum_comp_le_tsum_of_injective Subtype.val_injective L).trans_lt hTotal
      refine ne_of_lt ((ENNReal.tsum_le_tsum (g := fun i : T => (∑' l, L l) * L i.val) fun i => ?_).trans_lt ?_)
      · rw [pow_two]
        gcongr
        exact ENNReal.le_tsum i.val
      · rw [ENNReal.tsum_mul_left]
        exact ENNReal.mul_lt_top hTotal hRest
    have hSqStrict : (K₁ : ℝ≥0∞)^2 + (K₂ : ℝ≥0∞)^2 < (L j)^2 := by
      have he : K₁^2 + K₂^2 < (K₁ + K₂)^2 := by
        change ((K₁ ^ 2 + K₂ ^ 2 : ℝ≥0) : ℝ) < (((K₁ + K₂) ^ 2 : ℝ≥0) : ℝ)
        push_cast
        nlinarith only [show 0 < (K₁ : ℝ) * K₂ from mul_pos h₁ h₂]
      change (K₁ : ℝ≥0∞)^2 + (K₂ : ℝ≥0∞)^2 < (eVariationOn (F j) univ)^2
      rw [← hKSum]
      exact_mod_cast he
    unfold squaredPlanarLoopLength
    rw [hSplitSum (fun F => (eVariationOn F univ)^2) ENNReal.summable]
    calc
      _ ≤ ((K₁ : ℝ≥0∞)^2 + (K₂ : ℝ≥0∞)^2) + ∑' i : T, (L i.val)^2 :=
        add_le_add (add_le_add (pow_le_pow_left₀ zero_le hPBound 2) (pow_le_pow_left₀ zero_le hQBound 2)) le_rfl
      _ < (L j)^2 + ∑' i : T, (L i.val)^2 := (ENNReal.add_lt_add_iff_right hSqFinite).2 hSqStrict
      _ = _ := hRestENN (fun F => (eVariationOn F univ)^2)
  · intro ω A hA hAct
    let φ (P : C(I, Plane)) := planePathOneFormEval P ω
    have hASum : Summable (fun i => φ (F i)) := by
      apply Summable.of_norm_bounded ((ENNReal.summable_toReal hTotal.ne).mul_left A)
      intro i
      exact abs_planePathOneFormEval_le_length (hF i) hA
    have hRestAct : φ (F j) + (∑' i : T, φ (F i.val)) = ∑' i, φ (F i) := by
      conv_rhs => rw [hASum.tsum_eq_add_tsum_ite j]
      rw [tsum_subtype T (fun i => φ (F i)), hInd]
    change (∑' i, φ (Y i)) = _
    rw [hSplitSum φ (hASum.comp_injective Subtype.val_injective)]
    change (planePathOneFormEval P ω + planePathOneFormEval Q ω) + _ = _
    rw [hAct]
    exact hRestAct

private theorem exists_min_rankedPlanarRepresentation {s : Set Plane} (hs : IsCompact s) {R : ℝ≥0}
    {V : VectorMeasure Plane Plane} (h : (rankedPlanarRepresentations s R V).Nonempty) :
    ∃ G ∈ rankedPlanarRepresentations s R V, IsMinOn squaredPlanarLoopLength (rankedPlanarRepresentations s R V) G :=
  LowerSemicontinuousOn.exists_isMinOn h (isCompact_rankedPlanarRepresentations hs R V)
    (lowerSemicontinuous_squaredPlanarLoopLength.lowerSemicontinuousOn _)

set_option maxHeartbeats 600000 in
private theorem exists_rankedPlanarRepresentation_of_loops {J : Type} [Countable J] {s : Set Plane} (hs : s.Nonempty)
    (F : J → C(I, Plane)) {K : J → ℝ≥0} (hF : ∀ j, LipschitzWith (K j) (F j))
    (hClosed : ∀ j, F j 0 = F j 1) (hSupport : ∀ j, range (F j) ⊆ s)
    (V : VectorMeasure Plane Plane) {R : ℝ≥0} (hR : V.variation univ ≤ R)
    (hLength : (∑' j, eVariationOn (F j) univ) ≤ V.variation univ)
    (hEval : ∀ ω : Plane → Plane →L[ℝ] ℝ, ContDiff ℝ 1 ω → HasCompactSupport ω →
      (∑' j, planePathOneFormEval (F j) ω) = vectorMeasureOneFormEval V ω) :
    ∃ G ∈ rankedPlanarRepresentations s R V, squaredPlanarLoopLength G ≤ squaredPlanarLoopLength F := by
  have he (x y : Plane) : y - x ∈ ({0} : Set Plane) ↔ x = y := by
    rw [mem_singleton_iff, sub_eq_zero, eq_comm]
  obtain ⟨G, hG, hLen, hSq, hAct⟩ := exists_lengthRanked_planarPathFamily_of_length_bound hs
    (mem_singleton (0 : Plane)) F hF (fun j => (he _ _).mpr (hClosed j)) hSupport (hLength.trans hR)
  exact ⟨G, ⟨fun j _ => by simpa only [mem_ofPred_eq, he] using hG j, hLen.trans hLength, fun ω hω hωS =>
    (hAct ω hω.continuous).trans (hEval ω hω hωS)⟩, hSq⟩

set_option maxHeartbeats 1300000 in
private theorem rankedPlanar_min_component_simple {s : Set Plane} (hs : s.Nonempty) {R : ℝ≥0}
    (V : VectorMeasure Plane Plane) [IsFiniteMeasure V.variation] (hR : V.variation univ ≤ R)
    {F : ℕ → C(I, Plane)} (hF : F ∈ rankedPlanarRepresentations s R V)
    (hMin : IsMinOn squaredPlanarLoopLength (rankedPlanarRepresentations s R V) F) (j : ℕ)
    (hLenPos : eVariationOn (F j) univ ≠ 0) {G : C(I, Plane)}
    (hG : LipschitzWith (eVariationOn (F j) univ).toNNReal G) (hClosed : G 0 = G 1)
    (hRange : range G ⊆ range (F j))
    (hAct : ∀ ω : Plane → Plane →L[ℝ] ℝ, Continuous ω → planePathOneFormEval G ω = planePathOneFormEval (F j) ω) :
    InjOn G {t : I | t.val < 1} := by
  classical
  let L (i : ℕ) := eVariationOn (F i) univ
  have hFinite (i : ℕ) : L i < ∞ := ((ENNReal.le_tsum i).trans hF.2.1).trans_lt (measure_lt_top V.variation univ)
  have hTotal : (∑' i, L i) < ∞ := hF.2.1.trans_lt (measure_lt_top V.variation univ)
  let K := (L j).toNNReal
  have hK : (K : ℝ≥0∞) = L j := ENNReal.coe_toNNReal (hFinite j).ne
  have hKPos : 0 < K := by
    apply pos_iff_ne_zero.mpr
    intro h
    exact hLenPos (by simpa only [h, ENNReal.coe_zero] using hK.symm)
  intro a ha b hb hab
  by_contra! hne
  obtain ⟨a', b', hb', hlt, hEq⟩ : ∃ a' b' : I, b'.val < 1 ∧ a' < b' ∧ G a' = G b' := by
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · exact ⟨a, b, hb, hlt, hab⟩
    · exact ⟨b, a, ha, hlt, hab.symm⟩
  obtain ⟨P, Q, K₁, K₂, h₁, h₂, hKSum, hP, hQ, hPc, hQc, hPr, hQr, hSplitAct⟩ :=
    exists_split_planarClosedLoop hKPos hG hClosed hb' hlt hEq
  have hKSum' : (K₁ : ℝ≥0∞) + (K₂ : ℝ≥0∞) = L j := by rw [← ENNReal.coe_add, hKSum, hK]
  obtain ⟨hYLength, hYStrict, hYAction⟩ := splitPathFamily_length_cost_action F
    (fun i => (hF.1 i (mem_univ i)).1) hTotal j h₁ h₂ hP hQ hKSum'
  let Y := splitPathFamily F j P Q
  let K' : Fin 2 ⊕ {i : ℕ // i ≠ j} → ℝ≥0 :=
    Sum.elim (Fin.cases K₁ (fun _ => K₂)) (fun i => R / (i.val + 1 : ℝ≥0))
  have hY (i : Fin 2 ⊕ {i : ℕ // i ≠ j}) : LipschitzWith (K' i) (Y i) ∧ Y i 0 = Y i 1 ∧ range (Y i) ⊆ s := by
    rcases i with i | i
    · fin_cases i
      · exact ⟨hP, hPc, hPr.trans (hRange.trans (hF.1 j (mem_univ j)).2.2)⟩
      · exact ⟨hQ, hQc, hQr.trans (hRange.trans (hF.1 j (mem_univ j)).2.2)⟩
    · exact hF.1 i.val (mem_univ i.val)
  have hYAct (ω : Plane → Plane →L[ℝ] ℝ) (hω : ContDiff ℝ 1 ω) (hωS : HasCompactSupport ω) :
      (∑' i, planePathOneFormEval (Y i) ω) = vectorMeasureOneFormEval V ω := by
    obtain ⟨A, hA⟩ := hωS.exists_bound_of_continuous hω.continuous
    have he := (hSplitAct ω hω.continuous ⟨A, hA⟩).trans (hAct ω hω.continuous)
    exact (hYAction ω hA he).trans (hF.2.2 ω hω hωS)
  obtain ⟨Z, hZ, hZSq⟩ := exists_rankedPlanarRepresentation_of_loops hs Y (fun i => (hY i).1)
    (fun i => (hY i).2.1) (fun i => (hY i).2.2) V hR (hYLength.trans hF.2.1) hYAct
  exact (hZSq.trans_lt hYStrict).not_ge ((isMinOn_iff.mp hMin) Z hZ)

set_option maxHeartbeats 850000 in
/-- A mass-additive countable closed-loop representation on a compact
planar carrier has a mass-additive representation by loops embedded modulo their endpoints. -/
theorem exists_mass_additive_embeddedPlanarLoopFamily {s : Set Plane} (hs : IsCompact s) (hs₀ : s.Nonempty)
    {J : Type} [Countable J] (F : J → C(I, Plane)) {K : J → ℝ≥0}
    (hF : ∀ j, LipschitzWith (K j) (F j)) (hc : ∀ j, F j 0 = F j 1) (hSupport : ∀ j, range (F j) ⊆ s)
    (V : VectorMeasure Plane Plane) [IsFiniteMeasure V.variation]
    (hLen : (∑' j, eVariationOn (F j) univ) = V.variation univ)
    (hRep : ∀ t : Set Plane, HasSum (fun j => planePathVectorMeasure (F j) t) (V t)) :
    ∃ (J' : Type) (_ : Countable J') (G : J' → C(I, Plane)) (K' : J' → ℝ≥0),
      (∀ j, LipschitzWith (K' j) (G j) ∧ G j 0 = G j 1 ∧ range (G j) ⊆ s ∧
        InjOn (G j) {t : I | t.val < 1}) ∧
      (∑' j, eVariationOn (G j) univ) = V.variation univ ∧
      ∀ t : Set Plane, HasSum (fun j => planePathVectorMeasure (G j) t) (V t) := by
  let R := (V.variation univ).toNNReal
  have hR : V.variation univ ≤ R := (ENNReal.coe_toNNReal (measure_ne_top V.variation univ)).ge
  have hEval : ∀ ω : Plane → Plane →L[ℝ] ℝ, ContDiff ℝ 1 ω → HasCompactSupport ω →
      (∑' j, planePathOneFormEval (F j) ω) = vectorMeasureOneFormEval V ω := by
    intro ω hω hωS
    obtain ⟨A, hA⟩ := hωS.exists_bound_of_continuous hω.continuous
    let q (j : J) := planePathVectorMeasure (F j)
    have hqSum : (∑' j, (q j).variation univ) < ∞ :=
      (ENNReal.tsum_le_tsum fun j => variation_planePathVectorMeasure_univ_le_length (hF j)).trans_lt
        (hLen.trans_lt (measure_lt_top V.variation univ))
    have hPair := hasSum_vectorMeasureOneFormEval q V (fun j => (ENNReal.le_tsum j).trans_lt hqSum)
      (ENNReal.summable_toReal hqSum.ne) (fun t _ => hRep t) hω.continuous.measurable hA
    have hPairEq (j : J) : vectorMeasureOneFormEval (q j) ω = planePathOneFormEval (F j) ω :=
      vectorMeasureOneFormEval_planePath (hF j) hω.continuous hA
    simpa only [hPairEq] using hPair.tsum_eq
  obtain ⟨G, hG, _⟩ := exists_rankedPlanarRepresentation_of_loops hs₀ F hF hc hSupport V hR hLen.le hEval
  obtain ⟨D, hD, hMin⟩ := exists_min_rankedPlanarRepresentation hs ⟨G, hG⟩
  let B : Set ℕ := Function.support (fun j => eVariationOn (D j) univ)
  choose P hP hP0 hP1 hPr hPA using fun j : B => exists_planarPath_arcLength (hD.1 j.val (mem_univ _)).1
  let K' (j : B) := (eVariationOn (D j.val) univ).toNNReal
  have hPClosed (j : B) : P j 0 = P j 1 := (hP0 j).trans ((hD.1 j.val (mem_univ _)).2.1.trans (hP1 j).symm)
  have hPLen : (∑' j : B, eVariationOn (P j) univ) ≤ V.variation univ := by
    refine (ENNReal.tsum_le_tsum fun j : B => (eVariationOn_planarPath_le (hP j)).trans ENNReal.coe_toNNReal_le_self).trans ?_
    rw [tsum_subtype_support]
    exact hD.2.1
  have hPEval : ∀ ω : Plane → Plane →L[ℝ] ℝ, ContDiff ℝ 1 ω → HasCompactSupport ω →
      (∑' j : B, planePathOneFormEval (P j) ω) = vectorMeasureOneFormEval V ω := by
    intro ω hω hωS
    simp_rw [fun j => hPA j ω hω.continuous]
    rw [tsum_subtype_eq_of_support_subset (f := fun j => planePathOneFormEval (D j) ω) (s := B)]
    · exact hD.2.2 ω hω hωS
    · intro j hj
      by_contra hzero
      exact hj (planePathOneFormEval_eq_zero_of_eVariationOn_eq_zero (Function.notMem_support.mp hzero) ω)
  obtain ⟨hMass, hSum⟩ := planarLoopFamily_represents_of_eval_eq P hP
    (hPLen.trans_lt (measure_lt_top V.variation univ)) V hPEval
  refine ⟨B, inferInstance, P, K', ?_, hPLen.antisymm hMass, hSum⟩
  intro j
  refine ⟨hP j, hPClosed j, (hPr j).symm ▸ (hD.1 j.val (mem_univ _)).2.2, ?_⟩
  exact rankedPlanar_min_component_simple hs₀ V hR hD hMin j.val j.property (hP j) (hPClosed j) (hPr j).subset (hPA j)

/-- A mass-additive countable closed-loop representation on a compact
planar carrier has a mass-additive simple-loop representation. -/
theorem exists_mass_additive_simplePlanarLoopFamily {s : Set Plane} (hs : IsCompact s) (hs₀ : s.Nonempty)
    {J : Type} [Countable J] (F : J → C(I, Plane)) {K : J → ℝ≥0}
    (hF : ∀ j, LipschitzWith (K j) (F j)) (hc : ∀ j, F j 0 = F j 1) (hSupport : ∀ j, range (F j) ⊆ s)
    (V : VectorMeasure Plane Plane) [IsFiniteMeasure V.variation]
    (hLen : (∑' j, eVariationOn (F j) univ) = V.variation univ)
    (hRep : ∀ t : Set Plane, HasSum (fun j => planePathVectorMeasure (F j) t) (V t)) :
    ∃ (J' : Type) (_ : Countable J') (G : J' → C(I, Plane)) (K' : J' → ℝ≥0),
      (∀ j, LipschitzWith (K' j) (G j) ∧ G j 0 = G j 1 ∧ range (G j) ⊆ s ∧
        InjOn (G j) {t : I | 0 < t.val ∧ t.val < 1}) ∧
      (∑' j, eVariationOn (G j) univ) = V.variation univ ∧
      ∀ t : Set Plane, HasSum (fun j => planePathVectorMeasure (G j) t) (V t) := by
  obtain ⟨J', hJ', G, K', hG, hMass, hSum⟩ :=
    exists_mass_additive_embeddedPlanarLoopFamily hs hs₀ F hF hc hSupport V hLen hRep
  exact ⟨J', hJ', G, K', fun j => ⟨(hG j).1, (hG j).2.1, (hG j).2.2.1,
    (hG j).2.2.2.mono (fun _ ht => ht.2)⟩, hMass, hSum⟩

/-- A simple-loop representation with additive total mass has additive
variation on all Borel sets. -/
theorem variation_eq_sum_of_simplePlanarLoopRepresentation {J : Type} [Countable J]
    (F : J → C(I, Plane)) {K : J → ℝ≥0} (hF : ∀ j, LipschitzWith (K j) (F j))
    (hSimple : ∀ j, InjOn (F j) {t : I | 0 < t.val ∧ t.val < 1})
    (V : VectorMeasure Plane Plane) [IsFiniteMeasure V.variation]
    (hLen : (∑' j, eVariationOn (F j) univ) = V.variation univ)
    (hRep : ∀ t : Set Plane, HasSum (fun j => planePathVectorMeasure (F j) t) (V t)) :
    V.variation = Measure.sum (fun j => (planePathVectorMeasure (F j)).variation) := by
  apply Measure.eq_of_le_of_measure_univ_eq
    (variation_le_sum_of_vectorMeasure_hasSum (fun j => planePathVectorMeasure (F j)) V (fun t _ => hRep t))
  rw [Measure.sum_apply _ MeasurableSet.univ]
  simp_rw [fun j => variation_planePathVectorMeasure_univ_eq_length_of_injOn (hF j) (hSimple j)]
  exact hLen.symm

end MinMax.FlatTorus
