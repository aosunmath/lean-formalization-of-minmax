import MinMax.FlatTorus.PlanarLoopCompactness
import MinMax.FlatTorus.PlanarBoundaryMeasure
import MinMax.VolumeSpectrum.SummableLengthRanking

/-!
# Length ranking for planar loop families

Parametrize the loops by arc length and index them by length rank. Zero
terms fill unused positions and preserve the series of boundary actions.
-/

namespace MinMax.FlatTorus

open Filter Function MeasureTheory Metric Set Topology unitInterval
open scoped ENNReal Interval NNReal

/-- A Lipschitz path on the unit interval has length at most its Lipschitz bound. -/
theorem eVariationOn_planarPath_le {F : C(I, Plane)} {K : ℝ≥0} (hF : LipschitzWith K F) :
    eVariationOn F univ ≤ (K : ℝ≥0∞) := by
  rw [← eVariationOn_pathExtension]
  simpa only [sub_zero, ENNReal.ofReal_one, mul_one] using
    eVariationOn_Icc_le_of_lipschitz (lipschitzWith_pathExtension hF) 0 1

/-- A zero-length planar path evaluates to zero on every one-form. -/
theorem planePathOneFormEval_eq_zero_of_eVariationOn_eq_zero {F : C(I, Plane)}
    (hF : eVariationOn F univ = 0) (ω : Plane → Plane →L[ℝ] ℝ) : planePathOneFormEval F ω = 0 := by
  have hConst (t : I) : F t = F 0 := edist_eq_zero.mp
    ((eVariationOn.eq_zero_iff (F : I → Plane)).mp hF t (mem_univ _) 0 (mem_univ _))
  have hV : planePathVelocity F = 0 := by
    funext t
    ext i
    have hFun : (fun u : ℝ => pathExtension F u i) = fun _ => F 0 i := by
      funext u
      exact congrArg (fun p : Plane => p i) (hConst (projIcc 0 1 zero_le_one u))
    change deriv (fun u : ℝ => pathExtension F u i) t = 0
    rw [hFun, deriv_const]
  simp [planePathOneFormEval, hV]

/-- Restricting a real-parametrized path to the unit interval preserves its one-form integral there. -/
theorem planePathOneFormEval_eq_integral_deriv_of_restrict {G : C(I, Plane)} {K : ℝ≥0}
    (hG : LipschitzWith K G) {g : ℝ → Plane} (hEq : ∀ t : I, G t = g t.val)
    (ω : Plane → Plane →L[ℝ] ℝ) :
    planePathOneFormEval G ω = ∫ t in (0 : ℝ)..1, ω (g t) (deriv g t) := by
  rw [planePathOneFormEval, intervalIntegral.integral_of_le zero_le_one, ← restrict_Ioo_eq_restrict_Ioc]
  apply integral_congr_ae
  have hd := (ae_hasDerivAt_planePathVelocity hG).filter_mono
    (ae_mono (Measure.restrict_le_self (s := Ioo (0 : ℝ) 1) (μ := volume)))
  filter_upwards [ae_restrict_mem measurableSet_Ioo, hd] with t ht hDt
  have hNear : pathExtension G =ᶠ[𝓝 t] g := by
    filter_upwards [isOpen_Ioo.eventually_mem ht] with r hr
    change G (projIcc (0 : ℝ) 1 zero_le_one r) = g r
    rw [projIcc_of_mem zero_le_one (Ioo_subset_Icc_self hr), hEq]
  change ω (pathExtension G t) (planePathVelocity G t) = ω (g t) (deriv g t)
  rw [hNear.eq_of_nhds, ← hNear.deriv_eq, hDt.deriv]

/-- Reparametrization by arc length gives a path on the unit interval with
the same image, endpoints and one-form evaluations. -/
theorem exists_planarPath_arcLength {F : C(I, Plane)} {K : ℝ≥0} (hF : LipschitzWith K F) :
    ∃ G : C(I, Plane), LipschitzWith (eVariationOn F univ).toNNReal G ∧
      G 0 = F 0 ∧ G 1 = F 1 ∧ range G = range F ∧
      ∀ ω : Plane → Plane →L[ℝ] ℝ, Continuous ω → planePathOneFormEval G ω = planePathOneFormEval F ω := by
  obtain ⟨g, hg, h0, h1, hRange, hEval⟩ := exists_planar_arcLength_parametrization_with_range
    (lipschitzWith_pathExtension hF) (ae_hasDerivAt_planePathVelocity hF)
  let G : C(I, Plane) := ⟨fun t => g t, hg.continuous.comp continuous_subtype_val⟩
  have hG : LipschitzWith (eVariationOn F univ).toNNReal G := by
    change LipschitzWith (eVariationOn F univ).toNNReal (fun t : I => g t.val)
    have he := hg.comp (LipschitzWith.subtype_val I)
    simpa only [mul_one, eVariationOn_pathExtension, ENNReal.toNNReal_toReal_eq, Function.comp_def] using he
  have hClamp (t : I) : projIcc (0 : ℝ) 1 zero_le_one t.val = t := projIcc_of_mem zero_le_one t.property
  have hEnd0 : G 0 = F 0 := by
    change g 0 = F 0
    exact h0.trans (congrArg F (hClamp (0 : I)))
  have hEnd1 : G 1 = F 1 := by
    change g 1 = F 1
    exact h1.trans (congrArg F (hClamp (1 : I)))
  have hImageG : range G = g '' Icc 0 1 := by
    ext p
    constructor
    · rintro ⟨t, rfl⟩
      exact ⟨t.val, t.property, rfl⟩
    · rintro ⟨t, ht, rfl⟩
      exact ⟨⟨t, ht⟩, rfl⟩
  have hImageF : pathExtension F '' Icc 0 1 = range F := by
    ext p
    constructor
    · rintro ⟨t, _, rfl⟩
      exact ⟨projIcc 0 1 zero_le_one t, rfl⟩
    · rintro ⟨t, rfl⟩
      exact ⟨t.val, t.property, congrArg F (hClamp t)⟩
  refine ⟨G, hG, hEnd0, hEnd1, hImageG.trans (hRange.trans hImageF), ?_⟩
  intro ω hω
  rw [planePathOneFormEval_eq_integral_deriv_of_restrict hG (fun _ => rfl), ← hEval ω hω,
    planePathOneFormEval, intervalIntegral.integral_of_le zero_le_one]
  rfl

set_option maxHeartbeats 650000 in
/-- A positive-length countable path family with allowed endpoint
displacements can be ranked without changing its boundary action or increasing its length. -/
theorem exists_lengthRanked_planarPathFamily_of_displacement {J : Type} [Countable J]
    {s D : Set Plane} (hs : s.Nonempty) (hD : 0 ∈ D)
    (F : J → C(I, Plane)) {K : J → ℝ≥0} (hF : ∀ j, LipschitzWith (K j) (F j))
    (hDisp : ∀ j, F j 1 - F j 0 ∈ D) (hSupport : ∀ j, range (F j) ⊆ s)
    (hPos : ∀ j, 0 < (eVariationOn (F j) univ).toReal)
    (hSum : Summable fun j => (eVariationOn (F j) univ).toReal) {R : ℝ≥0}
    (hR : ∑' j, (eVariationOn (F j) univ).toReal ≤ (R : ℝ)) :
    ∃ G : ℕ → C(I, Plane),
      (∀ j : ℕ, LipschitzWith (R / (j + 1 : ℝ≥0)) (G j) ∧ G j 1 - G j 0 ∈ D ∧ range (G j) ⊆ s) ∧
      (∑' j, eVariationOn (G j) univ) ≤ (∑' j, eVariationOn (F j) univ) ∧
      (∑' j, (eVariationOn (G j) univ)^2) ≤ (∑' j, (eVariationOn (F j) univ)^2) ∧
      ∀ ω : Plane → Plane →L[ℝ] ℝ, Continuous ω →
        (∑' j, planePathOneFormEval (G j) ω) = (∑' j, planePathOneFormEval (F j) ω) := by
  classical
  let L (j : J) := eVariationOn (F j) univ
  have hLFinite (j : J) : L j ≠ ∞ := ((eVariationOn_planarPath_le (hF j)).trans_lt ENNReal.coe_lt_top).ne
  choose H hLip h0 h1 hImage hEval using fun j => exists_planarPath_arcLength (hF j)
  obtain ⟨r, hr, hRank⟩ := exists_summable_length_rank (fun j => (L j).toReal) hPos hSum
  obtain ⟨p, hp⟩ := hs
  let C : C(I, Plane) := ⟨fun _ => p, continuous_const⟩
  let G := Function.extend r H (fun _ => C)
  have hRank' (j : J) : (L j).toNNReal ≤ R / (r j + 1 : ℝ≥0) := by
    change ((L j).toNNReal : ℝ) ≤ ((R / (r j + 1 : ℝ≥0)) : ℝ)
    rw [ENNReal.coe_toNNReal_eq_toReal, NNReal.coe_add, NNReal.coe_natCast, NNReal.coe_one]
    exact (hRank j).trans (div_le_div_of_nonneg_right hR (by positivity))
  have hC : eVariationOn C univ = 0 := (eVariationOn.eq_zero_iff (C : I → Plane)).mpr
    (by intro x _ y _; exact edist_self p)
  have hLe (j : ℕ) : eVariationOn (G j) univ ≤ Function.extend r L 0 j := by
    by_cases hj : j ∈ range r
    · obtain ⟨i, rfl⟩ := hj
      dsimp only [G]
      rw [hr.extend_apply, hr.extend_apply, ← ENNReal.coe_toNNReal (hLFinite i)]
      exact eVariationOn_planarPath_le (hLip i)
    · dsimp only [G]
      rw [Function.extend_apply' _ _ _ hj, Function.extend_apply' _ _ _ hj, hC, Pi.zero_apply]
  refine ⟨G, ?_, (ENNReal.tsum_le_tsum hLe).trans_eq (tsum_extend_zero hr L), ?_, ?_⟩
  · intro n
    by_cases hn : n ∈ range r
    · obtain ⟨j, rfl⟩ := hn
      dsimp only [G]
      rw [hr.extend_apply]
      refine ⟨(hLip j).weaken (hRank' j), ?_, (hImage j).symm ▸ hSupport j⟩
      rw [h0 j, h1 j]
      exact hDisp j
    · dsimp only [G]
      rw [Function.extend_apply' _ _ _ hn]
      refine ⟨LipschitzWith.const' p, ?_, ?_⟩
      · change p - p ∈ D
        rwa [sub_self]
      · rintro _ ⟨t, rfl⟩
        exact hp
  · have he (j : ℕ) : (Function.extend r L 0 j)^2 = Function.extend r (fun i => (L i)^2) 0 j := by
      by_cases hj : j ∈ range r
      · obtain ⟨i, rfl⟩ := hj
        rw [hr.extend_apply, hr.extend_apply]
      · rw [Function.extend_apply' _ _ _ hj, Function.extend_apply' _ _ _ hj, Pi.zero_apply, zero_pow (by decide)]
    refine (ENNReal.tsum_le_tsum (fun j => pow_le_pow_left₀ zero_le (hLe j) 2)).trans_eq ?_
    simp_rw [he]
    exact tsum_extend_zero hr _
  · intro ω hω
    have he : (fun j => planePathOneFormEval (G j) ω) = Function.extend r (fun i => planePathOneFormEval (F i) ω) 0 := by
      funext j
      by_cases hj : j ∈ range r
      · obtain ⟨i, rfl⟩ := hj
        dsimp only [G]
        rw [hr.extend_apply, hr.extend_apply, hEval i ω hω]
      · dsimp only [G]
        rw [Function.extend_apply' _ _ _ hj, Function.extend_apply' _ _ _ hj,
          planePathOneFormEval_eq_zero_of_eVariationOn_eq_zero hC, Pi.zero_apply]
    rw [he]
    exact tsum_extend_zero hr _

/-- A positive-length countable loop family can be put in length-ranked
form without changing its total boundary action or increasing its length. -/
theorem exists_lengthRanked_planarLoopFamily {J : Type} [Countable J] {s : Set Plane} (hs : s.Nonempty)
    (F : J → C(I, Plane)) {K : J → ℝ≥0} (hF : ∀ j, LipschitzWith (K j) (F j))
    (hClosed : ∀ j, F j 0 = F j 1) (hSupport : ∀ j, range (F j) ⊆ s)
    (hPos : ∀ j, 0 < (eVariationOn (F j) univ).toReal)
    (hSum : Summable fun j => (eVariationOn (F j) univ).toReal) {R : ℝ≥0}
    (hR : ∑' j, (eVariationOn (F j) univ).toReal ≤ (R : ℝ)) :
    ∃ G : ℕ → C(I, Plane),
      (∀ j : ℕ, LipschitzWith (R / (j + 1 : ℝ≥0)) (G j) ∧ G j 0 = G j 1 ∧ range (G j) ⊆ s) ∧
      (∑' j, eVariationOn (G j) univ) ≤ (∑' j, eVariationOn (F j) univ) ∧
      (∑' j, (eVariationOn (G j) univ)^2) ≤ (∑' j, (eVariationOn (F j) univ)^2) ∧
      ∀ ω : Plane → Plane →L[ℝ] ℝ, Continuous ω →
        (∑' j, planePathOneFormEval (G j) ω) = (∑' j, planePathOneFormEval (F j) ω) := by
  have he (x y : Plane) : y - x ∈ ({0} : Set Plane) ↔ x = y := by
    rw [mem_singleton_iff, sub_eq_zero, eq_comm]
  obtain ⟨G, hG, hL, hSq, hEval⟩ := exists_lengthRanked_planarPathFamily_of_displacement hs (mem_singleton (0 : Plane))
    F hF (fun j => (he _ _).mpr (hClosed j)) hSupport hPos hSum hR
  exact ⟨G, fun j => by simpa only [he] using hG j, hL, hSq, hEval⟩

/-- Length ranking up to an extended-real length bound, including families
with constant components. The constant components contribute zero action. -/
theorem exists_lengthRanked_planarPathFamily_of_length_bound {J : Type} [Countable J]
    {s D : Set Plane} (hs : s.Nonempty) (hD : 0 ∈ D)
    (F : J → C(I, Plane)) {K : J → ℝ≥0} (hF : ∀ j, LipschitzWith (K j) (F j))
    (hDisp : ∀ j, F j 1 - F j 0 ∈ D) (hSupport : ∀ j, range (F j) ⊆ s)
    {R : ℝ≥0} (hR : (∑' j, eVariationOn (F j) univ) ≤ (R : ℝ≥0∞)) :
    ∃ G : ℕ → C(I, Plane),
      (∀ j : ℕ, LipschitzWith (R / (j + 1 : ℝ≥0)) (G j) ∧ G j 1 - G j 0 ∈ D ∧ range (G j) ⊆ s) ∧
      (∑' j, eVariationOn (G j) univ) ≤ (∑' j, eVariationOn (F j) univ) ∧
      (∑' j, (eVariationOn (G j) univ)^2) ≤ (∑' j, (eVariationOn (F j) univ)^2) ∧
      ∀ ω : Plane → Plane →L[ℝ] ℝ, Continuous ω →
        (∑' j, planePathOneFormEval (G j) ω) = (∑' j, planePathOneFormEval (F j) ω) := by
  let L (j : J) := eVariationOn (F j) univ
  let S : Set J := Function.support L
  have hS : (∑' j : S, L j.val) = ∑' j, L j := tsum_subtype_support L
  have hS2 : (∑' j : S, (L j.val)^2) = ∑' j, (L j)^2 := by
    apply tsum_subtype_eq_of_support_subset (f := fun j => (L j)^2) (s := S)
    intro j hj
    by_contra hzero
    exact hj (by simp [Function.notMem_support.mp hzero])
  have hSEval (ω : Plane → Plane →L[ℝ] ℝ) :
      (∑' j : S, planePathOneFormEval (F j.val) ω) = ∑' j, planePathOneFormEval (F j) ω := by
    apply tsum_subtype_eq_of_support_subset (f := fun j => planePathOneFormEval (F j) ω) (s := S)
    intro j hj
    by_contra hzero
    exact hj (planePathOneFormEval_eq_zero_of_eVariationOn_eq_zero (Function.notMem_support.mp hzero) ω)
  have hTotal : (∑' j, L j) < ∞ := hR.trans_lt ENNReal.coe_lt_top
  have hFinite (j : S) : L j.val ≠ ∞ := ((ENNReal.le_tsum j.val).trans_lt hTotal).ne
  have hSFin : (∑' j : S, L j.val) ≠ ∞ := hS ▸ hTotal.ne
  have hPos (j : S) : 0 < (L j.val).toReal := ENNReal.toReal_pos j.property (hFinite j)
  have hSBound : (∑' j : S, (L j.val).toReal) ≤ (R : ℝ) := by
    rw [← ENNReal.tsum_toReal_eq hFinite, hS]
    exact ENNReal.toReal_mono ENNReal.coe_ne_top hR
  obtain ⟨G, hG, hLen, hSq, hAct⟩ := exists_lengthRanked_planarPathFamily_of_displacement hs hD
    (fun j : S => F j.val) (fun j => hF j.val) (fun j => hDisp j.val) (fun j => hSupport j.val)
    hPos (ENNReal.summable_toReal hSFin) hSBound
  rw [hS] at hLen
  rw [hS2] at hSq
  exact ⟨G, hG, hLen, hSq, fun ω hω => (hAct ω hω).trans (hSEval ω)⟩

/-- A summable family of Lipschitz paths determines its vector measure
through the sum of its evaluations on smooth compactly supported one-forms. -/
theorem planarLoopFamily_represents_of_eval_eq {J : Type*} [Countable J]
    (G : J → C(I, Plane)) {K : J → ℝ≥0} (hG : ∀ j, LipschitzWith (K j) (G j))
    (hLen : (∑' j, eVariationOn (G j) univ) < ∞) (V : VectorMeasure Plane Plane) [IsFiniteMeasure V.variation]
    (hEval : ∀ ω : Plane → Plane →L[ℝ] ℝ, ContDiff ℝ 1 ω → HasCompactSupport ω →
      (∑' j, planePathOneFormEval (G j) ω) = vectorMeasureOneFormEval V ω) :
    V.variation univ ≤ (∑' j, eVariationOn (G j) univ) ∧
      ∀ t : Set Plane, HasSum (fun j => planePathVectorMeasure (G j) t) (V t) := by
  let m (j : J) := planePathVectorMeasure (G j)
  have hm (j : J) : (m j).variation univ ≤ eVariationOn (G j) univ :=
    variation_planePathVectorMeasure_univ_le_length (hG j)
  have hMass : (∑' j, (m j).variation univ) < ∞ := (ENNReal.tsum_le_tsum hm).trans_lt hLen
  obtain ⟨M, hM, hMVar⟩ := exists_vectorMeasure_hasSum_of_variation_summable m hMass
  have hMassM : M.variation univ ≤ ∑' j, (m j).variation univ := by
    simpa only [Measure.sum_apply _ MeasurableSet.univ] using hMVar univ
  let : IsFiniteMeasure M.variation := ⟨hMassM.trans_lt hMass⟩
  have he : M = V := by
    apply planeVectorMeasure_ext_of_smooth_tests
    intro ω hω hωS
    obtain ⟨A, hA⟩ := hωS.exists_bound_of_continuous hω.continuous
    have hPair := hasSum_vectorMeasureOneFormEval m M
      (fun j => (ENNReal.le_tsum j).trans_lt hMass) (ENNReal.summable_toReal hMass.ne)
      (fun t _ => hM t) hω.continuous.measurable hA
    have hmAct (j : J) : vectorMeasureOneFormEval (m j) ω = planePathOneFormEval (G j) ω :=
      vectorMeasureOneFormEval_planePath (hG j) hω.continuous hA
    rw [← hPair.tsum_eq]
    simpa only [hmAct] using hEval ω hω hωS
  exact ⟨(he ▸ hMassM).trans (ENNReal.tsum_le_tsum hm), he ▸ hM⟩

set_option maxHeartbeats 800000 in
/-- A weak planar limit of closed loop families with converging mass
bounds is itself represented by closed Lipschitz loops with additive mass. -/
theorem exists_mass_additive_planarLoopFamily_of_weak_tendsto {s : Set Plane} (hs : IsCompact s) (hs₀ : s.Nonempty)
    {J : ℕ → Type} [∀ n, Countable (J n)] (F : ∀ n, J n → C(I, Plane))
    {K : ∀ n, J n → ℝ≥0} (hF : ∀ n j, LipschitzWith (K n j) (F n j))
    (hClosed : ∀ n j, F n j 0 = F n j 1) (hSupport : ∀ n j, range (F n j) ⊆ s)
    (hPos : ∀ n j, 0 < (eVariationOn (F n j) univ).toReal)
    (hSum : ∀ n, Summable fun j => (eVariationOn (F n j) univ).toReal) {R : ℝ≥0}
    (hR : ∀ n, ∑' j, (eVariationOn (F n j) univ).toReal ≤ (R : ℝ))
    (V : VectorMeasure Plane Plane) [IsFiniteMeasure V.variation]
    (hLength : Tendsto (fun n => ∑' j, eVariationOn (F n j) univ) atTop (𝓝 (V.variation univ)))
    (hWeak : ∀ ω : Plane → Plane →L[ℝ] ℝ, ContDiff ℝ 1 ω → HasCompactSupport ω →
      Tendsto (fun n => ∑' j, planePathOneFormEval (F n j) ω) atTop (𝓝 (vectorMeasureOneFormEval V ω))) :
    ∃ G : ℕ → C(I, Plane),
      (∀ j : ℕ, LipschitzWith (R / (j + 1 : ℝ≥0)) (G j) ∧ G j 0 = G j 1 ∧ range (G j) ⊆ s) ∧
      (∑' j, eVariationOn (G j) univ) = V.variation univ ∧
      ∀ t : Set Plane, HasSum (fun j => planePathVectorMeasure (G j) t) (V t) := by
  choose H hH hHLength _ hHEval using fun n => exists_lengthRanked_planarLoopFamily hs₀
    (F n) (hF n) (hClosed n) (hSupport n) (hPos n) (hSum n) (hR n)
  obtain ⟨G, k, hk, hG, _, hGLength, hGEval⟩ := exists_subseq_planarClosedLoopFamilies hs H hH hLength hHLength
  have hEval : ∀ ω : Plane → Plane →L[ℝ] ℝ, ContDiff ℝ 1 ω → HasCompactSupport ω →
      (∑' j, planePathOneFormEval (G j) ω) = vectorMeasureOneFormEval V ω := by
    intro ω hω hωS
    have hT := hGEval ω hω hωS
    simp_rw [hHEval (k _) ω hω.continuous] at hT
    exact tendsto_nhds_unique hT ((hWeak ω hω hωS).comp hk.tendsto_atTop)
  obtain ⟨hLen, hSum⟩ := planarLoopFamily_represents_of_eval_eq G (fun j => (hG j).1)
    (hGLength.trans_lt (measure_lt_top V.variation univ)) V hEval
  exact ⟨G, hG, le_antisymm hGLength hLen, hSum⟩

set_option maxHeartbeats 1250000 in
/-- Compactness of lifted canonical fillings preserves a mass-additive
closed-loop representation of the limiting planar boundary. -/
theorem exists_subseq_planarBoundary_with_closedLoops {basis : LatticeBasis} {H : ℕ → Set (Torus basis)}
    (D : ∀ n, SupportedLoopFamily (H n)) (U : ℕ → VectorMeasure (Torus basis) Plane)
    (hD : ∀ n, (D n).Represents (U n)) (hH : ∀ n, (μH[1] : Measure (Torus basis)) (H n) < ∞)
    (hI : ∀ n, ArcInessential (H n)) {B : ℝ≥0} (hB : ∀ n, (D n).totalLength ≤ (B : ℝ))
    (A : VectorMeasure (Torus basis) Plane) [IsFiniteMeasure A.variation]
    (hLim : Tendsto (fun n => (D n).totalLength) atTop (𝓝 (A.variation.real univ)))
    (hWeak : ∀ ω : ContinuousOneForm basis, ContDiff ℝ 1 (fun p : Plane => ω (p : Torus basis)) →
      Tendsto (fun n => vectorMeasureOneFormEval (U n) ω) atTop (𝓝 (vectorMeasureOneFormEval A ω))) :
    ∃ (v : Lp ℝ 1 (volume : Measure Plane)) (W : VectorMeasure Plane Plane)
      (G : ℕ → C(I, Plane)) (k : ℕ → ℕ),
      (∀ᵐ p ∂(volume : Measure Plane), ∃ l : ℤ, v p = l) ∧ HasPlanarDensityBoundary v W ∧
      W.map (fun p : Plane => (p : Torus basis)) = A ∧
      A.variation = W.variation.map (fun p : Plane => (p : Torus basis)) ∧
      StrictMono k ∧ Tendsto (fun n => (D (k n)).filling (hH (k n)) (hI (k n))) atTop
        (𝓝 (projectPlanarDensityL1 basis v)) ∧
      (∀ j : ℕ, LipschitzWith (B / (j + 1 : ℝ≥0)) (G j) ∧ G j 0 = G j 1 ∧
        range (G j) ⊆ closedBall (0 : Plane) (latticeFundamentalRadius basis + (B : ℝ))) ∧
      (∑' j, eVariationOn (G j) univ) = W.variation univ ∧
      ∀ t : Set Plane, HasSum (fun j => planePathVectorMeasure (G j) t) (W t) := by
  choose u V F huI huMass huVar huSupport huProj hV hVProj hVMass hF hVSum using fun n =>
    exists_planarLiftedFilling_and_loops_of_represents (hD n) (hH n) (hI n)
  let R := latticeFundamentalRadius basis + (B : ℝ)
  let M := (B : ℝ)^2 / (4 * Real.pi)
  have hR : 0 ≤ R := add_nonneg (latticeFundamentalRadius_nonneg basis) B.coe_nonneg
  have hNonneg (n : ℕ) : 0 ≤ (D n).totalLength := tsum_nonneg (D n).length_nonneg
  have ballSub (n : ℕ) : closedBall (0 : Plane) (latticeFundamentalRadius basis + (D n).totalLength) ⊆
      closedBall (0 : Plane) R := closedBall_subset_closedBall (add_le_add_right (hB n) _)
  have huR (n : ℕ) : ∀ᵐ p ∂(volume : Measure Plane), p ∉ closedBall (0 : Plane) R → u n p = 0 :=
    (huSupport n).mono fun _ hp hNot => hp (fun h => hNot (ballSub n h))
  have huM (n : ℕ) : ‖u n‖ ≤ M := (huMass n).trans (div_le_div_of_nonneg_right
    ((sq_le_sq₀ (hNonneg n) B.coe_nonneg).mpr (hB n)) (by positivity))
  have huB (n : ℕ) : PlanarVariationBound (u n) B := by
    intro ψ hψ hψS hψ₁ v
    exact (huVar n ψ hψ hψS hψ₁ v).trans (mul_le_mul_of_nonneg_right (hB n) (norm_nonneg _))
  have hM : 0 ≤ M := by dsimp [M]; positivity
  obtain ⟨v, hv, k, hk, hStrong⟩ := (isCompact_planarIntegralDensities R M B hM B.coe_nonneg).tendsto_subseq
    (x := u) (fun n => ⟨huM n, huB n, huR n, huI n⟩)
  let m (n : ℕ) := V (k n)
  let : ∀ n, IsFiniteMeasure (m n).variation := fun n => ⟨(hVMass (k n)).trans_lt ENNReal.ofReal_lt_top⟩
  have hReal (n : ℕ) : (m n).variation.real univ ≤ (D (k n)).totalLength := by
    simpa only [measureReal_def, ENNReal.toReal_ofReal (hNonneg (k n))] using
      ENNReal.toReal_mono ENNReal.ofReal_ne_top (hVMass (k n))
  have hWeak' (ω : ContinuousOneForm basis) (hω : ContDiff ℝ 1 (fun p : Plane => ω (p : Torus basis))) :
      Tendsto (fun n => vectorMeasureOneFormEval ((m n).map fun p : Plane => (p : Torus basis)) ω)
        atTop (𝓝 (vectorMeasureOneFormEval A ω)) := by
    simpa only [Function.comp_def, m, hVProj] using (hWeak ω hω).comp hk.tendsto_atTop
  obtain ⟨W, hWFin, hW, _, hWProj, hWVar⟩ := exists_planarBoundaryLift_of_tendsto (V := m) hStrong
    (fun n => huR (k n)) (fun n => hV (k n)) hReal (hLim.comp hk.tendsto_atTop) hWeak'
  let := hWFin
  have hMassEq : A.variation univ = W.variation univ := by
    rw [hWVar, Measure.map_apply (QuotientAddGroup.continuous_mk.measurable :
      Measurable (fun p : Plane => (p : Torus basis))) MeasurableSet.univ, preimage_univ]
  have hLenEq (n : ℕ) : (∑' j, eVariationOn (F n j) univ) = ENNReal.ofReal (D n).totalLength := by
    have he (j : (D n).Index) : eVariationOn (F n j) univ = ENNReal.ofReal ((D n).length j) := by
      rw [← (hF n j).2.2.2.1, ENNReal.ofReal_toReal
        ((eVariationOn_planarPath_le (hF n j).1).trans_lt ENNReal.coe_lt_top).ne]
    simp_rw [he]
    exact (ENNReal.ofReal_tsum_of_nonneg (D n).length_nonneg (D n).summableLength).symm
  have hLenLim : Tendsto (fun n => ∑' j, eVariationOn (F (k n) j) univ) atTop (𝓝 (W.variation univ)) := by
    simp_rw [hLenEq]
    rw [← hMassEq, ← ENNReal.ofReal_toReal (measure_ne_top A.variation univ), ← measureReal_def]
    exact ENNReal.continuous_ofReal.continuousAt.tendsto.comp (hLim.comp hk.tendsto_atTop)
  have hEvalLim (ω : Plane → Plane →L[ℝ] ℝ) (hω : ContDiff ℝ 1 ω) (hωS : HasCompactSupport ω) :
      Tendsto (fun n => ∑' j, planePathOneFormEval (F (k n) j) ω) atTop (𝓝 (vectorMeasureOneFormEval W ω)) := by
    obtain ⟨C, hC⟩ := hωS.exists_bound_of_continuous hω.continuous
    have he (n : ℕ) : (∑' j, planePathOneFormEval (F n j) ω) = vectorMeasureOneFormEval (V n) ω := by
      let q (j : (D n).Index) := planePathVectorMeasure (F n j)
      have hq (j : (D n).Index) : (q j).variation univ ≤ eVariationOn (F n j) univ :=
        variation_planePathVectorMeasure_univ_le_length (hF n j).1
      have hqSum : (∑' j, (q j).variation univ) < ∞ :=
        (ENNReal.tsum_le_tsum hq).trans_lt ((hLenEq n).trans_lt ENNReal.ofReal_lt_top)
      have hPair := hasSum_vectorMeasureOneFormEval q (V n) (fun j => (ENNReal.le_tsum j).trans_lt hqSum)
        (ENNReal.summable_toReal hqSum.ne) (fun t _ => hVSum n t) hω.continuous.measurable hC
      have hAct (j : (D n).Index) : vectorMeasureOneFormEval (q j) ω = planePathOneFormEval (F n j) ω :=
        vectorMeasureOneFormEval_planePath (hF n j).1 hω.continuous hC
      simpa only [hAct] using hPair.tsum_eq
    simp_rw [he]
    exact tendsto_planarDensityBoundary_eval hStrong (fun n => hV (k n)) hW hω hωS
  have hLsummable (n : ℕ) : Summable fun j => (eVariationOn (F (k n) j) univ).toReal := by
    simpa only [fun j => (hF (k n) j).2.2.2.1, SupportedLoopFamily.length] using (D (k n)).summableLength
  have hLBound (n : ℕ) : (∑' j, (eVariationOn (F (k n) j) univ).toReal) ≤ (B : ℝ) := by
    simpa only [fun j => (hF (k n) j).2.2.2.1, SupportedLoopFamily.totalLength] using (hB (k n))
  obtain ⟨G, hG, hGLen, hGSum⟩ := exists_mass_additive_planarLoopFamily_of_weak_tendsto (R := B)
    (isCompact_closedBall (0 : Plane) R) ⟨0, mem_closedBall_self hR⟩ (fun n => F (k n))
    (fun n j => (hF (k n) j).1) (fun n j => (hF (k n) j).2.1)
    (fun n j => ((hF (k n) j).2.2.1).trans (ballSub (k n)))
    (fun n j => ((hF (k n) j).2.2.2.1).symm ▸ (hF (k n) j).2.2.2.2)
    hLsummable hLBound W hLenLim hEvalLim
  refine ⟨v, W, G, k, hv.2.2.2, hW, hWProj, hWVar, hk, ?_, hG,
    hGLen, hGSum⟩
  simpa only [Function.comp_def, huProj] using
    ((projectPlanarDensityL1 basis).continuous.tendsto v).comp hStrong

end MinMax.FlatTorus
