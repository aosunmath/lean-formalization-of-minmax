import MinMax.FlatTorus.AffineInvariantBoundary
import MinMax.FlatTorus.TorusIndicatorLoopDecomposition
import MinMax.FlatTorus.TorusFixedPoints
import Mathlib.Analysis.Calculus.Deriv.Inverse
import Mathlib.Topology.Order.LeftRightNhds

/-!
# Boundary mass on the singular sets of an affine action

The velocity of a loop is fixed by the linear part at almost every parameter
where the image point is fixed. Reflection equivariance then forces the
boundary measure of an invariant filling to vanish on each mirror.
-/

namespace MinMax.FlatTorus.AffineTorusAction

open Filter MeasureTheory Set Topology unitInterval
open scoped ENNReal NNReal

variable {G : Type*} [Group G] {basis : LatticeBasis} (A : AffineTorusAction G basis)

private theorem ae_linear_fix_planePathVelocity_on_fixed (g : G) (t₀ : Plane)
    (ht₀ : (t₀ : Torus basis) = A.translation g) {a b : Torus basis} (x : Plane)
    (γ : Path a b) (hx : (x : Torus basis) = a) {K : ℝ≥0} (hγ : LipschitzWith K γ) :
    let F := liftTorusPath basis x γ hx
    ∀ᵐ t ∂(volume : Measure ℝ), A.smulHomeomorph g (γ.extend t) = γ.extend t →
      A.linear g (planePathVelocity F t) = planePathVelocity F t := by
  intro F
  let L := A.linear g
  let d (t : ℝ) := L (pathExtension F t) + t₀ - pathExtension F t
  let D := {t | d t ∈ lattice basis}
  let isolated := {t ∈ D | 𝓝[D ∩ Ioi t] t = ⊥}
  have hI : isolated.Countable := countable_setOfPred_isolated_right_within
  have hF : LipschitzWith K F := lipschitzWith_liftTorusPath basis x γ hx hγ
  have hAvoid : ∀ᵐ t ∂(volume : Measure ℝ), t ∉ isolated := hI.ae_notMem volume
  filter_upwards [ae_hasDerivAt_planePathVelocity hF, hAvoid] with t hDeriv ht
  intro hFix
  have hD : t ∈ D := by
    have he : (pathExtension F t : Torus basis) = γ.extend t :=
      congrFun (liftTorusPath_lifts basis x γ hx) (projIcc 0 1 zero_le_one t)
    rw [← he] at hFix
    rw [A.smul_homeomorph_lift g t₀ ht₀] at hFix
    exact QuotientAddGroup.eq_iff_sub_mem.mp hFix
  have hAccum : 𝓝[D ∩ Ioi t] t ≠ ⊥ := fun h => ht ⟨hD, h⟩
  have hFreq : ∃ᶠ u in 𝓝[>] t, u ∈ D := by
    apply frequently_iff_neBot.mpr
    rw [nhdsWithin, inf_assoc, inf_principal, inter_comm, ← nhdsWithin]
    exact ⟨hAccum⟩
  have hFreq' : ∃ᶠ u in 𝓝[≠] t, d u ∈ lattice basis :=
    hFreq.filter_mono (nhdsWithin_mono t (fun _ hy => ne_of_gt hy))
  have hLattice : IsDiscrete (lattice basis : Set Plane) := by
    let : DiscreteTopology (lattice basis : Set Plane) :=
      inferInstanceAs (DiscreteTopology (lattice basis).toAddSubgroup)
    exact DiscreteTopology.isDiscrete
  have hdLat : d t ∈ (lattice basis : Set Plane) := hD
  obtain ⟨r, hr, hrD⟩ := Metric.exists_ball_inter_eq_singleton_of_mem_discrete hLattice hdLat
  have hDiscrete : ¬ AccPt (d t) (𝓟 (lattice basis : Set Plane)) := by
    rw [accPt_iff_nhds]
    intro h
    obtain ⟨y, hy, hne⟩ := h (Metric.ball (d t) r) (Metric.ball_mem_nhds _ hr)
    rw [hrD, mem_singleton_iff] at hy
    exact hne hy
  have hd : HasDerivAt d (L (planePathVelocity F t) - planePathVelocity F t) t :=
    (((L.toContinuousLinearEquiv.toContinuousLinearMap).hasFDerivAt.comp_hasDerivAt t hDeriv).add_const t₀).sub hDeriv
  exact sub_eq_zero.mp (hd.deriv.symm.trans
    (deriv_zero_of_frequently_mem (lattice basis : Set Plane) hDiscrete hFreq'))

private theorem linear_fix_torusPathVectorMeasure_of_subset_fixed (g : G) {a b : Torus basis}
    (x : Plane) (γ : Path a b) (hx : (x : Torus basis) = a) {K : ℝ≥0} (hγ : LipschitzWith K γ)
    {s : Set (Torus basis)} (hs : MeasurableSet s)
    (hSubset : s ⊆ {q | A.smulHomeomorph g q = q}) :
    A.linear g (torusPathVectorMeasure x γ hx s) = torusPathVectorMeasure x γ hx s := by
  obtain ⟨t₀, ht₀⟩ := QuotientAddGroup.mk_surjective (A.translation g)
  let F := liftTorusPath basis x γ hx
  let μ := (volume : Measure ℝ).restrict (Ioc 0 1)
  let B := γ.extend ⁻¹' s
  have hB : MeasurableSet B := γ.extend.continuous.measurable hs
  have hInt : Integrable (planePathVelocity F) μ :=
    integrable_planePathVelocity (lipschitzWith_liftTorusPath basis x γ hx hγ)
  have hAE : ∀ᵐ t ∂μ.restrict B, A.linear g (planePathVelocity F t) = planePathVelocity F t := by
    apply (ae_restrict_iff' hB).mpr
    filter_upwards [ae_restrict_of_ae (A.ae_linear_fix_planePathVelocity_on_fixed g t₀ ht₀ x γ hx hγ)] with t ht hb
    exact ht (hSubset hb)
  rw [torusPathVectorMeasure, VectorMeasure.map_apply _ γ.extend.continuous.measurable hs,
    withDensityᵥ_apply hInt hB]
  let L := (A.linear g).toContinuousLinearEquiv.toContinuousLinearMap
  change L (∫ t, planePathVelocity F t ∂μ.restrict B) = _
  rw [← L.integral_comp_comm hInt.restrict]
  exact integral_congr_ae hAE

/-- Every distributional indicator boundary invariant under a reflection
has zero variation on its fixed set. -/
theorem variation_indicatorBoundary_reversing_fixedSet_eq_zero (g : G)
    (hg : LinearMap.det (A.linear g).toLinearMap = -1)
    (f : IndicatorFilling (latticeArea basis))
    (hf : ∀ᵐ x ∂latticeArea basis, f.val (A.smulHomeomorph g⁻¹ x) = f.val x)
    (U : VectorMeasure (Torus basis) Plane) [IsFiniteMeasure U.variation]
    (hU : ∀ ω : SmoothTorusOneForm basis, areaDensityBoundary ω.val ω.property f.val =
      vectorMeasureOneFormEval U ω.val) : U.variation {q | A.smulHomeomorph g q = q} = 0 := by
  let M := {q | A.smulHomeomorph g q = q}
  have hM : MeasurableSet M :=
    (isClosed_eq (A.smulHomeomorph g).continuous continuous_id).measurableSet
  obtain ⟨D, hD, _⟩ := exists_mass_additive_simpleLoopFamily_of_areaIndicatorBoundary f U hU
  apply (VectorMeasure.variation_apply_eq_zero hM).mpr
  intro s hSubset hs
  have hLin : A.linear g (U s) = U s := by
    have hSum := (A.linear g).continuous.tendsto (U s) |>.comp (hD s hs)
    have hEq (j : D.Index) : A.linear g (D.loopMeasure j s) = D.loopMeasure j s :=
      A.linear_fix_torusPathVectorMeasure_of_subset_fixed g _ _ (D.initialLift_coe j) (D.lipschitz j) hs hSubset
    have hh : HasSum (fun j => D.loopMeasure j s) (A.linear g (U s)) := by
      change Tendsto (fun t : Finset D.Index => ∑ j ∈ t, D.loopMeasure j s) _ _
      simpa only [Function.comp_def, map_sum, hEq] using hSum
    exact hh.unique (hD s hs)
  have hPre : A.smulHomeomorph g ⁻¹' s = s := by
    ext q
    constructor
    · intro h
      have hFix := hSubset h
      have he : A.smulHomeomorph g q = q := (A.smulHomeomorph g).injective hFix
      simpa only [mem_preimage, he] using h
    · intro h
      change A.smulHomeomorph g q ∈ s
      have hfq : A.smulHomeomorph g q = q := hSubset h
      rwa [hfq]
  have he := congrArg (fun V : VectorMeasure (Torus basis) Plane => V s)
    (A.pushVectorMeasure_eq_det_smul_of_invariant_indicatorBoundary g f hf U hU)
  rw [A.pushVectorMeasure_apply g U hs, hPre, hLin, hg, smul_apply, neg_one_smul] at he
  have hDouble : (2 : ℝ) • U s = 0 := by
    rw [two_smul]
    exact (congrArg (U s + ·) he).trans (add_neg_cancel _)
  exact (smul_eq_zero.mp hDouble).resolve_left (by norm_num)

/-- The variation of a finite indicator boundary does not charge countable sets. -/
theorem variation_indicatorBoundary_countable_eq_zero
    (f : IndicatorFilling (latticeArea basis)) (U : VectorMeasure (Torus basis) Plane)
    [IsFiniteMeasure U.variation]
    (hU : ∀ ω : SmoothTorusOneForm basis, areaDensityBoundary ω.val ω.property f.val =
      vectorMeasureOneFormEval U ω.val) {s : Set (Torus basis)} (hs : s.Countable) : U.variation s = 0 := by
  let : NullSingletonClass (μH[1] : Measure (Torus basis)) :=
    Measure.nullSingletonClass_hausdorff _ (by norm_num)
  obtain ⟨D, hD, hL⟩ := exists_mass_additive_simpleLoopFamily_of_areaIndicatorBoundary f U hU
  rw [D.variation_eq_sum_of_mass_additive hD hL, Measure.sum_apply _ hs.measurableSet]
  have hZero (j : D.Index) : (D.loopMeasure j).variation s = 0 := by
    rw [SupportedLoopFamily.loopMeasure, variation_torusPathVectorMeasure_eq_hausdorffMeasure
      _ _ _ (D.lipschitz j) (D.simple j)]
    exact le_antisymm ((Measure.restrict_le_self (s := range (D.loop j))) s |>.trans_eq (hs.measure_zero _)) bot_le
  simp only [hZero, tsum_zero]

/-- The fixed set of a nonidentity orientation-preserving symmetry in an
effective affine action is finite. -/
theorem finite_fixedSet_of_det_pos_of_effective
    (hEffective : ∀ g : G, A.linear g = 1 → A.translation g = 0 → g = 1)
    (g : G) (hg : g ≠ 1) (hPos : 0 < LinearMap.det (A.linear g).toLinearMap) :
    {q : Torus basis | A.smulHomeomorph g q = q}.Finite := by
  let _ := A.torusMulAction
  by_cases hL : A.linear g = 1
  · have hEmpty : {q | A.smulHomeomorph g q = q} = (∅ : Set (Torus basis)) := by
      apply eq_empty_iff_forall_notMem.mpr
      intro q hq
      obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective q
      change A.linearTorus g (x : Torus basis) + A.translation g = (x : Torus basis) at hq
      rw [linearTorus, mapTorus_coe, hL] at hq
      change (x : Torus basis) + A.translation g = (x : Torus basis) at hq
      exact hg (hEffective g hL (add_left_cancel (hq.trans (add_zero _).symm)))
    rw [hEmpty]
    exact finite_empty
  · let D := LinearEquiv.ofInjectiveEndo (LinearMap.id - (A.linear g).toLinearMap)
      (injective_id_sub_of_isometry_det_pos (A.linear g) hL hPos)
    have hCard := A.natCard_fixed_eq_det g hL hPos
    have hNZ : Nat.card {q : Torus basis | g • q = q} ≠ 0 := by
      intro h
      rw [h, Nat.cast_zero] at hCard
      exact (abs_ne_zero.mpr D.isUnit_det'.ne_zero) hCard.symm
    let _ : Finite {q : Torus basis | g • q = q} := Nat.finite_of_card_ne_zero hNZ
    change {q : Torus basis | g • q = q}.Finite
    exact Set.toFinite _

/-- An invariant indicator boundary gives no mass to points fixed by a
nonidentity symmetry of an effective finite affine action. -/
theorem variation_indicatorBoundary_nontrivial_stabilizer_eq_zero [Finite G]
    (hEffective : ∀ g : G, A.linear g = 1 → A.translation g = 0 → g = 1)
    (f : IndicatorFilling (latticeArea basis))
    (hf : ∀ g : G, ∀ᵐ x ∂latticeArea basis, f.val (A.smulHomeomorph g⁻¹ x) = f.val x)
    (U : VectorMeasure (Torus basis) Plane) [IsFiniteMeasure U.variation]
    (hU : ∀ ω : SmoothTorusOneForm basis, areaDensityBoundary ω.val ω.property f.val =
      vectorMeasureOneFormEval U ω.val) :
    U.variation {q | ∃ g : G, g ≠ 1 ∧ A.smulHomeomorph g q = q} = 0 := by
  let := A.torusMulAction
  classical
  have hSingle (g : G) (hg : g ≠ 1) : U.variation {q | A.smulHomeomorph g q = q} = 0 := by
    rcases det_isometry_eq_one_or_neg_one (A.linear g) with hdet | hdet
    · have hPos : 0 < LinearMap.det (A.linear g).toLinearMap := by rw [hdet]; exact one_pos
      exact variation_indicatorBoundary_countable_eq_zero f U hU
        (A.finite_fixedSet_of_det_pos_of_effective hEffective g hg hPos).countable
    · exact A.variation_indicatorBoundary_reversing_fixedSet_eq_zero g hdet f (hf g) U hU
  let H := {g : G | g ≠ 1}
  have hUnion : {q | ∃ g : G, g ≠ 1 ∧ A.smulHomeomorph g q = q} =
      ⋃ g : H, {q | A.smulHomeomorph g.val q = q} := by
    ext q
    constructor
    · rintro ⟨g, hg, hq⟩
      exact mem_iUnion.mpr ⟨⟨g, hg⟩, hq⟩
    · intro hq
      obtain ⟨g, hg⟩ := mem_iUnion.mp hq
      exact ⟨g, g.property, hg⟩
  rw [hUnion, measure_iUnion_null_iff]
  exact fun g => hSingle g g.property

end MinMax.FlatTorus.AffineTorusAction
