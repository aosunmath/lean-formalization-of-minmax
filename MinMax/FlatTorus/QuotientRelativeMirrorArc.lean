import MinMax.FlatTorus.QuotientRelativeAmbientProjection
import MinMax.FlatTorus.QuotientRelativeMirrorInvolutions
import MinMax.FlatTorus.TorusCountableCarrierParity
import MinMax.FlatTorus.TorusRectifiableArcCells
import MinMax.FlatTorus.TorusMeasurableArcRestrictionAlgebra
import MinMax.FlatTorus.TorusRectifiableCarrierChains

/-! # Vanishing of relative flat chains carried by a mirror -/

namespace MinMax.FlatTorus.AffineTorusAction

open Filter Function MeasureTheory Metric Set Topology UniformSpace unitInterval
open scoped ENNReal NNReal

variable {G : Type*} [Group G] {basis : LatticeBasis} (A : AffineTorusAction G basis)

attribute [local instance] torusAmbientPolyhedralFlatGroup

/-- The relative flat class of a Lipschitz arc fixed pointwise by a reversing
element vanishes. At sufficiently fine scales every approximating chord is
short and has endpoints fixed by that element. -/
theorem projectRelativeArc_eq_zero_of_reversing_fixed
    (hEff : ∀ g : G, A.linear g = 1 → A.translation g = 0 → g = 1)
    (g : G) (hg : LinearMap.det (A.linear g).toLinearMap < 0)
    {a b : Torus basis} (γ : Path a b) (x : Plane) (hx : (x : Torus basis) = a)
    {K : ℝ≥0} (hγ : LipschitzWith K γ) (hFixed : ∀ t, A.smulHomeomorph g (γ t) = γ t)
    (U : torusArcGeneratedOneChains basis) (hU : U.val = torusPathVectorMeasure x γ hx) :
    A.projectRelativePolyhedralOneCompletion (torusArcGeneratedInAmbientCompletion basis U) = 0 := by
  let F := liftTorusPath basis x γ hx
  let v (n j : ℕ) := pathExtension F ((j : ℝ) / (2 : ℝ)^n)
  let P := A.projectRelativePolyhedralOneCompletion
  let Q (n : ℕ) : TorusAmbientFlatChains basis :=
    torusPolyhedralOneChainModTwo basis (torusDyadicArcChain x γ hx n)
  obtain ⟨y, hY, _⟩ := exists_torusDyadicArcChain_ambientLimit x γ hx hγ
  choose f hInt hCost hApprox using fun n => exists_integral_torus_filling_of_arc_sub_dyadicPolygon x γ hx hγ n
  have hArc : HasTorusAmbientArcApproximation U.val y := by
    rw [hU]
    exact ⟨torusDyadicArcChain x γ hx, f, hY,
      squeeze_zero_norm hCost (tendsto_dyadicArcFillingBound_zero K), hInt, hApprox⟩
  rw [← hArc.unique (hasTorusAmbientArcApproximation_torusArcGeneratedInAmbientCompletion U)]
  obtain ⟨z, hz, hSys⟩ := exists_latticeSystole_eq basis
  have hz' : 0 < ‖(z : Plane)‖ := norm_pos_iff.mpr (fun h => hz (Subtype.ext h))
  have hLim : Tendsto (fun n : ℕ => 2 * (K : ℝ) / (2 : ℝ)^n) atTop (𝓝 0) := by
    have h := (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : 0 ≤ (1 / 2 : ℝ)) (by norm_num)).const_mul
      (2 * (K : ℝ))
    simpa only [div_pow, one_pow, mul_one_div, mul_zero] using h
  have hV (n j : ℕ) : A.smulHomeomorph g (v n j : Torus basis) = (v n j : Torus basis) := by
    have hVertex : (v n j : Torus basis) = γ (projIcc 0 1 zero_le_one ((j : ℝ) / (2 : ℝ)^n)) :=
      congrFun (liftTorusPath_lifts basis x γ hx) _
    rw [hVertex]
    exact hFixed _
  have hShort (n j : ℕ) (hn : 2 * (K : ℝ) / (2 : ℝ)^n < ‖(z : Plane)‖) :
      ENNReal.ofReal (2 * ‖v n (j + 1) - v n j‖) < latticeSystole basis := by
    have hLip := lipschitzWith_pathExtension (lipschitzWith_liftTorusPath basis x γ hx hγ)
    have hD : dist (((j + 1 : ℕ) : ℝ) / (2 : ℝ)^n) ((j : ℝ) / (2 : ℝ)^n) = 1 / (2 : ℝ)^n := by
      rw [Real.dist_eq, ← sub_div, Nat.cast_add, Nat.cast_one, add_sub_cancel_left, abs_of_nonneg (by positivity)]
    have hBound := hLip.dist_le_mul (((j + 1 : ℕ) : ℝ) / (2 : ℝ)^n) ((j : ℝ) / (2 : ℝ)^n)
    rw [hD, dist_eq_norm] at hBound
    rw [hSys]
    exact (ENNReal.ofReal_lt_ofReal_iff hz').mpr (by
      change ‖v n (j + 1) - v n j‖ ≤ (K : ℝ) * (1 / (2 : ℝ)^n) at hBound
      rw [mul_one_div] at hBound
      calc
        _ ≤ 2 * ((K : ℝ) / (2 : ℝ)^n) := mul_le_mul_of_nonneg_left hBound (by norm_num)
        _ = 2 * (K : ℝ) / (2 : ℝ)^n := (mul_div_assoc _ _ _).symm
        _ < _ := hn)
  have hEventually : ∀ᶠ n in atTop, P (Q n) = 0 := by
    filter_upwards [hLim.eventually_lt_const hz'] with n hn
    change A.projectRelativePolyhedralOneCompletion
      (torusPolyhedralOneChainModTwo basis (torusDyadicArcChain x γ hx n) : TorusAmbientFlatChains basis) = 0
    rw [A.projectRelativePolyhedralOneCompletion_coe, torusDyadicArcChain, map_sum, map_sum]
    let s : A.RelativePolyhedralOneChains := ∑ j ∈ Finset.range (2^n), A.projectRelativePolyhedralOne
      (torusPolyhedralOneChainModTwo basis (torusPolyhedralSegment basis (v n j) (v n (j + 1))))
    have hSum : s = 0 :=
      Finset.sum_eq_zero fun j _ => A.projectRelativePolyhedralOne_eq_zero_of_reversing_fixed hEff g _ _ hg
        (hV n j) (hV n (j + 1)) (hShort n j hn)
    change (s : Completion A.RelativePolyhedralOneChains) = 0
    rw [hSum, Completion.coe_zero]
  exact tendsto_nhds_unique (P.continuous.continuousAt.tendsto.comp hY)
    (tendsto_const_nhds.congr' (hEventually.mono fun _ h => h.symm))

/-- The relative projection kills the class of every measurable subset of
an embedded arc lying on a mirror. -/
theorem projectRelativeMeasurableArc_eq_zero_of_reversing_fixed
    (hEff : ∀ g : G, A.linear g = 1 → A.translation g = 0 → g = 1)
    (g : G) (hg : LinearMap.det (A.linear g).toLinearMap < 0) (γ : EmbeddedTorusArc basis)
    (hFixed : ∀ t, A.smulHomeomorph g (γ.path t) = γ.path t)
    {S : Set I} {z : TorusAmbientFlatChains basis}
    (hz : HasTorusMeasurableArcRestriction γ.initialLift γ.path γ.projects S z) :
    A.projectRelativePolyhedralOneCompletion z = 0 := by
  let V := torusPathVectorMeasure γ.initialLift γ.path γ.projects
  let F := liftTorusPath basis γ.initialLift γ.path γ.projects
  let μ := torusArcParameterVariation γ.initialLift γ.path γ.projects
  let P := A.projectRelativePolyhedralOneCompletion
  let C := torusArcGeneratedInAmbientCompletion basis
  let _ : NullSingletonClass μ := nullSingletonClass_torusArcParameterVariation γ.initialLift γ.path γ.projects
    γ.lipschitz γ.injective
  obtain ⟨T, W, hT, hW, _, hLim⟩ := hz
  have hZero (n : ℕ) : P (C (W n)) = 0 := by
    obtain ⟨cuts, s, hs, hAE⟩ := (hT n).2.exists_cells_ae_eq μ
    let l (p : s) := p.val.1
    let r (p : s) := p.val.2
    let E := ⋃ p : s, Ioo (l p) (r p)
    have hEq : E = ⋃ p ∈ s, Ioo p.1 p.2 := by
      ext q
      constructor
      · rintro hq
        obtain ⟨p, hp⟩ := mem_iUnion.mp hq
        exact mem_iUnion₂.mpr ⟨p.val, p.property, hp⟩
      · rintro hq
        obtain ⟨p, hp, hq⟩ := mem_iUnion₂.mp hq
        exact mem_iUnion.mpr ⟨⟨p, hp⟩, hq⟩
    have hOrder (p : s) : l p < r p := (mem_intervalCells.mp (hs p.property)).2.2.1
    have hDis : Pairwise (Disjoint on fun p : s => Ioo (l p) (r p)) :=
      fun p q hne => intervalCells_pairwiseDisjoint cuts (hs p.property) (hs q.property)
        (fun he => hne (Subtype.ext he))
    let H (p : s) := torusPathSubarc γ.path (l p) (r p)
    let hF := congrFun (liftTorusPath_lifts basis γ.initialLift γ.path γ.projects)
    let U (p : s) : torusArcGeneratedOneChains basis :=
      ⟨torusPathVectorMeasure (F (l p)) (H p) (hF (l p)),
        .arc (F (l p)) (hF (l p)) (lipschitzWith_torusPathSubarc γ.lipschitz (l p) (r p))
          (injOn_torusPathSubarc γ.injective.injOn (hOrder p)) (subset_univ _)⟩
    have hU (p : s) : (U p).val = V.restrict (γ.path '' Ioo (l p) (r p)) :=
      (restrict_torusPathVectorMeasure_image_Icc γ.initialLift γ.path γ.projects γ.lipschitz γ.injective
        (l p) (r p) (hOrder p).le).symm.trans
        (restrict_torusPathVectorMeasure_image_Icc_eq_image_Ioo γ.initialLift γ.path γ.projects
          γ.lipschitz γ.injective (l p) (r p))
    have hSum : (∑ p, U p).val = V.restrict (γ.path '' E) := by
      rw [restrict_torusPathVectorMeasure_image_iUnion_Ioo_eq_sum γ.initialLift γ.path γ.projects γ.injective l r hDis]
      exact (map_sum (torusArcGeneratedOneChains basis).subtype U Finset.univ).trans
        (Finset.sum_congr rfl fun p _ => hU p)
    have hOld := hasTorusMeasurableArcRestriction_of_stepSet γ.initialLift γ.path γ.projects
      (hT n).1 (hT n).2 (W n) (hW n)
    have hNew := hasTorusMeasurableArcRestriction_of_stepSet γ.initialLift γ.path γ.projects
      (MeasurableSet.iUnion fun _ => measurableSet_Ioo) (isIntervalStepSet_iUnion_Ioo l r) (∑ p, U p) hSum
    have hAE' : T n =ᵐ[μ] E := by rw [hEq]; exact hAE
    rw [hOld.eq_of_ae_eq γ.lipschitz γ.injective hNew hAE', map_sum, map_sum]
    exact Finset.sum_eq_zero fun p _ => A.projectRelativeArc_eq_zero_of_reversing_fixed hEff g hg
      (H p) (F (l p)) (hF (l p)) (lipschitzWith_torusPathSubarc γ.lipschitz (l p) (r p))
      (fun t => hFixed (arcIntervalParameter (l p) (r p) t)) (U p) rfl
  exact tendsto_nhds_unique (P.continuous.continuousAt.tendsto.comp hLim)
    (tendsto_const_nhds.congr' (Eventually.of_forall fun n => (hZero n).symm))

/-- A finite-length carrier covered up to a null set by countably many
mirror arcs projects to zero in the relative flat completion. -/
theorem projectRelativeCarrier_eq_zero_of_mirrorCover
    (hEff : ∀ g : G, A.linear g = 1 → A.translation g = 0 → g = 1) (γ : ℕ → EmbeddedTorusArc basis)
    (g : ℕ → G) (hg : ∀ n, LinearMap.det (A.linear (g n)).toLinearMap < 0)
    (hFixed : ∀ n t, A.smulHomeomorph (g n) ((γ n).path t) = (γ n).path t)
    {S : Set (Torus basis)} (hS : MeasurableSet S) (hLength : (μH[1] : Measure (Torus basis)) S < ∞)
    (hCover : (μH[1] : Measure (Torus basis)) (S \ ⋃ n, range (γ n).path) = 0)
    {z : TorusAmbientFlatChains basis} (hz : HasTorusRectifiableCarrierClass S z) :
    A.projectRelativePolyhedralOneCompletion z = 0 := by
  let μ := (μH[1] : Measure (Torus basis))
  let D (n : ℕ) := disjointed (fun n => S ∩ range (γ n).path) n
  have hD (n : ℕ) : MeasurableSet (D n) := MeasurableSet.disjointed
    (fun n => hS.inter (isCompact_range (γ n).path.continuous).isClosed.measurableSet) n
  have hDis : Pairwise (Disjoint on D) := disjoint_disjointed _
  have hSub (n : ℕ) : D n ⊆ S ∩ range (γ n).path := disjointed_subset _ _
  have hUnion : (⋃ n, D n) = S ∩ ⋃ n, range (γ n).path := by
    change (⋃ n, disjointed (fun n => S ∩ range (γ n).path) n) = _
    rw [iUnion_disjointed, inter_iUnion]
  have hAE : (⋃ n, D n) =ᵐ[μ] S := by
    apply ae_eq_set.mpr
    rw [hUnion]
    exact ⟨by rw [sdiff_eq_empty.mpr inter_subset_left, measure_empty], by
      convert hCover using 2
      ext p
      simp only [Set.mem_sdiff, mem_inter_iff]
      tauto⟩
  have hSum : (∑' n, μ (D n)) < ∞ := by
    rw [← measure_iUnion hDis hD, measure_congr hAE]
    exact hLength
  choose w hw _ using fun n => existsUnique_torusMeasurableArcRestriction (γ n).initialLift (γ n).path
    (γ n).projects (γ n).lipschitz (γ n).injective ((hD n).preimage (γ n).path.continuous.measurable)
  have hCarrier (n : ℕ) : HasTorusRectifiableCarrierClass (D n) (w n) :=
    HasTorusRectifiableCarrierClass.of_arc_restriction (γ n) (hD n) ((hSub n).trans inter_subset_right) (hw n)
  have hAEDis : Pairwise (AEDisjoint μ on D) := by
    intro i j hij
    change μ (D i ∩ D j) = 0
    rw [Set.disjoint_iff_inter_eq_empty.mp (hDis hij), measure_empty]
  have hClass := (hasTorusRectifiableCarrierClass_iUnion_of_pairwise D hD w hCarrier hSum hAEDis).of_ae_eq hS hAE
  have hBound (n : ℕ) : ‖w n‖ ≤ μ.real (D n) := norm_le_of_hasTorusAmbientMassBound _
    ((hCarrier n).hasAmbientMassBound (hD n) ((ENNReal.le_tsum (f := fun n => μ (D n)) n).trans_lt hSum))
  have hW : Summable w := ((ENNReal.summable_toReal hSum.ne).of_nonneg_of_le (fun _ => norm_nonneg _) hBound).of_norm
  let P := A.projectRelativePolyhedralOneCompletion
  have hZero (n : ℕ) : P (w n) = 0 :=
    A.projectRelativeMeasurableArc_eq_zero_of_reversing_fixed hEff (g n) (hg n) (γ n) (hFixed n) (hw n)
  rw [hz.unique hLength hClass]
  change P (∑' n, w n) = 0
  rw [hW.map_tsum P P.continuous]
  simp only [hZero, tsum_zero]

end MinMax.FlatTorus.AffineTorusAction
