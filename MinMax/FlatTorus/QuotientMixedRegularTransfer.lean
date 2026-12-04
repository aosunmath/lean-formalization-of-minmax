import MinMax.FlatTorus.ProjectedMixedFlatCurrentChartFaithful
import MinMax.FlatTorus.ProjectedMixedSmoothLocalization
import MinMax.FlatTorus.QuotientInvariantMetricCurrentSheets

/-! # Local transfer of mixed flat actions on a regular orbit sheet -/

namespace MinMax.FlatTorus.AffineTorusAction

open Filter Function MeasureTheory Metric Set MinMax.MetricCurrent

variable {G : Type*} [Group G] [Finite G] {basis : LatticeBasis} (A : AffineTorusAction G basis)

omit [Finite G] in
/-- Signed affine transport commutes with restriction of a density to a
measurable set. -/
theorem transportDensity_densityRestrict_image
    (g : G) (s : ℝ) (U : Set (Torus basis)) (hU : MeasurableSet U)
    (u : Lp ℝ 1 (latticeArea basis)) :
    A.transportDensity g s (densityRestrict U hU u) =
      densityRestrict (A.smulHomeomorph g '' U) (A.measurableSet_smulHomeomorph_image U hU g)
        (A.transportDensity g s u) := by
  let _ := A.torusMulAction
  let V := A.smulHomeomorph g '' U
  let hV := A.measurableSet_smulHomeomorph_image U hU g
  let v := A.transportDensity g s u
  let e := A.smulHomeomorph g⁻¹
  have hmp := A.measurePreserving_flatArea_torusMulAction g⁻¹
  apply Lp.ext
  filter_upwards [A.ae_transportDensity g s (densityRestrict U hU u),
    hmp.quasiMeasurePreserving.ae (ae_densityRestrict U hU u), ae_densityRestrict V hV v,
    A.ae_transportDensity g s u] with x hx₁ hx₂ hx₃ hx₄
  change densityRestrict U hU u (e x) = U.indicator u (e x) at hx₂
  change v x = s * u (e x) at hx₄
  change A.transportDensity g s (densityRestrict U hU u) x = densityRestrict V hV v x
  rw [hx₁, hx₂, hx₃]
  have hMem : e x ∈ U ↔ x ∈ V := by
    constructor
    · intro hx
      exact ⟨e x, hx, smul_inv_smul g x⟩
    · rintro ⟨y, hy, rfl⟩
      change g⁻¹ • (g • y) ∈ U
      simpa only [inv_smul_smul] using hy
  by_cases h : e x ∈ U
  · rw [indicator_of_mem h, indicator_of_mem (hMem.mp h), hx₄]
  · rw [indicator_of_notMem h, indicator_of_notMem (mt hMem.mpr h), mul_zero]

/-- The quotient extension of a compactly supported coefficient on an
isometric sheet is supported in the image of its original support. -/
theorem tsupport_quotientTest_subset_image_of_sheetExtension
    (U : Set (Torus basis)) (f : LipschitzTest (Torus basis))
    (hf : IsCompact (tsupport (fun z => f z))) :
    letI := A.torusMulAction
    letI := A.orbitMetric
    ∀ b : LipschitzTest (TorusOrbit G basis),
      (∀ y ∉ torusOrbitProjection G basis '' U, b y = 0) →
      (∀ x ∈ U, b (torusOrbitProjection G basis x) = f x) →
      tsupport (fun y => b y) ⊆ torusOrbitProjection G basis '' tsupport (fun z => f z) := by
  let _ := A.torusMulAction
  let _ := A.orbitMetric
  intro b hb hBU
  apply closure_minimal _ (hf.image (continuous_torusOrbitProjection G basis)).isClosed
  intro y hy
  have hyU : y ∈ torusOrbitProjection G basis '' U := by
    by_contra hn
    exact hy (hb y hn)
  obtain ⟨z, hz, rfl⟩ := hyU
  change b (torusOrbitProjection G basis z) ≠ 0 at hy
  exact ⟨z, subset_tsupport (fun x => f x) (by rwa [hBU z hz] at hy), rfl⟩

variable [Fintype G]

/-- For a signed invariant area density, a boundary test supported over
disjoint translates of one sheet evaluates as the group order times the
evaluation on that sheet. -/
theorem quotientMetricAreaBoundary_action_eq_card_mul_sheet
    (u : Lp ℝ 1 (latticeArea basis))
    (hInv : ∀ g : G, A.transportDensity g (LinearMap.det (A.linear g).toLinearMap) u = u)
    (U : Set (Torus basis)) (hU : MeasurableSet U)
    (hDis : Pairwise (Disjoint on fun g : G => A.smulHomeomorph g '' U)) :
    letI := A.torusMulAction
    letI := A.orbitMetric
    ∀ b ρ : LipschitzTest (TorusOrbit G basis),
      tsupport (fun x => b (torusOrbitProjection G basis x)) ⊆ ⋃ g : G, A.smulHomeomorph g '' U →
      A.quotientMetricAreaAction u (LipschitzTest.const 1) b ρ =
        (Fintype.card G : ℝ) * A.quotientMetricAreaAction (densityRestrict U hU u) (LipschitzTest.const 1) b ρ := by
  let _ := A.torusMulAction
  let _ := A.orbitMetric
  classical
  intro b ρ hb
  let D (g : G) := A.smulHomeomorph g '' U
  let hD (g : G) : MeasurableSet (D g) := A.measurableSet_smulHomeomorph_image U hU g
  let P (g : G) := densityRestrict (D g) (hD g) u
  have hSum : densityRestrict (⋃ g : G, D g) (MeasurableSet.iUnion hD) u = ∑ g : G, P g := by
    apply Lp.ext
    have hPieces : ∀ᵐ x ∂latticeArea basis, ∀ g : G, P g x = (D g).indicator u x :=
      eventually_all.mpr (fun g => ae_densityRestrict (D g) (hD g) u)
    filter_upwards [ae_densityRestrict (⋃ g : G, D g) (MeasurableSet.iUnion hD) u,
      Lp.coeFn_fun_finsetSum Finset.univ P, hPieces] with x hx hFin hxP
    rw [hx, hFin]
    simp_rw [hxP]
    by_cases h : x ∈ ⋃ g : G, D g
    · obtain ⟨g, hg⟩ := mem_iUnion.mp h
      rw [indicator_of_mem h, Finset.sum_eq_single g, indicator_of_mem hg]
      · intro j _ hj
        exact indicator_of_notMem (fun hxj => disjoint_left.mp (hDis hj) hxj hg) _
      · simp
    · rw [indicator_of_notMem h]
      symm
      exact Finset.sum_eq_zero fun g _ => indicator_of_notMem (fun hg => h (mem_iUnion.mpr ⟨g, hg⟩)) _
  have hRestrict : A.quotientMetricAreaAction u (LipschitzTest.const 1) b ρ =
      A.quotientMetricAreaAction (densityRestrict (⋃ g : G, D g) (MeasurableSet.iUnion hD) u)
        (LipschitzTest.const 1) b ρ := by
    let q := torusOrbitProjection G basis
    let J := A.lipschitzWith_orbitProjection
    have hOne : (LipschitzTest.const 1).comp q J = LipschitzTest.const 1 := by
      simp only [LipschitzTest.comp, LipschitzTest.const, zero_mul, Function.comp_def]
    change torusDensityCurrentAction u ((LipschitzTest.const 1).comp q J) (b.comp q J) (ρ.comp q J) =
      torusDensityCurrentAction _ ((LipschitzTest.const 1).comp q J) (b.comp q J) (ρ.comp q J)
    rw [hOne]
    exact torusDensityCurrentAction_one_eq_densityRestrict_of_tsupport_subset u (⋃ g : G, D g)
      (MeasurableSet.iUnion hD) (b.comp q J) (ρ.comp q J) hb
  rw [hRestrict, hSum]
  unfold quotientMetricAreaAction
  rw [torusDensityCurrentAction_finset_sum]
  have hAction (g : G) : A.quotientMetricAreaAction (P g) =
      A.quotientMetricAreaAction (densityRestrict U hU u) := by
    have hh : A.transportDensity g (LinearMap.det (A.linear g).toLinearMap) (densityRestrict U hU u) = P g := by
      rw [A.transportDensity_densityRestrict_image, hInv g]
    rw [← hh, A.quotientMetricAreaAction_transportDensity]
  change (∑ g : G, A.quotientMetricAreaAction (P g) (LipschitzTest.const 1) b ρ) = _
  simp only [hAction, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  rfl

/-- An invariant mixed flat action invisible on relative quotient tests
vanishes on the smooth one-forms supported inside a regular isometric
sheet with disjoint affine translates. -/
theorem mixedDeRhamEval_eq_zero_of_relativeMetricVanishing_on_sheet
    (R : TorusIntegerRectifiableOne basis) (u : Lp ℝ 1 (latticeArea basis))
    (hR : ∀ g : G, A.pushVectorMeasure g R.toVectorMeasure = R.toVectorMeasure)
    (hu : ∀ g : G, A.transportDensity g (LinearMap.det (A.linear g).toLinearMap) u = u)
    (U : Set (Torus basis)) (hU : IsOpen U)
    (hDis : Pairwise (Disjoint on fun g : G => A.smulHomeomorph g '' U)) :
    letI := A.torusMulAction
    letI := A.orbitMetric
    let q := torusOrbitProjection G basis
    Isometry (fun x : U => q x.val) → IsOpen (q '' U) → Disjoint (q '' U) A.quotientMirrorLocus →
    (∀ b ρ : LipschitzTest (TorusOrbit G basis), (∀ y ∈ A.quotientMirrorLocus, b y = 0) →
      (A.quotientRectifiableMetricOneCurrent R).action b ρ +
        A.quotientMetricAreaAction u (LipschitzTest.const 1) b ρ = 0) →
    ∀ η : SmoothTorusOneForm basis, tsupport (fun x => η.val x) ⊆ U →
      vectorMeasureOneFormEval R.toVectorMeasure η.val + areaDensityBoundary η.val η.property u = 0 := by
  let _ := A.torusMulAction
  let _ := A.orbitMetric
  let q := torusOrbitProjection G basis
  dsimp only
  intro hIso hOpen hAway hZero η hη
  apply mixedDeRhamEval_eq_zero_of_local_metricTests U hU R u _ η hη
  intro f π _ _ hf
  have hfCompact : IsCompact (tsupport (fun x => f x)) := isClosed_closure.isCompact
  obtain ⟨b, ρ, hb, hbF, _, hMix⟩ :=
    A.exists_regularSheet_mixedAction_testExtensions_of_compactSupport hU hIso hOpen R u f π hfCompact hf
  have hB : tsupport (fun x => b (q x)) ⊆ ⋃ g : G, A.smulHomeomorph g '' U := by
    have hSupport := A.tsupport_quotientTest_subset_image_of_sheetExtension U f hfCompact b hb hbF
    have hClosed : IsClosed (q ⁻¹' (q '' tsupport (fun x => f x))) :=
      (hfCompact.image (continuous_torusOrbitProjection G basis)).isClosed.preimage
        (continuous_torusOrbitProjection G basis)
    have hPullSupport : tsupport (fun x => b (q x)) ⊆ q ⁻¹' (q '' tsupport (fun x => f x)) := by
      apply closure_minimal _ hClosed
      intro x hx
      change q x ∈ q '' tsupport (fun x => f x)
      exact hSupport (subset_tsupport (fun y => b y) hx)
    refine hPullSupport.trans ?_
    rintro x ⟨y, hy, he⟩
    obtain ⟨g, hg⟩ := Quotient.exact he
    refine mem_iUnion.mpr ⟨g⁻¹, y, hf hy, ?_⟩
    change g⁻¹ • y = x
    change g • x = y at hg
    rw [← hg, inv_smul_smul]
  have hZ := hZero b ρ (fun y hy => hb y (fun hyU => disjoint_left.mp hAway hyU hy))
  rw [A.quotientRectifiableMetricOneCurrent_action_eq_card_mul_sheet R hR U hU.measurableSet hDis b ρ hb,
    A.quotientMetricAreaBoundary_action_eq_card_mul_sheet u hu U hU.measurableSet hDis b ρ hB, ← mul_add] at hZ
  have hCard : (Fintype.card G : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have hSheet := (mul_eq_zero.mp hZ).resolve_left hCard
  have hTorus := mixedMetricFlatAction_eq_restrict R u U hU.measurableSet f π hf
  exact hTorus.trans (hMix.trans hSheet)

/-- Relative invisibility of an affine-invariant mixed flat action implies
zero distributional evaluation on all smooth forms supported in the full
regular preimage. -/
theorem mixedDeRhamEval_eq_zero_of_relativeMetricVanishing_on_regular
    (R : TorusIntegerRectifiableOne basis) (u : Lp ℝ 1 (latticeArea basis))
    (hR : ∀ g : G, A.pushVectorMeasure g R.toVectorMeasure = R.toVectorMeasure)
    (hu : ∀ g : G, A.transportDensity g (LinearMap.det (A.linear g).toLinearMap) u = u) :
    letI := A.torusMulAction
    letI := A.orbitMetric
    (∀ b ρ : LipschitzTest (TorusOrbit G basis), (∀ y ∈ A.quotientMirrorLocus, b y = 0) →
      (A.quotientRectifiableMetricOneCurrent R).action b ρ +
        A.quotientMetricAreaAction u (LipschitzTest.const 1) b ρ = 0) →
    ∀ η : SmoothTorusOneForm basis,
      tsupport (fun x => η.val x) ⊆ torusOrbitProjection G basis ⁻¹' A.regularOrbitLocus →
      vectorMeasureOneFormEval R.toVectorMeasure η.val + areaDensityBoundary η.val η.property u = 0 := by
  let _ := A.torusMulAction
  let _ := A.orbitMetric
  classical
  intro hZero η hη
  let q := torusOrbitProjection G basis
  let O := q ⁻¹' A.regularOrbitLocus
  have hO : IsOpen O := A.isOpen_regularOrbitLocus.preimage (continuous_torusOrbitProjection G basis)
  have hK : IsCompact (tsupport (fun x => η.val x)) := isClosed_closure.isCompact
  obtain ⟨χ, hχ, hχSupp, hχOne, _⟩ := exists_differentiableCutoff hK hO hη
  have hχSmooth : ContDiff ℝ 1 (fun p : Plane => χ (p : Torus basis)) := hχ
  have hChart (x : O) : ∃ U : Set (Torus basis), IsOpen U ∧ x.val ∈ U ∧
      ∀ ω : SmoothTorusOneForm basis, tsupport (fun z => ω.val z) ⊆ U →
        vectorMeasureOneFormEval R.toVectorMeasure ω.val + areaDensityBoundary ω.val ω.property u = 0 := by
    obtain ⟨r, hr, hIso, hReg⟩ := A.exists_isometry_projection_ball_subset_regularOrbit x.val x.property
    let U := ball x.val r
    have hImage : q '' U = ball (q x.val) r :=
      image_ball_orbitQuotientProjection G (Torus basis) A.isometry_smul x.val r
    have hUReg : q '' U ⊆ A.regularOrbitLocus := hImage.symm ▸ hReg
    have hInj : Set.InjOn q U := fun y hy z hz he => congrArg Subtype.val
      (hIso.injective (show q y = q z from he) : (⟨y, hy⟩ : U) = ⟨z, hz⟩)
    have hDis := A.pairwise_disjoint_smul_regular_partial_sheet U hInj hUReg
    have hMirror : Disjoint (q '' U) A.quotientMirrorLocus := by
      apply disjoint_left.mpr
      rintro _ hy ⟨z, ⟨g, hg, hFix⟩, rfl⟩
      have hOne := (A.mem_regularOrbitLocus_torusOrbitProjection_iff z).mp (hUReg hy) g hFix
      rw [hOne, map_one] at hg
      change LinearMap.det (LinearMap.id : Plane →ₗ[ℝ] Plane) < 0 at hg
      norm_num at hg
    exact ⟨U, isOpen_ball, mem_ball_self hr,
      A.mixedDeRhamEval_eq_zero_of_relativeMetricVanishing_on_sheet R u hR hu U isOpen_ball hDis
        hIso (hImage.symm ▸ isOpen_ball) hMirror hZero⟩
  choose U hU hMem hEval using hChart
  let V (x : Torus basis) := if h : x ∈ O then U ⟨x, h⟩ else (tsupport fun y => χ y)ᶜ
  have hVOpen (x : Torus basis) : IsOpen (V x) := by
    by_cases hx : x ∈ O
    · simpa only [V, dite_eq_left hx] using hU ⟨x, hx⟩
    · simp only [V, dite_eq_right hx]
      exact (isClosed_tsupport _).isOpen_compl
  have hVMem (x : Torus basis) : x ∈ V x := by
    by_cases hx : x ∈ O
    · simpa only [V, dite_eq_left hx] using hMem ⟨x, hx⟩
    · simp only [V, dite_eq_right hx]
      exact Set.mem_compl (fun hs => hx (hχSupp hs))
  obtain ⟨s, hDecomp⟩ := exists_uniform_sum_supported_smoothTorusOneForms V hVOpen hVMem
  obtain ⟨ω, hωSupp, _, hωSum⟩ := hDecomp η
  let H (x : Torus basis) : SmoothTorusOneForm basis :=
    ⟨⟨fun z => χ z • (ω x).val z, χ.continuous.smul (ω x).val.continuous⟩,
      hχSmooth.smul (ω x).property⟩
  have hSum : (∑ i ∈ s, (H i).val) = η.val := by
    ext z v
    simp only [ContinuousMap.sum_apply, sum_apply, H, ContinuousMap.coe_mk, smul_apply, smul_eq_mul,
      ← Finset.mul_sum]
    have h := congrArg (fun form : ContinuousOneForm basis => form z v) hωSum
    simp only [ContinuousMap.sum_apply, sum_apply] at h
    rw [h]
    by_cases hz : η.val z = 0
    · simp [hz]
    · have hOne : χ z = 1 := hχOne (subset_tsupport _ hz)
      rw [hOne, one_mul]
  have hOneEval (i : Torus basis) (hi : i ∈ s) :
      vectorMeasureOneFormEval R.toVectorMeasure (H i).val +
        areaDensityBoundary (H i).val (H i).property u = 0 := by
    have hSupp : tsupport (fun z => (H i).val z) ⊆ V i :=
      (tsupport_smul_subset_right (fun z => χ z) (fun z => (ω i).val z)).trans (hωSupp i hi)
    by_cases hiO : i ∈ O
    · exact hEval ⟨i, hiO⟩ (H i) (by simpa only [V, dite_eq_left hiO] using hSupp)
    · have hVan : (H i).val = 0 := by
        ext z v
        change (χ z • (ω i).val z) v = 0
        by_cases hz : χ z = 0
        · simp [hz]
        · have hz' : (ω i).val z = 0 := by
            by_contra hω
            have hzSupp := hωSupp i hi (subset_tsupport _ hω)
            simp only [V, dite_eq_right hiO] at hzSupp
            exact ((Set.mem_compl_iff _ _).mp hzSupp) (subset_tsupport _ hz)
          simp [hz']
      have hEvalZero : vectorMeasureOneFormEval R.toVectorMeasure (H i).val = 0 := by
        change vectorMeasureOneFormFunctional R.toVectorMeasure (H i).val = 0
        rw [hVan, map_zero]
      rw [hEvalZero, zero_add, areaDensityBoundary_apply]
      have hED (z : Torus basis) : exteriorDerivativeCoefficient (H i).val z = 0 := by
        rw [hVan]
        obtain ⟨p, rfl⟩ := QuotientAddGroup.mk_surjective z
        simp [exteriorDerivativeCoefficient, testDerivative_coe]
      simp only [hED, mul_zero, integral_zero]
  have hEvalSum : vectorMeasureOneFormEval R.toVectorMeasure η.val =
      ∑ i ∈ s, vectorMeasureOneFormEval R.toVectorMeasure (H i).val := by
    change vectorMeasureOneFormFunctional R.toVectorMeasure η.val =
      ∑ i ∈ s, vectorMeasureOneFormFunctional R.toVectorMeasure (H i).val
    rw [← hSum, map_sum]
  rw [hEvalSum, areaDensityBoundary_eq_sum_of_form_sum u s η H hSum, ← Finset.sum_add_distrib]
  exact Finset.sum_eq_zero hOneEval

end MinMax.FlatTorus.AffineTorusAction
