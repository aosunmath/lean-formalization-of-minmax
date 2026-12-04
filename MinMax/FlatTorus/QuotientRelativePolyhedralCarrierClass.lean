import MinMax.FlatTorus.QuotientRelativePolyhedralMeasure
import MinMax.FlatTorus.QuotientRegularCarrierAlgebra
import MinMax.FlatTorus.TorusCountableCarrierParity

/-!
# Intrinsic regular carriers of relative polyhedral chains

A reduced regular segment normal form has an exact ambient representative.
After deleting its singular endpoints and the null intersections between
distinct affine sheets, projection is injective.  The resulting quotient
carrier therefore remembers the original relative class through
`projectRelativePolyhedralOneCompletion`, not merely through transfer.
-/

namespace MinMax.FlatTorus.AffineTorusAction

open Filter Function MeasureTheory Metric Set Topology unitInterval UniformSpace
open scoped ENNReal NNReal

variable {G : Type*} [Group G] [Fintype G] {basis : LatticeBasis}
  (A : AffineTorusAction G basis)

attribute [local instance] torusAmbientPolyhedralFlatGroup

/-- Every finite relative polyhedral chain is represented by an intrinsic
regular quotient carrier.  Its intrinsic variation is Hausdorff length on that
carrier, while the variation of its ambient transfer is Hausdorff length on the
full preimage of the same carrier. -/
theorem exists_hasQuotientRegularCarrierClass_relativePolyhedralVariation_and_ambientVariation
    (hEffective : ∀ g : G, A.linear g = 1 → A.translation g = 0 → g = 1)
    (x : A.RelativePolyhedralOneChains) :
    letI := A.torusMulAction
    letI := A.orbitMetric
    ∃ T : Set (TorusOrbit G basis),
      MeasurableSet T ∧
      T ⊆ A.regularOrbitLocus ∧
      A.HasQuotientRegularCarrierClass T
        (x : Completion A.RelativePolyhedralOneChains) ∧
      A.relativePolyhedralVariation x =
        (μH[1] : Measure (TorusOrbit G basis)).restrict T ∧
      torusPolyhedralModTwoVariation (A.relativePolyhedralTransferOne x) =
        (μH[1] : Measure (Torus basis)).restrict
          (torusOrbitProjection G basis ⁻¹' T) := by
  classical
  let _ := A.torusMulAction
  let _ := A.orbitMetric
  let q := torusOrbitProjection G basis
  let μ := (μH[1] : Measure (Torus basis))
  let _ : NullSingletonClass μ :=
    Measure.nullSingletonClass_hausdorff _ (by norm_num)
  obtain ⟨s, hRegular, hOrbit, hOverlap, hx⟩ :=
    A.exists_relativePolyhedralOne_regular_normalForm hEffective x
  obtain ⟨hLiftInj, hLiftDis⟩ :=
    A.regularNormalForm_lifts_injective_and_aeDisjoint s hRegular hOrbit hOverlap

  let C (i : s × G) := (A.smulHomeomorph i.2) '' i.1.val.carrier
  let S := ⋃ P ∈ s, ⋃ g : G, (A.smulHomeomorph g) '' P.carrier
  let R := S ∩ q ⁻¹' A.regularOrbitLocus
  have hS : S = ⋃ i : s × G, C i := by
    ext z
    simp only [S, mem_iUnion]
    exact ⟨fun ⟨P, hP, g, hz⟩ => ⟨(⟨P, hP⟩, g), hz⟩,
      fun ⟨i, hz⟩ => ⟨i.1.val, i.1.property, i.2, hz⟩⟩
  have hC (i : s × G) : MeasurableSet (C i) := by
    rw [show C i = (A.mappedShortTorusSegment i.2 i.1.val).carrier from
      (A.carrier_mappedShortTorusSegment i.2 i.1.val).symm]
    exact ShortTorusSegment.measurableSet_carrier _
  have hSm : MeasurableSet S := by
    rw [hS]
    exact MeasurableSet.iUnion hC
  have hRm : MeasurableSet R := hSm.inter
    (A.isOpen_regularOrbitLocus.measurableSet.preimage
      (continuous_torusOrbitProjection G basis).measurable)
  have hMapR (g : G) (z : Torus basis) (hz : z ∈ R) : g • z ∈ R := by
    constructor
    · obtain ⟨P, hP, h⟩ := mem_iUnion₂.mp hz.1
      obtain ⟨k, y, hy, he⟩ := mem_iUnion.mp h
      exact mem_iUnion₂.mpr ⟨P, hP, mem_iUnion.mpr ⟨g * k, y, hy, by
        change (g * k) • y = g • z
        rw [mul_smul, show k • y = z from he]⟩⟩
    · change torusOrbitProjection G basis (A.smulHomeomorph g z) ∈
        A.regularOrbitLocus
      rw [A.torusOrbitProjection_affine]
      exact hz.2
  have hStable (g : G) : (A.smulHomeomorph g) '' R = R := by
    apply Set.Subset.antisymm
    · rintro _ ⟨z, hz, rfl⟩
      exact hMapR g z hz
    · intro z hz
      exact ⟨g⁻¹ • z, hMapR g⁻¹ z hz, smul_inv_smul g z⟩
  have hStableIff (g : G) (z : Torus basis) : g • z ∈ R ↔ z ∈ R := by
    constructor
    · intro hz
      rw [← hStable g] at hz
      obtain ⟨y, hy, hgy⟩ := hz
      simpa only [(A.smulHomeomorph g).injective hgy] using hy
    · intro hz
      rw [← hStable g]
      exact ⟨z, hz, rfl⟩
  have hPreR : q ⁻¹' (q '' R) = R := by
    apply subset_antisymm ?_ (subset_preimage_image q R)
    rintro z ⟨y, hy, he⟩
    obtain ⟨g, hg⟩ := Quotient.exact he
    change g • z = y at hg
    exact (hStableIff g z).mp (hg.symm ▸ hy)
  have hq : Measurable q :=
    (continuous_torusOrbitProjection G basis).measurable
  have hqRm : MeasurableSet (q '' R) :=
    (hq.measurableSet_preimage_iff_of_surjective
      Quotient.mk''_surjective).mp (hPreR.symm ▸ hRm)

  let E (i : s × G) : Set (Torus basis) :=
    {A.smulHomeomorph i.2 (i.1.val.start : Torus basis),
      A.smulHomeomorph i.2 (i.1.val.finish : Torus basis)}
  have hE : (⋃ i, E i).Finite :=
    finite_iUnion fun _ => (finite_singleton _).insert _
  have hNonRegular : S \ q ⁻¹' A.regularOrbitLocus ⊆ ⋃ i, E i := by
    intro z hz
    have hZ := hz.1
    rw [hS] at hZ
    obtain ⟨i, y, ⟨t, rfl⟩, rfl⟩ := mem_iUnion.mp hZ
    apply mem_iUnion.mpr
    refine ⟨i, ?_⟩
    have ht : t ∉ Ioo (0 : I) 1 := by
      intro hi
      apply hz.2
      change torusOrbitProjection G basis (A.smulHomeomorph i.2
        (torusSegmentPath basis i.1.val.start i.1.val.finish t)) ∈
          A.regularOrbitLocus
      rw [A.torusOrbitProjection_affine]
      exact (hRegular _ i.1.property).2 t hi
    have hEnd : t = 0 ∨ t = 1 := by
      by_contra! h
      exact ht ⟨lt_of_le_of_ne bot_le h.1.symm,
        lt_of_le_of_ne le_top h.2⟩
    rcases hEnd with rfl | rfl
    · exact Or.inl (congrArg (A.smulHomeomorph i.2)
        (torusSegmentPath basis i.1.val.start i.1.val.finish).source)
    · exact Or.inr (congrArg (A.smulHomeomorph i.2)
        (torusSegmentPath basis i.1.val.start i.1.val.finish).target)
  have hNonRegularNull : μ (S \ q ⁻¹' A.regularOrbitLocus) = 0 :=
    measure_mono_null hNonRegular
      (hE.countable.measure_zero (μH[1] : Measure (Torus basis)))
  have hMeasureR : μ.restrict S = μ.restrict R := by
    have hAE : ∀ᵐ z ∂μ, z ∉ S \ q ⁻¹' A.regularOrbitLocus :=
      ae_iff.mpr (by
        simp only [not_not]
        exact hNonRegularNull)
    apply Measure.restrict_congr_set
    filter_upwards [hAE] with z hz
    exact propext ⟨fun h => ⟨h, not_not.mp (fun h' => hz ⟨h, h'⟩)⟩,
      And.left⟩

  have hVariation : A.relativePolyhedralVariation x =
      (μH[1] : Measure (TorusOrbit G basis)).restrict (q '' R) := by
    unfold relativePolyhedralVariation
    rw [hx,
      A.torusPolyhedralModTwoVariation_relativeTransfer_sum_of_aeDisjoint
        s hLiftInj hLiftDis]
    change A.normalizedOrbitMeasure (μ.restrict S) = _
    rw [hMeasureR,
      A.normalizedOrbitMeasure_hausdorff_restrict R hRm hStable
        (fun z hz =>
          (A.mem_regularOrbitLocus_torusOrbitProjection_iff z).mp hz.2)]

  have hOriginalDis : (s : Set (ShortTorusSegment basis)).Pairwise fun P Q =>
      AEDisjoint μ P.carrier Q.carrier := by
    have hOne (D : Set (Torus basis)) :
        (A.smulHomeomorph (1 : G)) '' D = D := by
      change (fun z : Torus basis => (1 : G) • z) '' D = D
      simp only [one_smul, image_id']
    intro P hP Q hQ hne
    let i : s × G := (⟨P, hP⟩, 1)
    let j : s × G := (⟨Q, hQ⟩, 1)
    have hij : i ≠ j := fun he =>
      hne (congrArg (fun z : s × G => z.1.val) he)
    have h := hLiftDis hij
    change AEDisjoint μ ((A.smulHomeomorph (1 : G)) '' P.carrier)
      ((A.smulHomeomorph (1 : G)) '' Q.carrier) at h
    rw [hOne, hOne] at h
    exact h

  let z (P : s) : TorusAmbientFlatChains basis :=
    (torusPolyhedralOneChainModTwo basis
      ⟨P.val.vectorMeasure, P.val.vectorMeasure_mem_polyhedral⟩ :
        TorusPolyhedralOneChainsModTwo basis)
  have hz (P : s) : HasTorusRectifiableCarrierClass P.val.carrier (z P) := by
    exact hasTorusRectifiableCarrierClass_torusPolyhedralSegment
      P.val.start P.val.finish P.val.start_ne_finish P.val.short
  have hLengthSum : (∑' P : s, μ P.val.carrier) < ∞ := by
    rw [tsum_fintype]
    exact ENNReal.sum_lt_top.mpr fun P _ => P.val.measure_carrier_lt_top
  obtain ⟨U, hUm, hUSub, hUfinite, hUClass, hUAE, _⟩ :=
    exists_rectifiableCarrierClass_of_countable_sum
      (fun P : s => P.val.carrier)
      (fun P => P.val.measurableSet_carrier) z hz hLengthSum
  have hUUnionAE : U =ᵐ[μ] ⋃ P : s, P.val.carrier :=
    hUAE (by
      intro P Q hne
      exact hOriginalDis P.property Q.property
        (fun he => hne (Subtype.ext he)))

  let B := ⋃ i : s × G, ⋃ j : s × G,
    if i = j then ∅ else C i ∩ C j
  have hBm : MeasurableSet B := by
    exact MeasurableSet.iUnion fun i => MeasurableSet.iUnion fun j => by
      by_cases hij : i = j
      · simp [hij]
      · rw [ite_eq_right hij]
        exact (hC i).inter (hC j)
  have hBNull : μ B = 0 := by
    rw [measure_iUnion_null_iff]
    intro i
    rw [measure_iUnion_null_iff]
    intro j
    by_cases hij : i = j
    · simp [hij]
    · rw [ite_eq_right hij]
      change μH[1] (C i ∩ C j) = 0
      exact hLiftDis hij

  let V := (U ∩ q ⁻¹' A.regularOrbitLocus) \ B
  have hVm : MeasurableSet V :=
    (hUm.inter (A.isOpen_regularOrbitLocus.measurableSet.preimage
      (continuous_torusOrbitProjection G basis).measurable)).diff hBm
  have hVfinite : μ V < ∞ := (measure_mono (by
      exact sdiff_subset.trans inter_subset_left)).trans_lt hUfinite
  have hURegularNull : μ (U \ q ⁻¹' A.regularOrbitLocus) = 0 := by
    apply measure_mono_null _ hNonRegularNull
    intro p hp
    refine ⟨?_, hp.2⟩
    have hP := hUSub hp.1
    change p ∈ ⋃ P : s, P.val.carrier at hP
    obtain ⟨P, hpP⟩ := mem_iUnion.mp hP
    exact mem_iUnion₂.mpr
      ⟨P.val, P.property, mem_iUnion.mpr ⟨1, p, hpP, one_smul G p⟩⟩
  have hUV : U =ᵐ[μ] V := by
    apply ae_eq_set.mpr
    constructor
    · apply measure_mono_null _ (measure_union_null hURegularNull hBNull)
      intro p hp
      by_cases hpR : p ∈ q ⁻¹' A.regularOrbitLocus
      · right
        by_contra hpB
        exact hp.2 ⟨⟨hp.1, hpR⟩, hpB⟩
      · exact Or.inl ⟨hp.1, hpR⟩
    · rw [sdiff_eq_empty.mpr]
      · exact measure_empty
      · exact sdiff_subset.trans inter_subset_left
  have hVClass : HasTorusRectifiableCarrierClass V (∑' P : s, z P) :=
    hUClass.of_ae_eq hVm hUV

  have hVInj : Set.InjOn q V := by
    intro a ha b hb hab
    have haP := hUSub ha.1.1
    change a ∈ ⋃ P : s, P.val.carrier at haP
    obtain ⟨P, haP⟩ := mem_iUnion.mp haP
    have hbQ := hUSub hb.1.1
    change b ∈ ⋃ Q : s, Q.val.carrier at hbQ
    obtain ⟨Q, hbQ⟩ := mem_iUnion.mp hbQ
    obtain ⟨g, hg⟩ := Quotient.exact hab
    let i : s × G := (Q, g)
    let j : s × G := (P, 1)
    have haC : a ∈ C i := ⟨b, hbQ, hg⟩
    have haC' : a ∈ C j := ⟨a, haP, one_smul G a⟩
    have hij : i = j := by
      by_contra hne
      apply ha.2
      apply mem_iUnion.mpr
      refine ⟨i, mem_iUnion.mpr ⟨j, ?_⟩⟩
      rw [ite_eq_right hne]
      exact ⟨haC, haC'⟩
    have hg1 : g = 1 := congrArg Prod.snd hij
    simpa only [hg1, one_smul] using hg.symm

  let T := q '' V
  have hTm : MeasurableSet T :=
    hVm.image_of_continuousOn_injOn
      (continuous_torusOrbitProjection G basis).continuousOn hVInj
  have hTregular : T ⊆ A.regularOrbitLocus := by
    rintro _ ⟨p, hp, rfl⟩
    exact hp.1.2
  have hTSub : T ⊆ q '' R := by
    rintro _ ⟨p, hp, rfl⟩
    refine ⟨p, ⟨?_, hp.1.2⟩, rfl⟩
    have hP := hUSub hp.1.1
    change p ∈ ⋃ P : s, P.val.carrier at hP
    obtain ⟨P, hpP⟩ := mem_iUnion.mp hP
    exact mem_iUnion₂.mpr
      ⟨P.val, P.property, mem_iUnion.mpr ⟨1, p, hpP, one_smul G p⟩⟩
  have hRTNull : (μH[1] : Measure (TorusOrbit G basis)) ((q '' R) \ T) = 0 := by
    have hq : LipschitzWith 1 q := A.lipschitzWith_orbitProjection
    obtain ⟨_, hOUNull⟩ := ae_eq_set.mp hUUnionAE
    let O := ⋃ P : s, P.val.carrier
    have hDeleteNull : μ (O \ U ∪ B) = 0 :=
      measure_union_null hOUNull hBNull
    have hImageNull : (μH[1] : Measure (TorusOrbit G basis))
        (q '' (O \ U ∪ B)) = 0 := by
      have hLe := hq.hausdorffMeasure_image_le (d := 1) (by norm_num)
        (O \ U ∪ B)
      rw [hDeleteNull] at hLe
      exact le_antisymm (by simpa using hLe) zero_le
    apply measure_mono_null _ hImageNull
    rintro y ⟨⟨p, hpR, rfl⟩, hyT⟩
    have hpS := hpR.1
    rw [hS] at hpS
    obtain ⟨i, w, hw, hpw⟩ := mem_iUnion.mp hpS
    have hwO : w ∈ O := mem_iUnion.mpr ⟨i.1, hw⟩
    have hqwp : q w = q p :=
      (A.torusOrbitProjection_affine i.2 w).symm.trans (congrArg q hpw)
    refine ⟨w, ?_, hqwp⟩
    by_cases hwU : w ∈ U
    · right
      by_contra hwB
      apply hyT
      refine ⟨w, ⟨⟨hwU, ?_⟩, hwB⟩, hqwp⟩
      change q w ∈ A.regularOrbitLocus
      exact hqwp ▸ hpR.2
    · exact Or.inl ⟨hwO, hwU⟩
  have hTRAE : q '' R =ᵐ[(μH[1] : Measure (TorusOrbit G basis))] T := by
    apply ae_eq_set.mpr
    exact ⟨hRTNull, by rw [sdiff_eq_empty.mpr hTSub, measure_empty]⟩
  have hImageDiffm : MeasurableSet ((q '' R) \ T) := hqRm.diff hTm
  have hNormalizedDiffNull :
      A.normalizedOrbitMeasure (μ.restrict R) ((q '' R) \ T) = 0 := by
    rw [A.normalizedOrbitMeasure_hausdorff_restrict R hRm hStable
      (fun z hz =>
        (A.mem_regularOrbitLocus_torusOrbitProjection_iff z).mp hz.2),
      Measure.restrict_apply hImageDiffm,
      inter_eq_left.mpr sdiff_subset]
    exact hRTNull
  have hRestrictedLiftNull :
      (μ.restrict R) (q ⁻¹' ((q '' R) \ T)) = 0 := by
    rw [A.normalizedOrbitMeasure_apply (μ.restrict R) _ hImageDiffm,
      div_eq_mul_inv] at hNormalizedDiffNull
    exact (mul_eq_zero.mp hNormalizedDiffNull).resolve_right
      (ENNReal.inv_ne_zero.mpr (ENNReal.natCast_ne_top _))
  have hLiftDiffm : MeasurableSet (R \ q ⁻¹' T) :=
    hRm.diff (hTm.preimage
      (continuous_torusOrbitProjection G basis).measurable)
  have hLiftNull : μ (R \ q ⁻¹' T) = 0 := by
    have h := hRestrictedLiftNull
    change (μ.restrict R) (q ⁻¹' (q '' R) \ q ⁻¹' T) = 0 at h
    rw [hPreR, Measure.restrict_apply hLiftDiffm,
      inter_eq_left.mpr sdiff_subset] at h
    exact h
  have hPreTSub : q ⁻¹' T ⊆ R := by
    intro z hz
    rw [← hPreR]
    exact hTSub hz
  have hRPreTAE : R =ᵐ[μ] q ⁻¹' T := by
    apply ae_eq_set.mpr
    exact ⟨hLiftNull,
      by rw [sdiff_eq_empty.mpr hPreTSub, measure_empty]⟩

  have hzSum : A.projectRelativePolyhedralOneCompletion (∑' P : s, z P) =
      (x : Completion A.RelativePolyhedralOneChains) := by
    rw [tsum_fintype, map_sum]
    simp only [z, A.projectRelativePolyhedralOneCompletion_coe]
    rw [hx]
    have hTerm (P : s) :
        A.projectRelativePolyhedralOne
            (torusPolyhedralOneChainModTwo basis
              ⟨P.val.vectorMeasure, P.val.vectorMeasure_mem_polyhedral⟩) =
          A.relativeShortSegmentChain P.val := rfl
    simp_rw [hTerm]
    have hFiniteSum : (∑ P : s, A.relativeShortSegmentChain P.val) =
        ∑ P ∈ s, A.relativeShortSegmentChain P := by
      rw [Finset.univ_eq_attach, Finset.sum_attach]
    rw [← hFiniteSum]
    induction (Finset.univ : Finset s) using Finset.induction_on with
    | empty => exact UniformSpace.Completion.coe_zero.symm
    | @insert P t hP ih =>
        rw [Finset.sum_insert hP, Finset.sum_insert hP,
          UniformSpace.Completion.coe_add, ih]
  have hTClass : A.HasQuotientRegularCarrierClass T
      (x : Completion A.RelativePolyhedralOneChains) :=
    ⟨V, ∑' P : s, z P, hVm, hVfinite, hVInj, rfl, hTregular,
      hVClass, hzSum⟩
  refine ⟨T, hTm, hTregular, hTClass, ?_, ?_⟩
  · rw [hVariation]
    exact Measure.restrict_congr_set hTRAE
  · rw [hx,
      A.torusPolyhedralModTwoVariation_relativeTransfer_sum_of_aeDisjoint
        s hLiftInj hLiftDis,
      hMeasureR]
    exact Measure.restrict_congr_set hRPreTAE

/-- Every finite relative polyhedral chain is represented by an intrinsic
regular quotient carrier, and its intrinsic variation is Hausdorff length on
that carrier. -/
theorem exists_hasQuotientRegularCarrierClass_relativePolyhedralVariation
    (hEffective : ∀ g : G, A.linear g = 1 → A.translation g = 0 → g = 1)
    (x : A.RelativePolyhedralOneChains) :
    letI := A.torusMulAction
    letI := A.orbitMetric
    ∃ T : Set (TorusOrbit G basis),
      MeasurableSet T ∧
      T ⊆ A.regularOrbitLocus ∧
      A.HasQuotientRegularCarrierClass T
        (x : Completion A.RelativePolyhedralOneChains) ∧
      A.relativePolyhedralVariation x =
        (μH[1] : Measure (TorusOrbit G basis)).restrict T := by
  let _ := A.torusMulAction
  let _ := A.orbitMetric
  obtain ⟨T, hTm, hTregular, hTClass, hVariation, _⟩ :=
    A.exists_hasQuotientRegularCarrierClass_relativePolyhedralVariation_and_ambientVariation
      hEffective x
  exact ⟨T, hTm, hTregular, hTClass, hVariation⟩

end MinMax.FlatTorus.AffineTorusAction
