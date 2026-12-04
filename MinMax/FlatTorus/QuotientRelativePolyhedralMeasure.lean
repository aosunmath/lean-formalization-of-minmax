import MinMax.FlatTorus.QuotientRegularArcDecomposition
import MinMax.FlatTorus.QuotientRegularMeasureDescent
import MinMax.FlatTorus.QuotientRelativeTransferInjective

/-! # The intrinsic length measure of relative polyhedral chains -/

namespace MinMax.FlatTorus.AffineTorusAction

open Filter Function MeasureTheory Metric Set Topology unitInterval

variable {G : Type*} [Group G] [Fintype G] {basis : LatticeBasis} (A : AffineTorusAction G basis)

/-- Push the least transferred variation to the quotient and divide
by the number of sheets. -/
noncomputable def relativePolyhedralVariation (x : A.RelativePolyhedralOneChains) :
    letI := A.torusMulAction
    Measure (TorusOrbit G basis) :=
  A.normalizedOrbitMeasure (torusPolyhedralModTwoVariation (A.relativePolyhedralTransferOne x))

/-- The same variation viewed in the space of finite measures. -/
noncomputable def relativePolyhedralVariationFiniteMeasure (x : A.RelativePolyhedralOneChains) :
    letI := A.torusMulAction
    FiniteMeasure (TorusOrbit G basis) :=
  A.normalizedOrbitFiniteMeasure ⟨torusPolyhedralModTwoVariation (A.relativePolyhedralTransferOne x), inferInstance⟩

theorem coe_relativePolyhedralVariationFiniteMeasure (x : A.RelativePolyhedralOneChains) :
    letI := A.torusMulAction
    (A.relativePolyhedralVariationFiniteMeasure x : Measure (TorusOrbit G basis)) = A.relativePolyhedralVariation x :=
  A.coe_normalizedOrbitFiniteMeasure _

/-- The relative polyhedral variation is Hausdorff length with
multiplicity one on the regular part of a finite union of projected segments. -/
theorem exists_relativePolyhedralVariation_eq_hausdorff_restrict
    (hEffective : ∀ g : G, A.linear g = 1 → A.translation g = 0 → g = 1)
    (x : A.RelativePolyhedralOneChains) :
    letI := A.torusMulAction
    letI := A.orbitMetric
    ∃ s : Finset (ShortTorusSegment basis), x = ∑ P ∈ s, A.relativeShortSegmentChain P ∧
      let D := (⋃ P ∈ s, torusOrbitProjection G basis '' P.carrier) ∩ A.regularOrbitLocus
      MeasurableSet D ∧ A.relativePolyhedralVariation x = (μH[1] : Measure (TorusOrbit G basis)).restrict D := by
  classical
  let _ := A.torusMulAction
  let _ := A.orbitMetric
  let q := torusOrbitProjection G basis
  let μ := (μH[1] : Measure (Torus basis))
  let _ : NullSingletonClass (μH[1] : Measure (Torus basis)) :=
    Measure.nullSingletonClass_hausdorff _ (by norm_num)
  obtain ⟨s, hRegular, hOrbit, hOverlap, hx⟩ := A.exists_relativePolyhedralOne_regular_normalForm hEffective x
  obtain ⟨hInj, hDis⟩ := A.regularNormalForm_lifts_injective_and_aeDisjoint s hRegular hOrbit hOverlap
  let C (i : s × G) := (A.smulHomeomorph i.2) '' i.1.val.carrier
  let S := ⋃ P ∈ s, ⋃ g : G, (A.smulHomeomorph g) '' P.carrier
  let T := S ∩ q ⁻¹' A.regularOrbitLocus
  have hS : S = ⋃ i : s × G, C i := by
    ext z
    simp only [S, mem_iUnion]
    exact ⟨fun ⟨P, hP, g, hz⟩ => ⟨(⟨P, hP⟩, g), hz⟩,
      fun ⟨i, hz⟩ => ⟨i.1.val, i.1.property, i.2, hz⟩⟩
  have hC (i : s × G) : MeasurableSet (C i) := by
    rw [show C i = (A.mappedShortTorusSegment i.2 i.1.val).carrier from
      (A.carrier_mappedShortTorusSegment i.2 i.1.val).symm]
    exact ShortTorusSegment.measurableSet_carrier _
  have hSm : MeasurableSet S := by rw [hS]; exact MeasurableSet.iUnion hC
  have hTm : MeasurableSet T := hSm.inter
    (A.isOpen_regularOrbitLocus.measurableSet.preimage (continuous_torusOrbitProjection G basis).measurable)
  have hMapT (g : G) (z : Torus basis) (hz : z ∈ T) : g • z ∈ T := by
    constructor
    · obtain ⟨P, hP, h⟩ := mem_iUnion₂.mp hz.1
      obtain ⟨k, y, hy, he⟩ := mem_iUnion.mp h
      exact mem_iUnion₂.mpr ⟨P, hP, mem_iUnion.mpr ⟨g * k, y, hy, by
        change (g * k) • y = g • z
        rw [mul_smul, show k • y = z from he]⟩⟩
    · change torusOrbitProjection G basis (A.smulHomeomorph g z) ∈ A.regularOrbitLocus
      rw [A.torusOrbitProjection_affine]
      exact hz.2
  have hStable (g : G) : (A.smulHomeomorph g) '' T = T := by
    apply Set.Subset.antisymm
    · rintro _ ⟨z, hz, rfl⟩
      exact hMapT g z hz
    · intro z hz
      exact ⟨g⁻¹ • z, hMapT g⁻¹ z hz, smul_inv_smul g z⟩
  let E (i : s × G) : Set (Torus basis) :=
    {A.smulHomeomorph i.2 (i.1.val.start : Torus basis), A.smulHomeomorph i.2 (i.1.val.finish : Torus basis)}
  have hE : (⋃ i, E i).Finite := finite_iUnion fun _ => (finite_singleton _).insert _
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
        (torusSegmentPath basis i.1.val.start i.1.val.finish t)) ∈ A.regularOrbitLocus
      rw [A.torusOrbitProjection_affine]
      exact (hRegular _ i.1.property).2 t hi
    have hEnd : t = 0 ∨ t = 1 := by
      by_contra! h
      exact ht ⟨lt_of_le_of_ne bot_le h.1.symm, lt_of_le_of_ne le_top h.2⟩
    rcases hEnd with rfl | rfl
    · exact Or.inl (congrArg (A.smulHomeomorph i.2) (torusSegmentPath basis i.1.val.start i.1.val.finish).source)
    · exact Or.inr (congrArg (A.smulHomeomorph i.2) (torusSegmentPath basis i.1.val.start i.1.val.finish).target)
  have hNull : μ (S \ q ⁻¹' A.regularOrbitLocus) = 0 :=
    measure_mono_null hNonRegular (hE.countable.measure_zero (μH[1] : Measure (Torus basis)))
  have hMeasure : μ.restrict S = μ.restrict T := by
    have hAE : ∀ᵐ z ∂μ, z ∉ S \ q ⁻¹' A.regularOrbitLocus := ae_iff.mpr (by
      simp only [not_not]
      exact hNull)
    apply Measure.restrict_congr_set
    filter_upwards [hAE] with z hz
    exact propext ⟨fun h => ⟨h, not_not.mp (fun h' => hz ⟨h, h'⟩)⟩, And.left⟩
  have hProj : q '' T = (⋃ P ∈ s, q '' P.carrier) ∩ A.regularOrbitLocus := by
    rw [show T = S ∩ q ⁻¹' A.regularOrbitLocus from rfl, image_inter_preimage]
    congr 1
    ext z
    constructor
    · rintro ⟨x, hx, rfl⟩
      obtain ⟨P, hP, hX⟩ := mem_iUnion₂.mp hx
      obtain ⟨g, y, hy, rfl⟩ := mem_iUnion.mp hX
      exact mem_iUnion₂.mpr ⟨P, hP, y, hy, (A.torusOrbitProjection_affine g y).symm⟩
    · intro hz
      obtain ⟨P, hP, y, hy, rfl⟩ := mem_iUnion₂.mp hz
      refine ⟨y, mem_iUnion₂.mpr ⟨P, hP, mem_iUnion.mpr ⟨1, y, hy, one_smul G y⟩⟩, rfl⟩
  refine ⟨s, hx, ?_, ?_⟩
  · exact (MeasurableSet.biUnion s.countable_toSet fun P _ =>
      ((isCompact_range (torusSegmentPath basis P.start P.finish).continuous).image
        (continuous_torusOrbitProjection G basis)).isClosed.measurableSet).inter
      A.isOpen_regularOrbitLocus.measurableSet
  · unfold relativePolyhedralVariation
    rw [hx, A.torusPolyhedralModTwoVariation_relativeTransfer_sum_of_aeDisjoint s hInj hDis]
    change A.normalizedOrbitMeasure (μ.restrict S) = _
    rw [hMeasure, A.normalizedOrbitMeasure_hausdorff_restrict T hTm hStable
      (fun z hz => (A.mem_regularOrbitLocus_torusOrbitProjection_iff z).mp hz.2), hProj]

/-- A reduced relative polyhedral transfer has zero length over the singular orbits. -/
theorem torusPolyhedralModTwoVariation_relativeTransfer_singular_eq_zero
    (hEffective : ∀ g : G, A.linear g = 1 → A.translation g = 0 → g = 1)
    (x : A.RelativePolyhedralOneChains) :
    letI := A.torusMulAction
    letI := A.orbitMetric
    torusPolyhedralModTwoVariation (A.relativePolyhedralTransferOne x)
      (torusOrbitProjection G basis ⁻¹' A.regularOrbitLocus)ᶜ = 0 := by
  let _ := A.torusMulAction
  let _ := A.orbitMetric
  obtain ⟨s, _, hD, hVar⟩ := A.exists_relativePolyhedralVariation_eq_hausdorff_restrict hEffective x
  let D := (⋃ P ∈ s, torusOrbitProjection G basis '' P.carrier) ∩ A.regularOrbitLocus
  let μ := torusPolyhedralModTwoVariation (A.relativePolyhedralTransferOne x)
  have hReg : MeasurableSet A.regularOrbitLocus := A.isOpen_regularOrbitLocus.measurableSet
  have hNull : A.normalizedOrbitMeasure μ A.regularOrbitLocusᶜ = 0 := by
    change A.relativePolyhedralVariation x A.regularOrbitLocusᶜ = 0
    rw [hVar, Measure.restrict_apply hReg.compl]
    exact measure_mono_null (show A.regularOrbitLocusᶜ ∩ D ⊆ ∅ from fun _ hx => (hx.1 hx.2.2).elim)
      measure_empty
  rw [A.normalizedOrbitMeasure_apply μ _ hReg.compl, preimage_compl, div_eq_mul_inv] at hNull
  exact (mul_eq_zero.mp hNull).resolve_right (ENNReal.inv_ne_zero.mpr (ENNReal.natCast_ne_top _))

end MinMax.FlatTorus.AffineTorusAction
