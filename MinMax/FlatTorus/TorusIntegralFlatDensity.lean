import MinMax.FlatTorus.TorusArcIntegerWeightApproximation
import MinMax.FlatTorus.TorusIntegerRectifiableRestrictions
import MinMax.FlatTorus.TorusIntegralFlatArcApproximation
import MinMax.FlatTorus.TorusIntegralFlatFillingApproximation
import MinMax.VolumeSpectrum.UnitIntervalIntegerApproximation

/-! # Polyhedral density in the mass-defined torus flat seminorm -/

namespace MinMax.FlatTorus

open Filter Function MeasureTheory Set Topology UniformSpace unitInterval

variable {basis : LatticeBasis}

attribute [local instance] torusAmbientPolyhedralFlatGroup torusIntegralFlatOneMetric

private noncomputable def rectifiableClass (basis : LatticeBasis) :
    torusIntegerRectifiableOneMeasures basis →+ TorusIntegralFlatOneModTwo basis :=
  (QuotientAddGroup.mk' (torusEvenFlatPresentationRelations basis)).comp
    (AddMonoidHom.inl (torusIntegerRectifiableOneMeasures basis) (torusIntegerAreaDensities basis))

private noncomputable def polyhedralClosure (basis : LatticeBasis) :
    AddSubgroup (TorusIntegralFlatOneModTwo basis) :=
  (torusPolyhedralToIntegralFlatOne basis).range.topologicalClosure

private theorem rectifiableClass_dist_le (R Q : torusIntegerRectifiableOneMeasures basis) :
    dist (rectifiableClass basis R) (rectifiableClass basis Q) ≤ (R.val - Q.val).variation.real univ := by
  rw [dist_eq_norm, ← (rectifiableClass basis).map_sub]
  have h := norm_torusIntegralFlatOne_mk_le ((R - Q, 0) : TorusIntegerFlatPresentation basis)
  change ‖rectifiableClass basis (R - Q)‖ ≤ (R.val - Q.val).variation.real univ +
    ‖(0 : Lp ℝ 1 (latticeArea basis))‖ at h
  rwa [norm_zero, add_zero] at h

private theorem rectifiableClass_mem_polyhedralClosure_of_mem_arcSpan
    (R : torusIntegerRectifiableOneMeasures basis) (hR : R.val ∈ torusEmbeddedArcMeasures basis) :
    rectifiableClass basis R ∈ polyhedralClosure basis := by
  let H := (polyhedralClosure basis).comap (rectifiableClass basis)
  let incl := (torusIntegerRectifiableOneMeasures basis).subtype
  have hSub : torusEmbeddedArcMeasures basis ≤ H.map incl := by
    apply (AddSubgroup.closure_le _).mpr
    rintro _ ⟨γ, rfl⟩
    let V := torusPathVectorMeasure γ.initialLift γ.path γ.projects
    let U : torusIntegerRectifiableOneMeasures basis :=
      ⟨V, torusEmbeddedArcMeasures_le_integerRectifiable (AddSubgroup.subset_closure ⟨γ, rfl⟩)⟩
    refine ⟨U, ?_, rfl⟩
    change rectifiableClass basis U ∈ polyhedralClosure basis
    exact ((torusPolyhedralToIntegralFlatOne basis).range.isClosed_topologicalClosure).mem_of_tendsto
      (tendsto_torusIntegralFlatOne_dyadic γ.path γ.initialLift γ.projects γ.lipschitz U rfl)
      (Eventually.of_forall fun n => (torusPolyhedralToIntegralFlatOne basis).range.le_topologicalClosure
        ⟨_, rfl⟩)
  obtain ⟨U, hU, he⟩ := hSub hR
  have hEq : U = R := Subtype.ext he
  exact hEq ▸ hU

private theorem rectifiableClass_mem_polyhedralClosure_of_arc
    (R : TorusIntegerRectifiableOne basis) (γ : EmbeddedTorusArc basis)
    (hR : R.carrier ⊆ range γ.path) :
    rectifiableClass basis R.toRectifiableMeasure ∈ polyhedralClosure basis := by
  let V := torusPathVectorMeasure γ.initialLift γ.path γ.projects
  let μ := torusArcParameterVariation γ.initialLift γ.path γ.projects
  let _ : IsFiniteMeasure μ :=
    isFiniteMeasure_torusArcParameterVariation γ.initialLift γ.path γ.projects γ.lipschitz γ.injective
  let _ : NullSingletonClass μ :=
    nullSingletonClass_torusArcParameterVariation γ.initialLift γ.path γ.projects γ.lipschitz γ.injective
  have hν : V.variation = (μH[1] : Measure (Torus basis)).restrict (range γ.path) :=
    variation_torusPathVectorMeasure_eq_hausdorffMeasure γ.initialLift γ.path γ.projects γ.lipschitz γ.injective.injOn
  obtain ⟨v, hv, hvI, hvD, hvU⟩ := exists_unit_torusArc_polar γ
  obtain ⟨m, hm, hmI, hmD, _⟩ :=
    R.exists_integerMultiplicity_on_superset hR (γ.isTorusRectifiableOrientation_of_polar hv hvU hvI hvD)
  rw [← hν] at hmI hmD
  have hInt : Integrable (fun q => (m q : ℝ)) V.variation := by
    apply (integrable_norm_iff ((measurable_of_countable (fun k : ℤ => (k : ℝ))).comp hm).aestronglyMeasurable).mp
    exact hmI.norm.congr (Eventually.of_forall fun q => by
      change ‖(m q : ℝ) • v q‖ = ‖(m q : ℝ)‖
      rw [norm_smul, hvU, mul_one])
  have hInt' : Integrable (fun t => (m (γ.path t) : ℝ)) μ :=
    (γ.path.continuous.isClosedEmbedding γ.injective).measurableEmbedding.integrable_map_iff.mp
      (γ.map_torusArcParameterVariation.symm ▸ hInt)
  have hClosed : IsClosed (polyhedralClosure basis : Set (TorusIntegralFlatOneModTwo basis)) :=
    AddSubgroup.isClosed_topologicalClosure _
  apply hClosed.closure_eq ▸ Metric.mem_closure_iff.mpr ?_
  intro ε hε
  obtain ⟨K, T, hT, hStep, hNear⟩ := exists_unitInterval_step_integral_abs_sub_lt μ (m ∘ γ.path)
    (hm.comp γ.path.continuous.measurable) hInt' hε
  obtain ⟨U, hU, hMass⟩ := exists_embeddedArcMeasure_variation_sub_lt γ hvI hvD hvU hmI
    (fun k _ => ⟨hT k, hStep k⟩) hNear
  let Q : torusIntegerRectifiableOneMeasures basis := ⟨U, torusEmbeddedArcMeasures_le_integerRectifiable hU⟩
  refine ⟨rectifiableClass basis Q, rectifiableClass_mem_polyhedralClosure_of_mem_arcSpan Q hU,
    (rectifiableClass_dist_le R.toRectifiableMeasure Q).trans_lt ?_⟩
  change (R.toVectorMeasure - U).variation.real univ < ε
  rwa [hmD] at hMass

private theorem rectifiableClass_mem_polyhedralClosure (R : torusIntegerRectifiableOneMeasures basis) :
    rectifiableClass basis R ∈ polyhedralClosure basis := by
  obtain ⟨P, hP⟩ := R.property
  have hClosed : IsClosed (polyhedralClosure basis : Set (TorusIntegralFlatOneModTwo basis)) :=
    AddSubgroup.isClosed_topologicalClosure _
  apply hClosed.closure_eq ▸ Metric.mem_closure_iff.mpr ?_
  intro ε hε
  obtain ⟨N, γ, Pj, Q, hChart, hQ, hSum⟩ := P.exists_finite_arcChart_decomposition hε
  let U : torusIntegerRectifiableOneMeasures basis := ∑ j ∈ Finset.range N, (Pj j).toRectifiableMeasure
  have hU : rectifiableClass basis U ∈ polyhedralClosure basis := by
    rw [show U = _ from rfl, map_sum]
    exact (polyhedralClosure basis).sum_mem fun j _ =>
      rectifiableClass_mem_polyhedralClosure_of_arc (Pj j) (γ j) (hChart j)
  refine ⟨rectifiableClass basis U, hU, (rectifiableClass_dist_le R U).trans_lt ?_⟩
  have h : R.val = U.val + Q.toVectorMeasure := by
    rw [← hP, show U.val = ∑ j ∈ Finset.range N, (Pj j).toVectorMeasure from
      map_sum (torusIntegerRectifiableOneMeasures basis).subtype _ _]
    exact hSum
  rw [h, add_sub_cancel_left]
  exact hQ

/-- Polyhedral chains are dense among the mod-two integral-flat
presentations for the mass-defined flat seminorm. -/
theorem denseRange_torusPolyhedralToIntegralFlatOne :
    DenseRange (torusPolyhedralToIntegralFlatOne basis) := by
  apply dense_iff_closure_eq.mpr
  apply eq_univ_of_forall
  intro x
  change x ∈ polyhedralClosure basis
  obtain ⟨⟨R, u⟩, rfl⟩ := QuotientAddGroup.mk_surjective x
  have hU : torusIntegerDensityIntegralFlatBoundary basis u ∈ polyhedralClosure basis := by
    apply Metric.mem_closure_iff.mpr
    intro ε hε
    obtain ⟨y, hy⟩ := exists_polyhedral_near_torusIntegerDensityIntegralFlatBoundary u hε
    exact ⟨_, ⟨y, rfl⟩, hy⟩
  have he : ((QuotientAddGroup.mk (R, u)) : TorusIntegralFlatOneModTwo basis) =
      rectifiableClass basis R + torusIntegerDensityIntegralFlatBoundary basis u := by
    change (QuotientAddGroup.mk' _) (R, u) = (QuotientAddGroup.mk' _) (R, 0) + (QuotientAddGroup.mk' _) (0, u)
    rw [← map_add]
    congr 1
    exact (Prod.ext (add_zero R) (zero_add u)).symm
  rw [he]
  exact (polyhedralClosure basis).add_mem (rectifiableClass_mem_polyhedralClosure R) hU

/-- The comparison preserves the intrinsic flat seminorm on all integral-flat
presentations. -/
theorem isometry_torusIntegralFlatOneAmbientComparison :
    Isometry (torusIntegralFlatOneAmbientComparison basis) := by
  let A := torusIntegralFlatOneAmbientComparison basis
  have hLip : LipschitzWith 1 A := LipschitzWith.of_dist_le_mul fun x y => by
    rw [NNReal.coe_one, one_mul, dist_eq_norm, dist_eq_norm, ← A.map_sub]
    exact norm_torusIntegralFlatOneAmbientComparison_le (x - y)
  have hNorm (x : TorusIntegralFlatOneModTwo basis) : ‖A x‖ = ‖x‖ :=
    isClosed_property denseRange_torusPolyhedralToIntegralFlatOne
      (p := fun z => ‖A z‖ = ‖z‖) (isClosed_eq hLip.continuous.norm continuous_norm)
      (fun y => by
        change ‖torusIntegralFlatOneAmbientComparison basis (torusPolyhedralToIntegralFlatOne basis y)‖ =
          ‖torusPolyhedralToIntegralFlatOne basis y‖
        rw [torusIntegralFlatOneAmbientComparison_polyhedral, Completion.norm_coe]
        exact (sInf_torusIntegralFlatOneCosts_polyhedral y).symm) x
  apply Isometry.of_dist_eq
  intro x y
  rw [dist_eq_norm, dist_eq_norm, ← A.map_sub]
  exact hNorm (x - y)

theorem isometry_torusIntegralFlatOneAmbientCompletion :
    Isometry (Completion.extension (torusIntegralFlatOneAmbientComparison basis)) :=
  isometry_torusIntegralFlatOneAmbientComparison.completion_extension

/-- Completing the mass-defined integral-flat presentations gives the ambient
flat chain space used in the torus width formalization. -/
theorem bijective_torusIntegralFlatOneAmbientCompletion :
    Bijective (Completion.extension (torusIntegralFlatOneAmbientComparison basis)) := by
  let A := torusIntegralFlatOneAmbientComparison basis
  let hA := isometry_torusIntegralFlatOneAmbientComparison (basis := basis)
  let E := Completion.extension A
  have hE : Isometry E := isometry_torusIntegralFlatOneAmbientCompletion
  have hClosed : IsClosed (range E) := hE.isClosedEmbedding.isClosed_range
  have hSub : range (fun x : TorusPolyhedralOneChainsModTwo basis => (x : TorusAmbientFlatChains basis)) ⊆
      range E := by
    rintro _ ⟨x, rfl⟩
    refine ⟨(torusPolyhedralToIntegralFlatOne basis x : Completion (TorusIntegralFlatOneModTwo basis)), ?_⟩
    rw [show E = Completion.extension A from rfl, Completion.extension_coe hA.uniformContinuous]
    exact torusIntegralFlatOneAmbientComparison_polyhedral x
  have hAll := closure_minimal hSub hClosed
  rw [Completion.denseRange_coe.closure_eq] at hAll
  exact ⟨hE.injective, fun x => hAll (mem_univ x)⟩

end MinMax.FlatTorus
