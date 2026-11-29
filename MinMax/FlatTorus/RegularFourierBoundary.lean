import MinMax.FlatTorus.FourierGraphOrientation
import MinMax.FlatTorus.LatticeGraphArcLength
import MinMax.FlatTorus.RegularFourierLoops

/-!
# The boundary measure of a regular Fourier sublevel

Local graph measures have the unit boundary tangent as density with
respect to arc length. The graph neighborhoods cover the compact zero
level and identify the global vector measure, including its variation.
-/

namespace MinMax.FlatTorus

open Filter MeasureTheory Set
open scoped ENNReal NNReal Topology

variable {basis : LatticeBasis} {P : LatticePolygon basis}

private theorem restrict_eq_zero_of_variation_eq_zero {X : Type*} [MeasurableSpace X]
    {V : VectorMeasure X Plane} {s : Set X} (hs : MeasurableSet s) (h : V.variation s = 0) :
    V.restrict s = 0 := by
  apply VectorMeasure.ext
  intro A hA
  rw [VectorMeasure.restrict_apply _ hs hA]
  have hz := measure_mono_null (μ := V.variation) (inter_subset_right : A ∩ s ⊆ s) h
  simpa [hz] using V.enorm_measure_le_variation (A ∩ s)

namespace LatticeGraphPatch

set_option maxHeartbeats 500000 in
/-- On a regular boundary graph the vector measure is signed unit tangent times length. -/
theorem vectorMeasure_eq_withDensity_boundaryTangent
    (p : LatticeGraphPatch basis) (f : P.continuousRealFourierSpace) (hReg : IsRegularFourierLevel f 0)
    {above below : Bool} (hm : p.multiplicity = latticeGraphBoundaryMultiplicity basis p.swapAxes above below)
    (hSides : ∀ z ∈ Icc (p.left, -p.radius) (p.right, p.radius),
      let Q := latticeGraphChart basis p.swapAxes p.graph
      (f.val (Q z) = 0 ↔ z.2 = 0) ∧
      (f.val (Q z) < 0 ↔ (0 < z.2 ∧ above = true) ∨ (z.2 < 0 ∧ below = true))) :
    p.vectorMeasure = ((μH[1] : Measure (Torus basis)).restrict (p.curve '' Icc p.left p.right)).withDensityᵥ
      (fun q => -fourierTangentField f 0 q) := by
  let w := latticeGraphVelocity basis p.swapAxes p.graph
  let v (t : ℝ) := (p.multiplicity : ℝ) • w t
  let μ := (volume : Measure ℝ).restrict (Icc p.left p.right)
  let T (q : Torus basis) := -fourierTangentField f 0 q
  have hw : Measurable w := (latticePlaneLift basis p.swapAxes).continuous.measurable.comp
    (measurable_const.prodMk (measurable_deriv p.graph))
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (continuousOn_latticeGraphVelocity basis p.swapAxes p.contDiffAt_graph)
  have hW : Integrable w μ := Integrable.of_bound hw.aestronglyMeasurable C
    ((ae_restrict_mem measurableSet_Icc).mono fun t ht => hC t ht)
  have hV : Integrable v μ := by
    change Integrable ((p.multiplicity : ℝ) • w) μ
    exact hW.smul (p.multiplicity : ℝ)
  let ν := (μ.withDensity fun t => ‖w t‖ₑ).map p.curve
  have hν : ν = (μH[1] : Measure (Torus basis)).restrict (p.curve '' Icc p.left p.right) :=
    p.map_graphSpeed_eq_hausdorff
  let _ : IsFiniteMeasure (μ.withDensity fun t => ‖w t‖ₑ) := isFiniteMeasure_withDensity hW.2.ne
  let _ : IsFiniteMeasure ν := Measure.isFiniteMeasure_map _ _
  have hT : Integrable T ν := Integrable.of_bound (continuous_fourierTangentField f hReg).neg.aestronglyMeasurable
    1 (Eventually.of_forall fun q => by simpa only [T, norm_neg] using norm_fourierTangentField_le f hReg q)
  have hInt : ∀ᵐ t ∂μ, t ∈ Ioo p.left p.right := by
    change ∀ᵐ t ∂(volume : Measure ℝ).restrict (Icc p.left p.right), t ∈ Ioo p.left p.right
    rw [← Measure.restrict_congr_set (Ioo_ae_eq_Icc (μ := (volume : Measure ℝ)))]
    exact ae_restrict_mem measurableSet_Ioo
  have hPoint : ∀ᵐ t ∂μ, v t = ‖w t‖ • T (p.curve t) := hInt.mono fun _ ht =>
    (p.smul_velocity_eq_speed_smul_boundaryTangent f hReg hm hSides ht).2
  rw [← hν]
  exact map_withDensityVector_eq_withDensity_lengthMeasure_of_velocity p.measurable_curve hV hw.nnnorm hT hPoint

end LatticeGraphPatch

set_option maxHeartbeats 600000 in
private theorem exists_restrict_fourierBoundary_eq_withDensity_of_regular
    (f : P.continuousRealFourierSpace) (hReg : IsRegularFourierLevel f 0)
    {q : Torus basis} (hq : f.val q = 0) :
    ∃ U : Set (Torus basis), IsOpen U ∧ q ∈ U ∧ (P.fourierBoundaryVectorMeasure f).restrict U =
      ((((μH[1] : Measure (Torus basis)).restrict {x | f.val x = 0}).withDensityᵥ
        (fun x => -fourierTangentField f 0 x))).restrict U := by
  obtain ⟨sw, _, _, _, _, hg, hcell, hpoint, hnear⟩ := exists_fourierLevel_latticeGraph f hq (hReg q hq)
  obtain ⟨g, u, v, t, above, below, huv, ht, hgm, hm, hg', hInj, hOpen, hqU, hSides, hFormula⟩ :=
    P.fourierBoundaryCurrent_locally_graphIntegral_of_graph f sw hg hcell hpoint hnear
  let m := latticeGraphBoundaryMultiplicity basis sw above below
  let p : LatticeGraphPatch basis := ⟨sw, g, u, v, t, m, huv, ht, hgm, hm, hg', hInj, hOpen⟩
  let H := {x : Torus basis | f.val x = 0}
  let ν := (μH[1] : Measure (Torus basis))
  let T (x : Torus basis) := -fourierTangentField f 0 x
  refine ⟨p.neighborhood, hOpen, hqU, ?_⟩
  rw [p.restrict_fourierBoundaryVectorMeasure_eq_of_current P f hFormula,
    p.vectorMeasure_eq_withDensity_boundaryTangent f hReg rfl hSides]
  have hH : MeasurableSet H := (isClosed_eq f.val.continuous continuous_const).measurableSet
  have hZ : p.curve '' Icc p.left p.right ⊆ H := by
    rintro _ ⟨a, ha, rfl⟩
    exact ((hSides (a, 0) ⟨⟨ha.1, neg_nonpos.mpr ht.le⟩, ⟨ha.2, ht.le⟩⟩).1).mpr rfl
  let _ : IsFiniteMeasure (ν.restrict H) := ⟨by
    rw [Measure.restrict_apply MeasurableSet.univ, univ_inter]
    exact measure_hausdorff_regularFourierLevel_lt_top f hReg⟩
  let _ : IsFiniteMeasure (ν.restrict (p.curve '' Icc p.left p.right)) :=
    isFiniteMeasure_of_le _ (Measure.restrict_mono hZ le_rfl)
  have hMeas : AEStronglyMeasurable T ν := (continuous_fourierTangentField f hReg).neg.aestronglyMeasurable
  have hB (x : Torus basis) : ‖T x‖ ≤ 1 := by
    simpa only [T, norm_neg] using norm_fourierTangentField_le f hReg x
  have hTG : Integrable T (ν.restrict (p.curve '' Icc p.left p.right)) :=
    Integrable.of_bound (hMeas.mono_measure Measure.restrict_le_self) 1 (Eventually.of_forall hB)
  have hTH : Integrable T (ν.restrict H) :=
    Integrable.of_bound (hMeas.mono_measure Measure.restrict_le_self) 1 (Eventually.of_forall hB)
  have hSets : p.neighborhood ∩ (p.curve '' Icc p.left p.right) = p.neighborhood ∩ H := by
    apply subset_antisymm (inter_subset_inter_right _ hZ)
    rintro y ⟨⟨⟨a, b⟩, ⟨ha, hb⟩, rfl⟩, hy⟩
    have hData := hSides (a, b) ⟨⟨ha.1.le, hb.1.le⟩, ⟨ha.2.le, hb.2.le⟩⟩
    have hzero : b = 0 := hData.1.mp hy
    refine ⟨⟨(a, b), ⟨ha, hb⟩, rfl⟩, a, ⟨ha.1.le, ha.2.le⟩, ?_⟩
    change latticeGraphChart basis sw g (a, 0) = latticeGraphChart basis sw g (a, b)
    rw [hzero]
  have hU : MeasurableSet p.neighborhood := hOpen.measurableSet
  change ((ν.restrict (p.curve '' Icc p.left p.right)).withDensityᵥ T).restrict p.neighborhood =
    ((ν.restrict H).withDensityᵥ T).restrict p.neighborhood
  rw [restrict_withDensityVector hTG hU, restrict_withDensityVector hTH hU,
    Measure.restrict_restrict hU, Measure.restrict_restrict hU, hSets]

set_option maxHeartbeats 900000 in
/-- The boundary of a regular Fourier sublevel is unit tangent times length on the zero level. -/
theorem fourierBoundaryVectorMeasure_eq_withDensity_regularLevel
    (f : P.continuousRealFourierSpace) (hReg : IsRegularFourierLevel f 0) :
    P.fourierBoundaryVectorMeasure f =
      ((μH[1] : Measure (Torus basis)).restrict {x | f.val x = 0}).withDensityᵥ
        (fun x => -fourierTangentField f 0 x) := by
  classical
  let H := {q : Torus basis | f.val q = 0}
  let ν := (μH[1] : Measure (Torus basis)).restrict H
  let T (x : Torus basis) := -fourierTangentField f 0 x
  let V := P.fourierBoundaryVectorMeasure f
  let W := ν.withDensityᵥ T
  let D := V - W
  have hClosed : IsClosed H := isClosed_eq f.val.continuous continuous_const
  have hH : MeasurableSet H := hClosed.measurableSet
  let _ : IsFiniteMeasure ν := ⟨by
    rw [Measure.restrict_apply MeasurableSet.univ, univ_inter]
    exact measure_hausdorff_regularFourierLevel_lt_top f hReg⟩
  have hT : Integrable T ν := Integrable.of_bound (continuous_fourierTangentField f hReg).neg.aestronglyMeasurable
    1 (Eventually.of_forall fun q => by simpa only [T, norm_neg] using norm_fourierTangentField_le f hReg q)
  have hLocal (x : H) := exists_restrict_fourierBoundary_eq_withDensity_of_regular f hReg x.property
  choose U hOpen hx hEq using hLocal
  obtain ⟨S, hS⟩ := hClosed.isCompact.elim_finite_subcover U hOpen
    (fun x hx' => mem_iUnion.mpr ⟨⟨x, hx'⟩, hx ⟨x, hx'⟩⟩)
  have hNull (A : Set (Torus basis)) (hA : MeasurableSet A) (he : V.restrict A = W.restrict A) :
      D.variation A = 0 := by
    have hz : D.restrict A = 0 := by
      apply VectorMeasure.ext
      intro B hB
      have eq := congrArg (fun R : VectorMeasure (Torus basis) Plane => R B) he
      rw [VectorMeasure.restrict_apply _ hA hB, VectorMeasure.restrict_apply _ hA hB] at eq
      rw [VectorMeasure.restrict_apply _ hA hB]
      change V (B ∩ A) - W (B ∩ A) = 0
      rw [eq, sub_self]
    have h := congrArg (fun R : VectorMeasure (Torus basis) Plane => R.variation univ) hz
    simpa [VectorMeasure.variation_restrict hA] using h
  have hZero : D.variation H = 0 := by
    refine le_antisymm ((measure_mono hS).trans ((measure_biUnion_finset_le S U).trans ?_)) bot_le
    simp only [hNull _ (hOpen _).measurableSet (hEq _), Finset.sum_const_zero, le_refl]
  have hComp : D.variation Hᶜ = 0 := by
    apply hNull _ hH.compl
    have hV : V.variation Hᶜ = 0 := by
      change (P.fourierBoundaryVectorMeasure f).variation {x | f.val x ≠ 0} = 0
      rw [P.variation_fourierBoundaryVectorMeasure]
      exact P.fourierPerimeterMeasure_nodal_compl f
    have hW : W.variation Hᶜ = 0 := by
      rw [Measure.variation_withDensityᵥ hT, withDensity_apply _ hH.compl,
        Measure.restrict_restrict hH.compl]
      simp [inter_comm]
    rw [restrict_eq_zero_of_variation_eq_zero hH.compl hV, restrict_eq_zero_of_variation_eq_zero hH.compl hW]
  have hTotal : D.variation univ = 0 := by
    rw [← measure_add_measure_compl hH, hZero, hComp, add_zero]
  apply sub_eq_zero.mp
  change D = 0
  simpa only [VectorMeasure.restrict_univ] using restrict_eq_zero_of_variation_eq_zero MeasurableSet.univ hTotal

/-- The perimeter of a regular Fourier sublevel is Hausdorff length on its zero level. -/
theorem variation_fourierBoundaryVectorMeasure_eq_hausdorff_regularLevel
    (f : P.continuousRealFourierSpace) (hReg : IsRegularFourierLevel f 0) :
    (P.fourierBoundaryVectorMeasure f).variation =
      (μH[1] : Measure (Torus basis)).restrict {x | f.val x = 0} := by
  let H := {x : Torus basis | f.val x = 0}
  let ν := (μH[1] : Measure (Torus basis)).restrict H
  let T (x : Torus basis) := -fourierTangentField f 0 x
  let _ : IsFiniteMeasure ν := ⟨by
    rw [Measure.restrict_apply MeasurableSet.univ, univ_inter]
    exact measure_hausdorff_regularFourierLevel_lt_top f hReg⟩
  have hT : Integrable T ν := Integrable.of_bound (continuous_fourierTangentField f hReg).neg.aestronglyMeasurable
    1 (Eventually.of_forall fun q => by simpa only [T, norm_neg] using norm_fourierTangentField_le f hReg q)
  have hNorm : (fun q => ‖T q‖ₑ) =ᵐ[ν] fun _ => (1 : ℝ≥0∞) := by
    have hH : MeasurableSet H := (isClosed_eq f.val.continuous continuous_const).measurableSet
    filter_upwards [ae_restrict_mem (μ := (μH[1] : Measure (Torus basis))) hH] with x hx
    change ‖-fourierTangentField f 0 x‖ₑ = 1
    rw [← ofReal_norm, norm_neg, norm_fourierTangentField_of_level f hReg hx, ENNReal.ofReal_one]
  rw [fourierBoundaryVectorMeasure_eq_withDensity_regularLevel f hReg]
  change (ν.withDensityᵥ T).variation = ν
  rw [Measure.variation_withDensityᵥ hT, withDensity_congr_ae hNorm]
  exact withDensity_one

end MinMax.FlatTorus
