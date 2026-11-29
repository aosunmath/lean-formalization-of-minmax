import MinMax.FlatTorus.TorusIndicatorLoopDecomposition

/-!
# Rectifiable carriers of finite indicator boundaries

The union of the simple loops in a mass-additive decomposition is a
measurable carrier with finite length. Equality with restricted length
is equivalent to pairwise length-null overlap of those loop ranges.
-/

namespace MinMax.FlatTorus

open Filter Function MeasureTheory Set Topology
open scoped ENNReal

variable {basis : LatticeBasis} {H : Set (Torus basis)}

/-- The variation of a mass-additive simple-loop representation is the sum
of length measures on the loop ranges. The union has finite length. -/
theorem SupportedLoopFamily.variation_carrier_data {D : SupportedLoopFamily H}
    {U : VectorMeasure (Torus basis) Plane} [IsFiniteMeasure U.variation]
    (hD : D.Represents U) (hMass : D.totalLength = U.variation.real univ) :
    let μ := (μH[1] : Measure (Torus basis))
    let S (j : D.Index) := range (D.loop j)
    MeasurableSet (⋃ j, S j) ∧ μ (⋃ j, S j) < ∞ ∧
      U.variation = Measure.sum (fun j => μ.restrict (S j)) ∧
      U.variation ≪ μ.restrict (⋃ j, S j) := by
  let μ := (μH[1] : Measure (Torus basis))
  let S (j : D.Index) := range (D.loop j)
  have hm (j : D.Index) : MeasurableSet (S j) :=
    (isCompact_range (D.loop j).continuous).isClosed.measurableSet
  have hVar (j : D.Index) : (D.loopMeasure j).variation = μ.restrict (S j) :=
    variation_torusPathVectorMeasure_eq_hausdorffMeasure _ _ _ (D.lipschitz j) (D.simple j)
  have hSum : U.variation = Measure.sum (fun j => μ.restrict (S j)) := by
    rw [D.variation_eq_sum_of_mass_additive hD hMass]
    simp only [hVar]
  refine ⟨MeasurableSet.iUnion hm, ?_, hSum, ?_⟩
  · have hMass' : U.variation univ = ∑' j, μ (S j) := by
      rw [hSum, Measure.sum_apply _ MeasurableSet.univ]
      simp only [Measure.restrict_apply MeasurableSet.univ, univ_inter]
    exact (measure_iUnion_le _).trans_lt (hMass'.symm.trans_lt (measure_lt_top _ _))
  · rw [hSum]
    refine Measure.absolutelyContinuous_sum_left fun j => ?_
    exact (Measure.restrict_mono_set μ (subset_iUnion S j)).absolutelyContinuous

/-- For a mass-additive simple-loop representation, pairwise length-null overlap
gives a multiplicity-one length carrier. -/
theorem SupportedLoopFamily.variation_eq_hausdorff_restrict_iUnion_of_aeDisjoint
    {D : SupportedLoopFamily H} {U : VectorMeasure (Torus basis) Plane} [IsFiniteMeasure U.variation]
    (hD : D.Represents U) (hMass : D.totalLength = U.variation.real univ)
    (hDisjoint : Pairwise (AEDisjoint (μH[1] : Measure (Torus basis)) on fun j => range (D.loop j))) :
    U.variation = (μH[1] : Measure (Torus basis)).restrict (⋃ j, range (D.loop j)) := by
  obtain ⟨_, _, hSum, _⟩ := D.variation_carrier_data hD hMass
  exact hSum.trans (Measure.restrict_iUnion_ae hDisjoint fun j =>
    (isCompact_range (D.loop j).continuous).isClosed.measurableSet.nullMeasurableSet).symm

/-- When the variation is dominated by length, distinct loops in any
mass-additive simple-loop representation have length-null overlap. -/
theorem SupportedLoopFamily.aeDisjoint_of_variation_le_hausdorff
    {D : SupportedLoopFamily H} {U : VectorMeasure (Torus basis) Plane} [IsFiniteMeasure U.variation]
    (hD : D.Represents U) (hMass : D.totalLength = U.variation.real univ)
    (hLength : U.variation ≤ (μH[1] : Measure (Torus basis))) :
    Pairwise (AEDisjoint (μH[1] : Measure (Torus basis)) on fun j => range (D.loop j)) := by
  classical
  let μ := (μH[1] : Measure (Torus basis))
  let S (j : D.Index) := range (D.loop j)
  obtain ⟨_, hFinite, hSum, _⟩ := D.variation_carrier_data hD hMass
  intro i j hij
  let E := S i ∩ S j
  change μ E = 0
  have hm (k : D.Index) : MeasurableSet (S k) :=
    (isCompact_range (D.loop k).continuous).isClosed.measurableSet
  have hE : MeasurableSet E := (hm i).inter (hm j)
  have hF : μ E ≠ ∞ := ((measure_mono (inter_subset_left.trans (subset_iUnion S i))).trans_lt hFinite).ne
  have hᵢ : μ.restrict (S i) E = μ E := by
    rw [Measure.restrict_apply hE, inter_eq_self_of_subset_left inter_subset_left]
  have hⱼ : μ.restrict (S j) E = μ E := by
    rw [Measure.restrict_apply hE, inter_eq_self_of_subset_left inter_subset_right]
  have hLe : μ E + μ E ≤ μ E := by
    refine le_trans ?_ (hLength E)
    calc
      μ E + μ E = μ.restrict (S i) E + μ.restrict (S j) E := by rw [hᵢ, hⱼ]
      _ ≤ U.variation E := by
        rw [hSum, Measure.sum_apply _ hE]
        simpa only [Finset.sum_pair hij] using
          (ENNReal.sum_le_tsum (f := fun k => μ.restrict (S k) E) {i, j})
  exact nonpos_iff_eq_zero.mp ((ENNReal.add_le_add_iff_left hF).mp (by simpa only [add_zero] using hLe))

/-- Any finite indicator boundary has a countably rectifiable, finite-length
carrier, and its variation is absolutely continuous with respect to length there. -/
theorem exists_rectifiable_carrier_of_areaIndicatorBoundary
    (f : IndicatorFilling (latticeArea basis)) (U : VectorMeasure (Torus basis) Plane)
    [IsFiniteMeasure U.variation]
    (hU : ∀ ω : SmoothTorusOneForm basis, areaDensityBoundary ω.val ω.property f.val =
      vectorMeasureOneFormEval U ω.val) :
    ∃ D : SupportedLoopFamily (univ : Set (Torus basis)), D.Represents U ∧
      D.totalLength = U.variation.real univ ∧
      MeasurableSet (⋃ j, range (D.loop j)) ∧
      (μH[1] : Measure (Torus basis)) (⋃ j, range (D.loop j)) < ∞ ∧
      U.variation ≪ (μH[1] : Measure (Torus basis)).restrict (⋃ j, range (D.loop j)) := by
  obtain ⟨D, hD, hMass⟩ := exists_mass_additive_simpleLoopFamily_of_areaIndicatorBoundary f U hU
  obtain ⟨hm, hFinite, _, hAC⟩ := D.variation_carrier_data hD hMass
  exact ⟨D, hD, hMass, hm, hFinite, hAC⟩

end MinMax.FlatTorus
