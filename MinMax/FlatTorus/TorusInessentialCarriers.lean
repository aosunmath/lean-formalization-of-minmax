import MinMax.FlatTorus.MeasuredArcInessential

/-!
# Common measurable carriers of inessential loop families

A measure-dominated family of simple loops is carried by an enlargement
of the reference carrier by a Hausdorff-null set. Countably many families
can use the same enlargement and hence the same canonical filling theory.
-/

namespace MinMax.FlatTorus

open Filter MeasureTheory Set
open scoped ENNReal

variable {basis : LatticeBasis}

/-- Transport a family to any carrier containing the image of each loop. -/
def SupportedLoopFamily.withCarrier {H S : Set (Torus basis)} (D : SupportedLoopFamily H)
    (hS : ∀ j, range (D.loop j) ⊆ S) : SupportedLoopFamily S where
  Index := D.Index
  countable := D.countable
  base := D.base
  loop := D.loop
  lipschitzBound := D.lipschitzBound
  lipschitz := D.lipschitz
  simple := D.simple
  supported := hS
  summableLength := D.summableLength

/-- Inessentiality for finite arc cycles depends only on restricted length. -/
theorem MeasuredArcInessential.congr_ae {H S : Set (Torus basis)} (hH : MeasuredArcInessential H)
    (hEq : S =ᵐ[(μH[1] : Measure (Torus basis))] H) : MeasuredArcInessential S := by
  intro U hU hBound hClosed
  rw [Measure.restrict_congr_set hEq] at hBound
  exact hH U hU hBound hClosed

/-- A component of a mass-additive family has a length-null image
outside any measurable carrier of the represented variation. -/
theorem SupportedLoopFamily.loopRange_sdiff_length_eq_zero
    {H S : Set (Torus basis)} {D : SupportedLoopFamily H} {U : VectorMeasure (Torus basis) Plane}
    (hD : D.Represents U) (hMass : D.totalLength = U.variation.real univ)
    (hS : MeasurableSet S) (hAC : U.variation ≪ (μH[1] : Measure (Torus basis)).restrict S)
    (j : D.Index) : (μH[1] : Measure (Torus basis)) (range (D.loop j) \ S) = 0 := by
  let μ := (μH[1] : Measure (Torus basis))
  have hVar : (D.loopMeasure j).variation = μ.restrict (range (D.loop j)) :=
    variation_torusPathVectorMeasure_eq_hausdorffMeasure _ _ _ (D.lipschitz j) (D.simple j)
  have hLe : (D.loopMeasure j).variation ≤ U.variation := by
    rw [D.variation_eq_sum_of_mass_additive hD hMass]
    exact Measure.le_sum (fun k => (D.loopMeasure k).variation) j
  have hZero : (μ.restrict S) Sᶜ = 0 := by simp [Measure.restrict_apply hS.compl]
  have hz := (hLe.absolutelyContinuous.trans hAC) hZero
  rwa [hVar, Measure.restrict_apply hS.compl, inter_comm] at hz

/-- Countably many mass-additive families carried in measure by a finite
inessential carrier can all be represented on one measurable enlargement
of that carrier of the same length. -/
theorem exists_common_inessentialCarrier_of_mass_additive_families
    {ι : Type*} [Countable ι] {S : Set (Torus basis)} (hS : MeasurableSet S)
    (hLength : (μH[1] : Measure (Torus basis)) S < ∞) (hI : MeasuredArcInessential S)
    {H : ι → Set (Torus basis)} (D : ∀ i, SupportedLoopFamily (H i))
    (U : ι → VectorMeasure (Torus basis) Plane) [∀ i, IsFiniteMeasure (U i).variation]
    (hD : ∀ i, (D i).Represents (U i)) (hMass : ∀ i, (D i).totalLength = (U i).variation.real univ)
    (hAC : ∀ i, (U i).variation ≪ (μH[1] : Measure (Torus basis)).restrict S) :
    ∃ S' : Set (Torus basis), MeasurableSet S' ∧ S ⊆ S' ∧
      S' =ᵐ[(μH[1] : Measure (Torus basis))] S ∧ (μH[1] : Measure (Torus basis)) S' < ∞ ∧
      MeasuredArcInessential S' ∧ ∀ i, ∃ E : SupportedLoopFamily S',
        E.Represents (U i) ∧ E.totalLength = (U i).variation.real univ := by
  let J := Σ i, (D i).Index
  let C (j : J) := range ((D j.1).loop j.2)
  have hC (j : J) : MeasurableSet (C j) := (isCompact_range ((D j.1).loop j.2).continuous).isClosed.measurableSet
  let μ := (μH[1] : Measure (Torus basis))
  have hNull (j : J) : μ (C j \ S) = 0 :=
    (D j.1).loopRange_sdiff_length_eq_zero (hD j.1) (hMass j.1) hS (hAC j.1) j.2
  let S' := S ∪ ⋃ j, C j
  have hSub : S ⊆ S' := subset_union_left
  have hEq : S' =ᵐ[μ] S := by
    apply ae_eq_set.mpr
    refine ⟨?_, by simp [sdiff_eq_empty.mpr hSub]⟩
    apply measure_mono_null (t := ⋃ j, C j \ S) _ (measure_iUnion_null hNull)
    rintro q ⟨hq | hq, hNot⟩
    · exact (hNot hq).elim
    · obtain ⟨j, hqj⟩ := mem_iUnion.mp hq
      exact mem_iUnion.mpr ⟨j, hqj, hNot⟩
  refine ⟨S', hS.union (MeasurableSet.iUnion hC), hSub, hEq, ?_, hI.congr_ae hEq, ?_⟩
  · change μ S' < ∞
    rwa [measure_congr hEq]
  · intro i
    exact ⟨(D i).withCarrier (fun j => (subset_iUnion C ⟨i, j⟩).trans subset_union_right),
      hD i, hMass i⟩

end MinMax.FlatTorus
