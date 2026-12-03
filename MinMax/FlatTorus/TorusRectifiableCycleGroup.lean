import MinMax.FlatTorus.TorusRectifiableCycleLoopDecomposition

/-! # Oriented integer rectifiable cycles carried by a torus set -/

namespace MinMax.FlatTorus

open MeasureTheory Set

variable {basis : LatticeBasis}

/-- The integer rectifiable torus cycles whose variation is concentrated
on a reference Hausdorff carrier. -/
def torusRectifiableCyclesOn (basis : LatticeBasis) (S : Set (Torus basis)) :
    AddSubgroup (VectorMeasure (Torus basis) Plane) where
  carrier := {U | U ∈ torusIntegerRectifiableOneMeasures basis ∧ HasTorusFiniteOrientedBoundary U 0 ∧
    U.variation ≪ (μH[1] : Measure (Torus basis)).restrict S}
  zero_mem' := by
    refine ⟨(torusIntegerRectifiableOneMeasures basis).zero_mem, ?_, ?_⟩
    · intro ψ _
      simp only [map_zero, vectorMeasureOneFormEval_zero]
    · rw [VectorMeasure.variation_zero]
      intro _ _
      simp
  add_mem' := by
    rintro U V ⟨hU, hUb, hUs⟩ ⟨hV, hVb, hVs⟩
    refine ⟨add_mem hU hV, ?_, VectorMeasure.variation_add_le.absolutelyContinuous.trans (hUs.add_left hVs)⟩
    let _ : IsFiniteMeasure U.variation := by
      obtain ⟨R, hR⟩ := hU
      rw [← hR]
      infer_instance
    let _ : IsFiniteMeasure V.variation := by
      obtain ⟨R, hR⟩ := hV
      rw [← hR]
      infer_instance
    intro ψ hψ
    let ω : ContinuousOneForm basis := ⟨testDerivative ψ, continuous_testDerivative hψ⟩
    change vectorMeasureOneFormEval (U + V) ω = _
    rw [vectorMeasureOneFormEval_add _ _ ω.continuous.measurable ω.norm_coe_le_norm]
    change vectorMeasureOneFormEval U (testDerivative ψ) + vectorMeasureOneFormEval V (testDerivative ψ) = _
    rw [hUb ψ hψ, hVb ψ hψ, map_zero, add_zero]
  neg_mem' := by
    rintro U ⟨hU, hUb, hUs⟩
    refine ⟨neg_mem hU, ?_, ?_⟩
    · intro ψ hψ
      rw [vectorMeasureOneFormEval_neg, hUb ψ hψ, map_zero, neg_zero]
    · rwa [VectorMeasure.variation_neg]

instance {S : Set (Torus basis)} (U : torusRectifiableCyclesOn basis S) : IsFiniteMeasure U.val.variation := by
  obtain ⟨R, hR⟩ := U.property.1
  rw [← hR]
  infer_instance

/-- Each cycle in the carrier subgroup has a mass-additive simple-loop family. -/
theorem exists_mass_additive_simpleLoopFamily_of_rectifiableCycleOn {S : Set (Torus basis)}
    (U : torusRectifiableCyclesOn basis S) :
    ∃ D : SupportedLoopFamily (univ : Set (Torus basis)), D.Represents U.val ∧
      D.totalLength = U.val.variation.real univ := by
  obtain ⟨R, hR⟩ := U.property.1
  have hZ : HasTorusFiniteOrientedBoundary R.toVectorMeasure 0 := hR ▸ U.property.2.1
  rw [← hR]
  exact R.exists_mass_additive_simpleLoopFamily_of_cycle hZ

end MinMax.FlatTorus
