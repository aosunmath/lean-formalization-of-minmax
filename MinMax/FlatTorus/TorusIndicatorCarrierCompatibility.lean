import MinMax.FlatTorus.IndicatorBoundaryMultiplicityOne
import MinMax.FlatTorus.TorusDensityClosedGraph
import MinMax.FlatTorus.TorusLoopFamilyCarrierCompatibility

/-! # Rectifiable carrier of an indicator boundary in the ambient completion -/

namespace MinMax.FlatTorus

open MeasureTheory Set
open scoped ENNReal

variable {basis : LatticeBasis}

/-- The multiplicity-one carrier of the distributional boundary of a torus
indicator represents its ambient mod-two flat boundary. -/
theorem exists_rectifiableCarrierClass_of_areaIndicatorBoundary
    (f : IndicatorFilling (latticeArea basis)) (U : VectorMeasure (Torus basis) Plane)
    [IsFiniteMeasure U.variation]
    (hU : ∀ ω : SmoothTorusOneForm basis, areaDensityBoundary ω.val ω.property f.val =
      vectorMeasureOneFormEval U ω.val) :
    ∃ S : Set (Torus basis), MeasurableSet S ∧ (μH[1] : Measure (Torus basis)) S < ∞ ∧
      U.variation = (μH[1] : Measure (Torus basis)).restrict S ∧
      HasTorusRectifiableCarrierClass S (torusIndicatorBoundaryInAmbientCompletion basis
        (IndicatorFilling.project (latticeArea basis) f)) := by
  obtain ⟨D, hD, hMass⟩ := exists_mass_additive_simpleLoopFamily_of_areaIndicatorBoundary f U hU
  obtain ⟨hMeas, hLength, _, _⟩ := D.variation_carrier_data hD hMass
  obtain ⟨hRep, hZero⟩ := isTorusDensityRepresentative_of_indicatorBoundary f U hU
  have hDis := D.aeDisjoint_of_represents_areaIndicatorBoundary f U hU hD hMass
  have hSum := D.ambientLoopSum_eq_indicatorBoundary_of_parity U hD 0
    (by simpa only [Submodule.coe_zero, zero_add] using hZero) _ hRep.parity
  exact ⟨_, hMeas, hLength, D.variation_eq_hausdorff_restrict_iUnion_of_aeDisjoint hD hMass hDis,
    hSum ▸ D.rectifiableCarrierClass_iUnion_of_pairwise hDis⟩

end MinMax.FlatTorus
