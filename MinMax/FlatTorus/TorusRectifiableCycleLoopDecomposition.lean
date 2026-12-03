import MinMax.FlatTorus.TorusClosedPolyhedralDensityLimit
import MinMax.FlatTorus.TorusDensityRelaxation
import MinMax.FlatTorus.TorusInessentialCarriers
import MinMax.FlatTorus.TorusStrictPolyhedralApproximation

/-! # Integer relative densities and loop families of rectifiable cycles -/

namespace MinMax.FlatTorus

open Filter MeasureTheory Set Topology
open scoped ENNReal

variable {basis : LatticeBasis}

/-- Every oriented integer rectifiable torus cycle has lattice winding
and an integer density relative to its canonical winding reference. -/
theorem TorusIntegerRectifiableOne.exists_relativeDensity_of_cycle
    (R : TorusIntegerRectifiableOne basis) (hR : HasTorusFiniteOrientedBoundary R.toVectorMeasure 0) :
    R.toVectorMeasure univ ∈ lattice basis ∧ ∃ u, HasTorusRelativeDensity R.toVectorMeasure u := by
  obtain ⟨P, hEnd, hMass, hWeak⟩ := R.exists_strict_polyhedral_approximation 0 hR
  obtain ⟨B, hB⟩ := hMass.bddAbove_range
  exact exists_hasTorusRelativeDensity_of_weak_closed_polyhedral P R.toVectorMeasure
    (fun n => hB (mem_range_self n)) hEnd hWeak

/-- Every oriented integer rectifiable torus cycle has a mass-additive
countable simple-loop decomposition. -/
theorem TorusIntegerRectifiableOne.exists_mass_additive_simpleLoopFamily_of_cycle
    (R : TorusIntegerRectifiableOne basis) (hR : HasTorusFiniteOrientedBoundary R.toVectorMeasure 0) :
    ∃ D : SupportedLoopFamily (univ : Set (Torus basis)), D.Represents R.toVectorMeasure ∧
      D.totalLength = R.toVectorMeasure.variation.real univ := by
  obtain ⟨hz, u, hu⟩ := R.exists_relativeDensity_of_cycle hR
  exact hu.exists_mass_additive_simpleLoopFamily ⟨_, hz⟩ rfl

/-- A rectifiable cycle concentrated on a measured inessential carrier
admits a mass-additive simple-loop family on a length-null enlargement.
Its canonical density gives the cycle as boundary and satisfies the sharp area bound. -/
theorem TorusIntegerRectifiableOne.exists_inessential_loopFilling_of_cycle
    (R : TorusIntegerRectifiableOne basis) (hR : HasTorusFiniteOrientedBoundary R.toVectorMeasure 0)
    {S : Set (Torus basis)} (hS : MeasurableSet S) (hLength : (μH[1] : Measure (Torus basis)) S < ∞)
    (hI : MeasuredArcInessential S) (hAC : R.toVectorMeasure.variation ≪ (μH[1] : Measure (Torus basis)).restrict S) :
    ∃ H : Set (Torus basis), MeasurableSet H ∧ S ⊆ H ∧ H =ᵐ[(μH[1] : Measure (Torus basis))] S ∧
      ∃ (hHL : (μH[1] : Measure (Torus basis)) H < ∞) (hHI : MeasuredArcInessential H)
        (D : SupportedLoopFamily H), D.Represents R.toVectorMeasure ∧
        D.totalLength = R.toVectorMeasure.variation.real univ ∧
        (∀ ω : SmoothTorusOneForm basis, areaDensityBoundary ω.val ω.property (D.filling hHL hHI.arcInessential) =
          vectorMeasureOneFormEval R.toVectorMeasure ω.val) ∧
        ‖D.filling hHL hHI.arcInessential‖ ≤ (R.toVectorMeasure.variation.real univ)^2 / (4 * Real.pi) := by
  obtain ⟨D, hD, hMass⟩ := R.exists_mass_additive_simpleLoopFamily_of_cycle hR
  obtain ⟨H, hHM, hSub, hEq, hHL, hHI, hRep⟩ := exists_common_inessentialCarrier_of_mass_additive_families
    (ι := Unit) hS hLength hI (fun _ => D) (fun _ => R.toVectorMeasure)
    (fun _ => hD) (fun _ => hMass) (fun _ => hAC)
  obtain ⟨E, hE, hEM⟩ := hRep ()
  refine ⟨H, hHM, hSub, hEq, hHL, hHI, E, hE, hEM, fun ω => ?_, ?_⟩
  · exact SupportedLoopFamily.boundary_filling hE hHL hHI.arcInessential ω.val ω.property
  · rw [← hEM]
    exact E.norm_filling_le hHL hHI.arcInessential

end MinMax.FlatTorus
