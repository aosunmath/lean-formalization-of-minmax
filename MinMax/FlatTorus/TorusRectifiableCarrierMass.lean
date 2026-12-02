import MinMax.FlatTorus.TorusRectifiableCarrierAlgebra

/-! # Mass and flat distance bounds for rectifiable carrier classes -/

namespace MinMax.FlatTorus

open Function MeasureTheory Metric Set
open scoped ENNReal symmDiff

variable {basis : LatticeBasis}

attribute [local instance] torusAmbientPolyhedralFlatGroup

/-- Every representation of a finite-length measurable carrier has the
same Hausdorff length upper bound on its relaxed mass. -/
theorem HasTorusRectifiableCarrierClass.hasAmbientMassBound {S : Set (Torus basis)}
    (hS : MeasurableSet S) (hLen : (μH[1] : Measure (Torus basis)) S < ∞)
    {z : TorusAmbientFlatChains basis} (hZ : HasTorusRectifiableCarrierClass S z) :
    HasTorusAmbientMassBound z ((μH[1] : Measure (Torus basis)).real S) := by
  obtain ⟨u, hu, hMass⟩ := hZ.arcRectifiableCarrier.exists_hasTorusRectifiableCarrierClass hS hLen
  rwa [hZ.unique hLen hu]

/-- The flat distance between finite rectifiable carrier classes is at
most the Hausdorff length of the carriers' symmetric difference. -/
theorem dist_torusRectifiableCarrierClasses_le {S T : Set (Torus basis)}
    (hS : MeasurableSet S) (hT : MeasurableSet T)
    (hSL : (μH[1] : Measure (Torus basis)) S < ∞) (hTL : (μH[1] : Measure (Torus basis)) T < ∞)
    {z w : TorusAmbientFlatChains basis}
    (hZ : HasTorusRectifiableCarrierClass S z) (hW : HasTorusRectifiableCarrierClass T w) :
    dist z w ≤ (μH[1] : Measure (Torus basis)).real (S ∆ T) := by
  let μ := (μH[1] : Measure (Torus basis))
  have hFin : μ (S ∆ T) < ∞ := (measure_mono symmDiff_subset_union).trans_lt
    ((measure_union_le S T).trans_lt (ENNReal.add_lt_top.mpr ⟨hSL, hTL⟩))
  have hParity := hZ.symmDiff hS hT hSL hTL hW
  have hMass := hParity.hasAmbientMassBound (hS.symmDiff hT) hFin
  have hNeg : -w = w := neg_eq_iff_add_eq_zero.mpr (torusAmbientFlatChains_add_self w)
  rw [dist_eq_norm, sub_eq_add_neg, hNeg]
  exact norm_le_of_hasTorusAmbientMassBound _ hMass

end MinMax.FlatTorus
