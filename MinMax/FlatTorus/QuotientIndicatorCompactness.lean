import MinMax.FlatTorus.QuotientFillingLift
import MinMax.FlatTorus.TorusIndicatorCompactness

/-!
# Compact perimeter sublevels on a finite quotient

Lifted quotient indicators form a closed subset of the torus indicator
space. This transfers compactness at a fixed perimeter bound to the quotient.
-/

namespace MinMax.FlatTorus

open MeasureTheory Set Topology
open scoped ENNReal

variable {G : Type*} [Group G] [Finite G] {basis : LatticeBasis} [MulAction G (Torus basis)]

/-- The image of oriented quotient fillings under pullback is closed in L¹. -/
theorem isClosed_range_liftTorusOrbitFilling :
    IsClosed (range (liftTorusOrbitFilling (G := G) (basis := basis))) := by
  let : CompleteSpace (IndicatorFilling (torusOrbitArea G basis)) :=
    (isClosed_indicatorDensities (torusOrbitArea G basis)).completeSpace_coe
  exact antilipschitzWith_liftTorusOrbitFilling.isClosed_range
    lipschitzWith_liftTorusOrbitFilling.uniformContinuous

/-- Lifted quotient complement classes form a closed subset of the torus
complement classes in the flat topology. -/
theorem isClosed_range_liftTorusOrbitFillingClass :
    IsClosed (range (liftTorusOrbitFillingClass (G := G) (basis := basis))) := by
  let μ := latticeArea basis
  let L := liftTorusOrbitFillingClass (G := G) (basis := basis)
  change IsClosed (range L)
  apply isQuotientMap_quotient_mk'.isCoinducing.isClosed_preimage.mp
  change IsClosed (IndicatorFilling.project μ ⁻¹' range L)
  have hEq : IndicatorFilling.project μ ⁻¹' range L =
      range (liftTorusOrbitFilling (G := G) (basis := basis)) := by
    ext F
    constructor
    · rintro ⟨c, hc⟩
      obtain ⟨f, hf, _⟩ := existsUnique_liftTorusOrbitFilling_of_project_eq c F hc.symm
      exact ⟨f, hf.2⟩
    · rintro ⟨f, rfl⟩
      exact ⟨IndicatorFilling.project (torusOrbitArea G basis) f,
        liftTorusOrbitFillingClass_project f⟩
  rw [hEq]
  exact isClosed_range_liftTorusOrbitFilling

/-- Bounded lifted perimeter gives compactness in the quotient's L¹ filling
space. -/
theorem isCompact_quotientIndicatorFillings_liftedPerimeter_le {B : ℝ} (hB : 0 ≤ B) :
    IsCompact {f : IndicatorFilling (torusOrbitArea G basis) |
      torusAreaDensityPerimeter (liftTorusOrbitFilling f).val ≤ ENNReal.ofReal B} := by
  apply isEmbedding_liftTorusOrbitFilling.isCompact_iff.mpr
  convert (isCompact_torusIndicatorFillings_perimeter_le (basis := basis) hB).inter_right
    (isClosed_range_liftTorusOrbitFilling (G := G) (basis := basis)) using 1
  ext f
  constructor
  · rintro ⟨g, hg, rfl⟩
    exact ⟨hg, mem_range_self g⟩
  · rintro ⟨hf, g, rfl⟩
    exact ⟨g, hf, rfl⟩

/-- Quotient filling classes with bounded lifted perimeter form a compact
sublevel in the quotient's flat topology. -/
theorem isCompact_quotientIndicatorClasses_liftedPerimeter_le {B : ℝ} (hB : 0 ≤ B) :
    IsCompact {c : IndicatorFilling.ComplementQuotient (torusOrbitArea G basis) |
      torusIndicatorClassPerimeter (liftTorusOrbitFillingClass c) ≤ ENNReal.ofReal B} := by
  have hProj : Continuous (IndicatorFilling.project (torusOrbitArea G basis)) :=
    continuous_quotient_mk'
  convert (isCompact_quotientIndicatorFillings_liftedPerimeter_le
    (G := G) (basis := basis) hB).image hProj using 1
  ext c
  induction c using Quotient.inductionOn with
  | _ f =>
    constructor
    · intro hf
      exact ⟨f, hf, rfl⟩
    · rintro ⟨g, hg, he⟩
      rw [← he]
      exact hg

end MinMax.FlatTorus
