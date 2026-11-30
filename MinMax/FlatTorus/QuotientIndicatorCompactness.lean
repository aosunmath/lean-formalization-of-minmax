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
