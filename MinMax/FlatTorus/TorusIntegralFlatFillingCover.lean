import MinMax.FlatTorus.TorusIntegralFlatCycleComparison
import MinMax.FlatTorus.TorusAmbientZeroComponent
import MinMax.VolumeSpectrum.CoverPowerBaseHomeomorph

/-! # The filling double cover in the torus integral-flat completion -/

namespace MinMax.FlatTorus

open MeasureTheory Set Topology UniformSpace

variable {basis : LatticeBasis}

attribute [local instance] torusAmbientPolyhedralFlatGroup torusIntegralFlatOneMetric torusIndicatorFlatMetric

/-- The boundary of a torus filling class, taken in the integral-flat completion. -/
noncomputable def torusIntegralFlatIndicatorBoundary (basis : LatticeBasis) :
    IndicatorFilling.ComplementQuotient (latticeArea basis) → TorusIntegralFlatOneCompletion basis :=
  (torusIntegralFlatOneCompletionEquiv basis).symm ∘ torusIndicatorBoundaryInAmbientCompletion basis

theorem isometry_torusIntegralFlatIndicatorBoundary : Isometry (torusIntegralFlatIndicatorBoundary basis) :=
  (torusIntegralFlatOneCompletionEquiv basis).symm.isometry.comp isometry_torusIndicatorBoundaryInAmbientCompletion

/-- The zero component in the kernel of the integral-flat endpoint consists
of the boundaries of torus indicators. -/
theorem range_torusIntegralFlatIndicatorBoundary :
    range (torusIntegralFlatIndicatorBoundary basis) =
      connectedComponentIn {x : TorusIntegralFlatOneCompletion basis | torusIntegralFlatOneEndpoint basis x = 0} 0 := by
  let e := torusIntegralFlatOneCompletionEquiv basis
  let X : Set (TorusIntegralFlatOneCompletion basis) := {x | torusIntegralFlatOneEndpoint basis x = 0}
  let Y : Set (TorusAmbientFlatChains basis) := {x | torusAmbientEndpoint basis x = 0}
  have hX : X = e ⁻¹' Y := rfl
  have hXY : e '' X = Y := by rw [hX, image_preimage_eq _ e.surjective]
  have hZero : (0 : TorusIntegralFlatOneCompletion basis) ∈ X := by
    rw [hX]
    change torusAmbientEndpoint basis (e 0) = 0
    rw [torusIntegralFlatOneCompletionEquiv_zero, map_zero]
  have hComp := e.toHomeomorph.image_connectedComponentIn hZero
  change e '' connectedComponentIn X 0 = connectedComponentIn (e '' X) (e 0) at hComp
  rw [hXY, (show e 0 = 0 from torusIntegralFlatOneCompletionEquiv_zero),
    connectedComponentIn_torusAmbientCycles_zero] at hComp
  apply e.injective.image_injective
  change e '' range (torusIntegralFlatIndicatorBoundary basis) = e '' connectedComponentIn X 0
  rw [hComp, ← range_comp]
  congr 1
  funext f
  exact e.apply_symm_apply _

/-- The integral-flat cycle component of zero is homeomorphic to torus
indicator fillings modulo complement. -/
noncomputable def torusIntegralFlatZeroComponentHomeomorph (basis : LatticeBasis) :
    IndicatorFilling.ComplementQuotient (latticeArea basis) ≃ₜ
      connectedComponentIn {x : TorusIntegralFlatOneCompletion basis | torusIntegralFlatOneEndpoint basis x = 0} 0 :=
  isometry_torusIntegralFlatIndicatorBoundary.isEmbedding.toHomeomorph.trans
    (Homeomorph.setCongr range_torusIntegralFlatIndicatorBoundary)

/-- The complementary torus fillings cover the integral-flat cycle component of zero. -/
noncomputable def torusIntegralFlatFillingProjection (basis : LatticeBasis) :
    IndicatorFilling (latticeArea basis) →
      connectedComponentIn {x : TorusIntegralFlatOneCompletion basis | torusIntegralFlatOneEndpoint basis x = 0} 0 :=
  torusIntegralFlatZeroComponentHomeomorph basis ∘ IndicatorFilling.project (latticeArea basis)

theorem isAddQuotientCoveringMap_torusIntegralFlatFillingProjection :
    IsAddQuotientCoveringMap (torusIntegralFlatFillingProjection basis) (ZMod 2) := by
  have hμ : latticeArea basis univ ≠ 0 := by
    rw [latticeArea_univ, ENNReal.ofReal_ne_zero_iff]
    exact abs_pos.mpr (signedLatticeArea_ne_zero basis)
  exact ProjectiveSignSimplices.isAddQuotientCoveringMap_comp_homeomorph
    (IndicatorFilling.isAddQuotientCoveringMap_project _ hμ) (torusIntegralFlatZeroComponentHomeomorph basis)

end MinMax.FlatTorus
