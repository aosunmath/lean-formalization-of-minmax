import MinMax.FlatTorus.TorusAmbientZeroComponent
import MinMax.FlatTorus.TorusIntegralFlatDensity

/-! # The endpoint and zero component of the integral-flat completion -/

namespace MinMax.FlatTorus

open MeasureTheory Set Topology UniformSpace

variable {basis : LatticeBasis}

attribute [local instance] torusAmbientPolyhedralFlatGroup torusIntegralFlatOneMetric

/-- Completion of the torus integral-flat group for its mass-defined
flat seminorm. -/
noncomputable abbrev TorusIntegralFlatOneCompletion (basis : LatticeBasis) :=
  Completion (TorusIntegralFlatOneModTwo basis)

/-- The integral-flat and ambient polyhedral completions are isometric. -/
noncomputable def torusIntegralFlatOneCompletionEquiv (basis : LatticeBasis) :
    TorusIntegralFlatOneCompletion basis ≃ᵢ TorusAmbientFlatChains basis where
  toEquiv := Equiv.ofBijective _ bijective_torusIntegralFlatOneAmbientCompletion
  isometry_toFun := isometry_torusIntegralFlatOneAmbientCompletion

@[simp] theorem torusIntegralFlatOneCompletionEquiv_coe (x : TorusIntegralFlatOneModTwo basis) :
    torusIntegralFlatOneCompletionEquiv basis (x : TorusIntegralFlatOneCompletion basis) =
      torusIntegralFlatOneAmbientComparison basis x :=
  Completion.extension_coe isometry_torusIntegralFlatOneAmbientComparison.uniformContinuous x

@[simp] theorem torusIntegralFlatOneCompletionEquiv_zero :
    torusIntegralFlatOneCompletionEquiv basis 0 = 0 := by
  rw [← Completion.coe_zero, torusIntegralFlatOneCompletionEquiv_coe, map_zero]

/-- The endpoint on the integral-flat completion agrees on polyhedral
chains with the mod-two endpoint operator. -/
noncomputable def torusIntegralFlatOneEndpoint (basis : LatticeBasis) :
    TorusIntegralFlatOneCompletion basis → TorusEndpointFlatChains basis :=
  torusAmbientEndpoint basis ∘ torusIntegralFlatOneCompletionEquiv basis

theorem continuous_torusIntegralFlatOneEndpoint :
    Continuous (torusIntegralFlatOneEndpoint basis) :=
  (torusAmbientEndpoint basis).continuous.comp (torusIntegralFlatOneCompletionEquiv basis).continuous

@[simp] theorem torusIntegralFlatOneEndpoint_polyhedral (x : TorusPolyhedralOneChainsModTwo basis) :
    torusIntegralFlatOneEndpoint basis (torusPolyhedralToIntegralFlatOne basis x) =
      torusAmbientEndpoint basis (x : TorusAmbientFlatChains basis) := by
  change torusAmbientEndpoint basis (torusIntegralFlatOneCompletionEquiv basis
    (torusPolyhedralToIntegralFlatOne basis x : TorusIntegralFlatOneCompletion basis)) = _
  rw [torusIntegralFlatOneCompletionEquiv_coe, torusIntegralFlatOneAmbientComparison_polyhedral]

private theorem torusIntegralFlatOneCompletionEquiv_integerBoundary (u : torusIntegerAreaDensities basis) :
    torusIntegralFlatOneCompletionEquiv basis (torusIntegerDensityIntegralFlatBoundary basis u) =
      torusIndicatorBoundaryInAmbientCompletion basis
        (IndicatorFilling.project _ (densityParityFilling u.val u.property)) := by
  rw [torusIntegralFlatOneCompletionEquiv_coe]
  change torusIntegralFlatOneAmbientComparison basis (QuotientAddGroup.mk ((0, u) : TorusIntegerFlatPresentation basis)) = _
  rw [torusIntegralFlatOneAmbientComparison_mk]
  change torusIntegerRectifiableOneReduction basis 0 + torusIntegerDensityAmbientBoundary basis u = _
  rw [map_zero, zero_add]
  rfl

/-- The zero component of the integral-flat endpoint kernel is exactly the
set of boundaries of integrable integer fillings. -/
theorem connectedComponentIn_torusIntegralFlatOneCycles_zero :
    connectedComponentIn {x : TorusIntegralFlatOneCompletion basis | torusIntegralFlatOneEndpoint basis x = 0} 0 =
      range (fun u : torusIntegerAreaDensities basis =>
        (torusIntegerDensityIntegralFlatBoundary basis u : TorusIntegralFlatOneCompletion basis)) := by
  let e := torusIntegralFlatOneCompletionEquiv basis
  let Z : Set (TorusIntegralFlatOneCompletion basis) := {x | torusIntegralFlatOneEndpoint basis x = 0}
  let Y : Set (TorusAmbientFlatChains basis) := {x | torusAmbientEndpoint basis x = 0}
  have hZ : Z = e ⁻¹' Y := rfl
  have hY : e '' Z = Y := by rw [hZ, image_preimage_eq _ e.surjective]
  have h0 : (0 : TorusIntegralFlatOneCompletion basis) ∈ Z := by
    rw [hZ]
    change torusAmbientEndpoint basis (torusIntegralFlatOneCompletionEquiv basis 0) = 0
    rw [torusIntegralFlatOneCompletionEquiv_zero, map_zero]
  have hComp := e.toHomeomorph.image_connectedComponentIn h0
  change e '' connectedComponentIn Z 0 = connectedComponentIn (e '' Z) (e 0) at hComp
  rw [hY, show e 0 = 0 from torusIntegralFlatOneCompletionEquiv_zero,
    connectedComponentIn_torusAmbientCycles_zero] at hComp
  apply e.injective.image_injective
  change e '' connectedComponentIn Z 0 = _
  rw [hComp]
  ext x
  constructor
  · rintro ⟨c, rfl⟩
    obtain ⟨f, rfl⟩ := Quotient.mk''_surjective c
    have hf : ∀ᵐ q ∂latticeArea basis, ∃ k : ℤ, f.val q = k := f.property.mono fun _ h =>
      h.elim (fun h => ⟨0, by simpa only [Int.cast_zero] using h⟩)
        (fun h => ⟨1, by simpa only [Int.cast_one] using h⟩)
    let u : torusIntegerAreaDensities basis := ⟨f.val, hf⟩
    have hParity : densityParityFilling u.val u.property = f := Subtype.ext (densityParity_eq_of_indicator f)
    refine ⟨_, ⟨u, rfl⟩, ?_⟩
    change torusIntegralFlatOneCompletionEquiv basis (torusIntegerDensityIntegralFlatBoundary basis u) = _
    rw [torusIntegralFlatOneCompletionEquiv_integerBoundary, hParity]
    rfl
  · rintro ⟨_, ⟨u, rfl⟩, rfl⟩
    exact ⟨_, (torusIntegralFlatOneCompletionEquiv_integerBoundary u).symm⟩

end MinMax.FlatTorus
