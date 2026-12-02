import MinMax.FlatTorus.QuotientRelativeBoundaryMass
import MinMax.FlatTorus.QuotientRelativePolyhedralMeasure
import MinMax.FlatTorus.TorusPolyhedralVariationApproximation

/-! # Strict approximation by relative polyhedral boundaries -/

namespace MinMax.FlatTorus.AffineTorusAction

open Filter MeasureTheory Set Topology UniformSpace

variable {G : Type*} [Group G] [Fintype G] {basis : LatticeBasis} (A : AffineTorusAction G basis)

attribute [local instance] torusAmbientPolyhedralFlatGroup

/-- A completed relative boundary of finite perimeter has polyhedral
approximants converging in flat distance and weakly in intrinsic mass measure. -/
theorem exists_relativePolyhedralBoundary_strict_approximation
    (hEffective : ∀ g : G, A.linear g = 1 → A.translation g = 0 → g = 1)
    (x : A.completedRelativePolyhedralBoundaries) (f : IndicatorFilling (latticeArea basis))
    (hInv : ∀ g : G, A.transportIndicatorFilling g f = f)
    (U : VectorMeasure (Torus basis) Plane) [IsFiniteMeasure U.variation]
    (hU : ∀ ω : SmoothTorusOneForm basis, areaDensityBoundary ω.val ω.property f.val =
      vectorMeasureOneFormEval U ω.val)
    (hTransfer : A.relativePolyhedralTransferOneCompletion x.val =
      torusIndicatorBoundaryInAmbientCompletion basis (IndicatorFilling.project (latticeArea basis) f)) :
    letI := A.torusMulAction
    ∃ z : ℕ → A.RelativePolyhedralOneChains,
      (∀ n, z n ∈ range A.relativePolyhedralBoundaryTwo) ∧
      Tendsto (fun n => (z n : Completion A.RelativePolyhedralOneChains)) atTop (𝓝 x.val) ∧
      Tendsto (fun n => A.relativePolyhedralVariationFiniteMeasure (z n)) atTop
        (𝓝 (A.normalizedOrbitFiniteMeasure (torusVariationFiniteMeasure U))) := by
  let _ := A.torusMulAction
  let _ := torusIndicatorFlatMetric (basis := basis)
  obtain ⟨v, hPoly, hInvV, hL, _, hWeak⟩ := A.exists_invariantPolyhedralIndicator_strict_approximation f hInv U hU
  let u (n : ℕ) : torusPolyhedralDensities basis := ⟨(v n).val, hPoly n⟩
  have hInvariant (n : ℕ) (g : G) : A.transportDensity g 1 (u n).val = (u n).val :=
    congrArg Subtype.val (hInvV n g)
  choose w hW _ using fun n => A.exists_relativePolyhedralFilling_transfer_boundary_of_invariant hEffective (u n)
    (hInvariant n)
  let z (n : ℕ) := A.relativePolyhedralBoundaryTwo (A.projectRelativePolyhedralTwo (w n))
  have hZ (n : ℕ) : z n ∈ range A.relativePolyhedralBoundaryTwo :=
    mem_range_self (A.projectRelativePolyhedralTwo (w n))
  let Z (n : ℕ) : A.completedRelativePolyhedralBoundaries :=
    ⟨z n, subset_closure (mem_range_self (A.projectRelativePolyhedralTwo (w n)))⟩
  have hTor (n : ℕ) : A.relativePolyhedralTransferOneCompletion (Z n).val =
      torusIndicatorBoundaryInAmbientCompletion basis (IndicatorFilling.project (latticeArea basis) (v n)) := by
    rw [torusIndicatorBoundaryInAmbientCompletion_of_polyhedralIndicator (v n) (hPoly n)]
    change A.relativePolyhedralTransferOneCompletion (z n : Completion A.RelativePolyhedralOneChains) = _
    rw [A.relativePolyhedralTransferOneCompletion_coe]
    exact congrArg _ (hW n)
  have hFlat : Tendsto Z atTop (𝓝 x) := by
    apply (A.isClosedEmbedding_relativePolyhedralBoundaryTransfer hEffective).isEmbedding.tendsto_nhds_iff.mpr
    change Tendsto (fun n => A.relativePolyhedralTransferOneCompletion (Z n).val) atTop
      (𝓝 (A.relativePolyhedralTransferOneCompletion x.val))
    simp only [hTor, hTransfer]
    exact (isometry_torusIndicatorBoundaryInAmbientCompletion.continuous.tendsto _).comp
      ((continuous_quotient_mk'.tendsto _).comp (tendsto_subtype_rng.mpr hL))
  refine ⟨z, hZ, continuous_subtype_val.continuousAt.tendsto.comp hFlat, ?_⟩
  have hMass (n : ℕ) : A.relativePolyhedralVariationFiniteMeasure (z n) =
      A.normalizedOrbitFiniteMeasure (torusVariationFiniteMeasure (torusPolyhedralBoundary basis (u n)).val) := by
    apply FiniteMeasure.toMeasure_injective
    rw [A.coe_relativePolyhedralVariationFiniteMeasure, A.coe_normalizedOrbitFiniteMeasure,
      coe_torusVariationFiniteMeasure, relativePolyhedralVariation]
    change A.normalizedOrbitMeasure (torusPolyhedralModTwoVariation (A.relativePolyhedralTransferOne (z n))) = _
    rw [show A.relativePolyhedralTransferOne (z n) = _ from hW n,
      torusPolyhedralModTwoVariation_indicatorBoundary (v n) (hPoly n)]
  simp_rw [hMass]
  exact (A.continuous_normalizedOrbitFiniteMeasure.tendsto _).comp hWeak

end MinMax.FlatTorus.AffineTorusAction
