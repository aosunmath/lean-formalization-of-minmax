import MinMax.FlatTorus.TorusAmbientPolyhedralFlatGroup

/-! # The closure of polyhedral boundaries in the ambient flat group -/

namespace MinMax.FlatTorus

open MeasureTheory Set UniformSpace

variable {basis : LatticeBasis}

/-- The completion of all mod-two torus segment chains in the ambient flat seminorm. -/
noncomputable abbrev TorusAmbientFlatChains (basis : LatticeBasis) :=
  letI := torusAmbientPolyhedralFlatGroup basis
  Completion (TorusPolyhedralOneChainsModTwo basis)

/-- The inclusion of projected polyhedral boundaries into the ambient completion. -/
noncomputable def torusPolyhedralBoundaryInAmbientCompletion (basis : LatticeBasis)
    (x : TorusPolyhedralBoundariesModTwo basis) : TorusAmbientFlatChains basis :=
  letI := torusAmbientPolyhedralFlatGroup basis
  (torusPolyhedralBoundaryInclusion basis x : Completion (TorusPolyhedralOneChainsModTwo basis))

theorem isometry_torusPolyhedralBoundaryInAmbientCompletion :
    letI := torusAmbientPolyhedralFlatGroup basis
    letI := torusOrientedPolyhedralFlatMetric basis
    Isometry (torusPolyhedralBoundaryInAmbientCompletion basis) := by
  let _ := torusAmbientPolyhedralFlatGroup basis
  let _ := torusOrientedPolyhedralFlatMetric basis
  exact Completion.coe_isometry.comp isometry_torusPolyhedralBoundaryInclusion

/-- An indicator class gives an ambient flat chain by extending the polyhedral inclusion. -/
noncomputable def torusIndicatorBoundaryInAmbientCompletion (basis : LatticeBasis)
    (a : IndicatorFilling.ComplementQuotient (latticeArea basis)) : TorusAmbientFlatChains basis :=
  letI := torusAmbientPolyhedralFlatGroup basis
  letI := torusOrientedPolyhedralFlatMetric basis
  (torusOrientedPolyhedralFlatCompletion basis).extend (torusPolyhedralBoundaryInAmbientCompletion basis) a

@[simp] theorem torusIndicatorBoundaryInAmbientCompletion_polyhedral (x : TorusPolyhedralBoundariesModTwo basis) :
    torusIndicatorBoundaryInAmbientCompletion basis (torusParityOfPolyhedralBoundary x) =
      torusPolyhedralBoundaryInAmbientCompletion basis x := by
  let _ := torusAmbientPolyhedralFlatGroup basis
  let _ := torusOrientedPolyhedralFlatMetric basis
  exact (torusOrientedPolyhedralFlatCompletion basis).extend_coe
    isometry_torusPolyhedralBoundaryInAmbientCompletion.uniformContinuous x

theorem isometry_torusIndicatorBoundaryInAmbientCompletion :
    letI := torusAmbientPolyhedralFlatGroup basis
    letI := torusIndicatorFlatMetric (basis := basis)
    Isometry (torusIndicatorBoundaryInAmbientCompletion basis) := by
  let _ := torusAmbientPolyhedralFlatGroup basis
  let _ := torusOrientedPolyhedralFlatMetric basis
  let _ := torusIndicatorFlatMetric (basis := basis)
  let J := torusIndicatorBoundaryInAmbientCompletion basis
  have hJU : UniformContinuous J := (torusOrientedPolyhedralFlatCompletion basis).uniformContinuous_extend
  have hJ : Continuous J := hJU.continuous
  apply Isometry.of_dist_eq
  have hD : DenseRange (torusParityOfPolyhedralBoundary (basis := basis)) :=
    denseRange_torusParityOfPolyhedralBoundary
  apply isClosed_property2 hD (p := fun a b => dist (J a) (J b) = dist a b)
  · exact isClosed_eq ((hJ.comp continuous_fst).dist (hJ.comp continuous_snd))
      (continuous_fst.dist continuous_snd)
  · intro x y
    dsimp only [J]
    rw [torusIndicatorBoundaryInAmbientCompletion_polyhedral,
      torusIndicatorBoundaryInAmbientCompletion_polyhedral,
      isometry_torusPolyhedralBoundaryInAmbientCompletion.dist_eq,
      isometry_torusParityOfPolyhedralBoundary.dist_eq]

/-- The torus indicator flat space is isometric to the closure of the
polyhedral boundaries inside the ambient completion of all chains. -/
theorem range_torusIndicatorBoundaryInAmbientCompletion :
    letI := torusAmbientPolyhedralFlatGroup basis
    range (torusIndicatorBoundaryInAmbientCompletion basis) =
      closure (range (torusPolyhedralBoundaryInAmbientCompletion basis)) := by
  let _ := torusAmbientPolyhedralFlatGroup basis
  let _ := torusIndicatorFlatMetric (basis := basis)
  let _ := completeSpace_torusIndicatorFlatMetric (basis := basis)
  let J := torusIndicatorBoundaryInAmbientCompletion basis
  have hIso := isometry_torusIndicatorBoundaryInAmbientCompletion (basis := basis)
  have hRange : J '' range (torusParityOfPolyhedralBoundary (basis := basis)) =
      range (torusPolyhedralBoundaryInAmbientCompletion basis) := by
    ext p
    constructor
    · rintro ⟨_, ⟨x, rfl⟩, rfl⟩
      exact ⟨x, (torusIndicatorBoundaryInAmbientCompletion_polyhedral x).symm⟩
    · rintro ⟨x, rfl⟩
      exact ⟨_, mem_range_self x, torusIndicatorBoundaryInAmbientCompletion_polyhedral x⟩
  rw [← hRange]
  have hD : DenseRange (torusParityOfPolyhedralBoundary (basis := basis)) :=
    denseRange_torusParityOfPolyhedralBoundary
  exact Subset.antisymm
    (hIso.continuous.range_subset_closure_image_dense hD)
    (closure_minimal (image_subset_range _ _) hIso.isClosedEmbedding.isClosed_range)

end MinMax.FlatTorus
