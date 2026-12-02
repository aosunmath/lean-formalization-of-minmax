import MinMax.FlatTorus.TorusAmbientMassComparison
import MinMax.FlatTorus.TorusPolyhedralCircleWinding
import MinMax.FlatTorus.TorusPolyhedralModTwoVariation

/-! # Separation of polyhedral homology classes in the flat completion -/

namespace MinMax.FlatTorus

open MeasureTheory Metric Set Topology UniformSpace
open scoped ENNReal

variable {basis : LatticeBasis}

/-- A positive flat gap for nonzero winding makes the polyhedral boundary
subgroup closed relative to the polyhedral cycles in the completion. -/
private theorem mem_range_torusPolyhedralBoundaryInclusion_of_ambientBoundary_of_gap
    (hGap : letI := torusAmbientPolyhedralFlatGroup basis
      ∃ δ > (0 : ℝ), ∀ x : TorusPolyhedralOneChainsModTwo basis,
        torusPolyhedralEndpointModTwo basis x = 0 →
        x ∉ range (torusPolyhedralBoundaryInclusion basis) → δ ≤ ‖x‖)
    (x : TorusPolyhedralOneChainsModTwo basis)
    (hCycle : torusPolyhedralEndpointModTwo basis x = 0)
    (hx : letI := torusAmbientPolyhedralFlatGroup basis
      (x : TorusAmbientFlatChains basis) ∈ range (torusIndicatorBoundaryInAmbientCompletion basis)) :
    x ∈ range (torusPolyhedralBoundaryInclusion basis) := by
  let _ := torusAmbientPolyhedralFlatGroup basis
  let F := torusPolyhedralBoundaryInclusion basis
  let J := torusPolyhedralBoundaryInAmbientCompletion basis
  obtain ⟨δ, hδ, hGap⟩ := hGap
  by_contra hX
  have hClosure : (x : TorusAmbientFlatChains basis) ∈ closure (range J) := by
    rwa [range_torusIndicatorBoundaryInAmbientCompletion] at hx
  obtain ⟨_, ⟨y, rfl⟩, hDist⟩ := (Metric.mem_closure_iff.mp hClosure) δ hδ
  have hY : torusPolyhedralEndpointModTwo basis (F y) = 0 :=
    torusPolyhedralEndpointModTwo_boundaryInclusion y
  have hE : torusPolyhedralEndpointModTwo basis (x - F y) = 0 := by
    rw [map_sub, hCycle, hY, sub_zero]
  have hNon : x - F y ∉ range F := by
    rintro ⟨z, hz⟩
    exact hX ⟨z + y, by rw [map_add, hz, sub_add_cancel]⟩
  have hBound := hGap (x - F y) hE hNon
  apply hBound.not_gt
  rw [← dist_eq_norm]
  change dist (x : TorusAmbientFlatChains basis) (F y : TorusAmbientFlatChains basis) < δ at hDist
  rwa [Completion.dist_eq] at hDist

private theorem norm_latticeCoordinate_pos (basis : LatticeBasis) (i : Fin 2) :
    0 < ‖latticeCoordinate basis i‖ := by
  apply norm_pos_iff.mpr
  intro h
  have he := DFunLike.congr_fun h (basis i)
  simp [latticeCoordinate_apply] at he

/-- A common positive flat gap separates all nonzero polyhedral homology
classes from zero. -/
theorem exists_positive_flat_gap_of_nonzero_polyhedral_winding (basis : LatticeBasis) :
    letI := torusAmbientPolyhedralFlatGroup basis
    ∃ δ > (0 : ℝ), ∀ x : TorusPolyhedralOneChainsModTwo basis,
      torusPolyhedralEndpointModTwo basis x = 0 →
      x ∉ range (torusPolyhedralBoundaryInclusion basis) → δ ≤ ‖x‖ := by
  let _ := torusAmbientPolyhedralFlatGroup basis
  let d (i : Fin 2) := 1 / ‖latticeCoordinate basis i‖
  have hd (i : Fin 2) : 0 < d i := one_div_pos.mpr (norm_latticeCoordinate_pos basis i)
  refine ⟨min (d 0) (d 1), lt_min (hd 0) (hd 1), ?_⟩
  intro x hx hX
  obtain ⟨U, rfl, hU⟩ := exists_closed_representative_torusPolyhedralEndpointModTwo_eq_zero x hx
  obtain ⟨z, hz, _⟩ := exists_torusPolyhedralBoundary_sub_latticeReference U hU
  let R := (basis.restrictScalars ℤ).repr
  have hOdd : ∃ i : Fin 2, Odd (R z i) := by
    by_contra h
    let w := R.symm (Finsupp.equivFunOnFinite.symm fun i => R z i / 2)
    have hw (i : Fin 2) : R w i = R z i / 2 := by simp [w]
    have hW : z = w + w := by
      apply R.injective
      rw [map_add]
      ext i
      have he := Int.not_odd_iff_even.mp (fun hi => h ⟨i, hi⟩)
      obtain ⟨k, hk⟩ := he
      rw [Finsupp.add_apply, hw, hk]
      omega
    apply hX
    apply (mem_range_torusPolyhedralBoundaryInclusion_iff_even_winding U hU).mpr
    exact ⟨w, hz.trans (congrArg (fun a : lattice basis => (a : Plane)) hW)⟩
  obtain ⟨i, hi⟩ := hOdd
  have hCoord : latticeCoordinate basis i (U.val univ) = (R z i : ℝ) := by
    rw [hz, latticeCoordinate_apply]
    exact (basis.restrictScalars_repr_apply ℤ z i).symm
  have hBound : d i ≤ ‖torusPolyhedralOneChainModTwo basis U‖ :=
    one_div_norm_latticeCoordinate_le_flatSeminorm_of_odd_winding basis i U hU _ hi hCoord
  refine le_trans ?_ hBound
  fin_cases i
  · exact min_le_left _ _
  · exact min_le_right _ _

/-- A closed polyhedral chain in the ambient zero component is already a
polyhedral boundary. -/
theorem mem_range_torusPolyhedralBoundaryInclusion_of_ambientBoundary
    (x : TorusPolyhedralOneChainsModTwo basis) (hCycle : torusPolyhedralEndpointModTwo basis x = 0)
    (hx : letI := torusAmbientPolyhedralFlatGroup basis
      (x : TorusAmbientFlatChains basis) ∈ range (torusIndicatorBoundaryInAmbientCompletion basis)) :
    x ∈ range (torusPolyhedralBoundaryInclusion basis) :=
  mem_range_torusPolyhedralBoundaryInclusion_of_ambientBoundary_of_gap
    (exists_positive_flat_gap_of_nonzero_polyhedral_winding basis) x hCycle hx

/-- The relaxed ambient flat mass on the zero component is exactly the
perimeter of the indicator filling. -/
theorem hasTorusAmbientMassBound_iff_indicatorPerimeter_le
    (a : IndicatorFilling.ComplementQuotient (latticeArea basis)) {B : ℝ} (hB : 0 ≤ B) :
    HasTorusAmbientMassBound (torusIndicatorBoundaryInAmbientCompletion basis a) B ↔
      torusIndicatorClassPerimeter a ≤ ENNReal.ofReal B :=
  hasTorusAmbientMassBound_indicatorBoundary_iff
    mem_range_torusPolyhedralBoundaryInclusion_of_ambientBoundary a hB

theorem torusIndicatorBoundaryInAmbientCompletion_of_polyhedralIndicator
    (f : IndicatorFilling (latticeArea basis)) (hf : f.val ∈ torusPolyhedralDensities basis) :
    letI := torusAmbientPolyhedralFlatGroup basis
    torusIndicatorBoundaryInAmbientCompletion basis (IndicatorFilling.project (latticeArea basis) f) =
      (torusPolyhedralOneChainModTwo basis (torusPolyhedralBoundary basis ⟨f.val, hf⟩) :
        TorusAmbientFlatChains basis) := by
  let _ := torusAmbientPolyhedralFlatGroup basis
  let v : torusPolyhedralDensities basis := ⟨f.val, hf⟩
  have hParity : torusPolyhedralParity v = IndicatorFilling.project (latticeArea basis) f := by
    unfold torusPolyhedralParity
    congr 1
    exact Subtype.ext (densityParity_eq_of_indicator f)
  rw [← hParity, ← torusParityOfPolyhedralBoundary_boundaryModTwo,
    torusIndicatorBoundaryInAmbientCompletion_polyhedral]
  exact congrArg _ (torusPolyhedralBoundaryInclusion_boundaryModTwo v)

/-- The least mod-two variation of a polyhedral indicator boundary is the
variation of its oriented boundary measure. -/
theorem torusPolyhedralModTwoVariation_indicatorBoundary
    (f : IndicatorFilling (latticeArea basis)) (hf : f.val ∈ torusPolyhedralDensities basis) :
    let v : torusPolyhedralDensities basis := ⟨f.val, hf⟩
    torusPolyhedralModTwoVariation (torusPolyhedralOneChainModTwo basis (torusPolyhedralBoundary basis v)) =
      (torusPolyhedralBoundary basis v).val.variation := by
  let _ := torusAmbientPolyhedralFlatGroup basis
  intro v
  let U := torusPolyhedralBoundary basis v
  let q := torusPolyhedralOneChainModTwo basis U
  obtain ⟨V, hV, hVM⟩ := exists_torusPolyhedralModTwoVariation_realization q
  have hMass : HasTorusAmbientMassBound (q : TorusAmbientFlatChains basis) (V.val.variation.real univ) := by
    intro ε hε
    exact ⟨V, by rw [hV, dist_self]; exact hε, lt_add_of_pos_right _ hε⟩
  rw [← show _ = (q : TorusAmbientFlatChains basis) from
    torusIndicatorBoundaryInAmbientCompletion_of_polyhedralIndicator f hf] at hMass
  have hLower := (hasTorusAmbientMassBound_iff_indicatorPerimeter_le
    (IndicatorFilling.project (latticeArea basis) f) measureReal_nonneg).mp hMass
  rw [torusIndicatorClassPerimeter_project, torusAreaDensityPerimeter_eq_variation_univ _ _ (torusPolyhedralBoundary_apply v),
    measureReal_def, ENNReal.ofReal_toReal (measure_ne_top _ _), hVM] at hLower
  have hUpper : torusPolyhedralModTwoVariation q ≤ U.val.variation := torusPolyhedralModTwoVariation_le q U rfl
  exact Measure.eq_of_le_of_measure_univ_eq hUpper ((hUpper univ).antisymm hLower)

end MinMax.FlatTorus
