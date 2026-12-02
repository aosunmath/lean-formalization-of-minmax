import MinMax.FlatTorus.TorusAmbientCycleApproximation
import MinMax.FlatTorus.TorusAmbientZeroComponent

/-! # Comparison of relaxed flat mass with the indicator perimeter -/

namespace MinMax.FlatTorus

open MeasureTheory Metric Set Topology
open scoped ENNReal

variable {basis : LatticeBasis}

/-- A real upper bound for the relaxed mass of an ambient flat chain. -/
def HasTorusAmbientMassBound (x : TorusAmbientFlatChains basis) (B : ℝ) : Prop :=
  letI := torusAmbientPolyhedralFlatGroup basis
  ∀ ε > (0 : ℝ), ∃ U : torusPolyhedralOneChains basis,
    dist (torusPolyhedralOneChainModTwo basis U : TorusAmbientFlatChains basis) x < ε ∧
    U.val.variation.real univ < B + ε

/-- Perimeter is the relaxed mass on the zero component as soon as
polyhedral cycles in that component have zero polyhedral homology. -/
theorem hasTorusAmbientMassBound_indicatorBoundary_iff
    (hPoly : ∀ z : TorusPolyhedralOneChainsModTwo basis,
      letI := torusAmbientPolyhedralFlatGroup basis
      torusPolyhedralEndpointModTwo basis z = 0 →
      (z : TorusAmbientFlatChains basis) ∈ range (torusIndicatorBoundaryInAmbientCompletion basis) →
      z ∈ range (torusPolyhedralBoundaryInclusion basis))
    (a : IndicatorFilling.ComplementQuotient (latticeArea basis)) {B : ℝ} (hB : 0 ≤ B) :
    HasTorusAmbientMassBound (torusIndicatorBoundaryInAmbientCompletion basis a) B ↔
      torusIndicatorClassPerimeter a ≤ ENNReal.ofReal B := by
  let _ := torusAmbientPolyhedralFlatGroup basis
  let _ := torusIndicatorFlatMetric (basis := basis)
  let J := torusIndicatorBoundaryInAmbientCompletion basis
  let F := torusPolyhedralOneChainModTwo basis
  let I := torusPolyhedralBoundaryInAmbientCompletion basis
  let C (M : ℝ≥0∞) : Set (TorusAmbientFlatChains basis) := I '' {z |
    ∃ U : torusPolyhedralOneChains basis,
      F U = torusPolyhedralBoundaryInclusion basis z ∧ U.val.variation univ ≤ M}
  have hC (M : ℝ≥0∞) : closure (C M) = J '' {a | torusIndicatorClassPerimeter a ≤ M} :=
    closure_torusAmbientPolyhedralBoundary_mass_le M
  constructor
  · intro hMass
    have hR : J a ∈ range J := mem_range_self a
    obtain ⟨δ, hδ, hBall⟩ := exists_pos_radius_torusAmbientBoundary_of_cycle (J a) hR
    have haPath : J a ∈ pathComponentIn {x : TorusAmbientFlatChains basis | torusAmbientEndpoint basis x = 0} 0 :=
      pathComponentIn_torusAmbientCycles_zero.symm ▸ hR
    have haCycle : torusAmbientEndpoint basis (J a) = 0 :=
      (show J a ∈ {x : TorusAmbientFlatChains basis | torusAmbientEndpoint basis x = 0} from
        pathComponentIn_subset haPath)
    have hClosed := (torusAmbientCycle_hasMassBound_iff_closed_approximation (J a) haCycle B).mp hMass
    have hApprox (η : ℝ) (hη : 0 < η) : torusIndicatorClassPerimeter a ≤ ENNReal.ofReal (B + η) := by
      have hIn : J a ∈ closure (C (ENNReal.ofReal (B + η))) := by
        apply Metric.mem_closure_iff.mpr
        intro ε hε
        let ν := min δ (min ε η)
        have hν : 0 < ν := lt_min hδ (lt_min hε hη)
        obtain ⟨U, hEU, hd, hU⟩ := hClosed ν hν
        have hdδ : dist (F U : TorusAmbientFlatChains basis) (J a) < δ := hd.trans_le (min_le_left _ _)
        have hUcycle : torusAmbientEndpoint basis (F U : TorusAmbientFlatChains basis) = 0 := by
          apply (torusAmbientEndpoint_eq_zero_iff _).mpr
          exact subset_closure ⟨F U, hEU, rfl⟩
        obtain ⟨z, hz⟩ := hPoly (F U) hEU (hBall _ hUcycle hdδ)
        have hU' : U.val.variation.real univ ≤ B + η := by
          exact hU.le.trans (add_le_add le_rfl ((min_le_right _ _).trans (min_le_right _ _)))
        have hU'' : U.val.variation univ ≤ ENNReal.ofReal (B + η) := by
          exact (ENNReal.ofReal_toReal (measure_ne_top U.val.variation univ)).symm.trans_le
            (ENNReal.ofReal_le_ofReal hU')
        refine ⟨I z, ⟨z, ⟨U, hz.symm, hU''⟩, rfl⟩, ?_⟩
        change dist (J a) (torusPolyhedralBoundaryInclusion basis z : TorusAmbientFlatChains basis) < ε
        rw [hz, dist_comm]
        exact hd.trans_le ((min_le_right _ _).trans (min_le_left _ _))
      rw [hC] at hIn
      obtain ⟨a', ha', hEq⟩ := hIn
      exact (isometry_torusIndicatorBoundaryInAmbientCompletion.injective hEq) ▸ ha'
    have hFinite : torusIndicatorClassPerimeter a ≠ ∞ :=
      ne_top_of_le_ne_top ENNReal.ofReal_ne_top (hApprox 1 zero_lt_one)
    have hReal : (torusIndicatorClassPerimeter a).toReal ≤ B := by
      apply le_of_forall_pos_le_add
      intro ε hε
      have h := ENNReal.toReal_mono ENNReal.ofReal_ne_top (hApprox ε hε)
      rwa [ENNReal.toReal_ofReal (add_nonneg hB hε.le)] at h
    exact (ENNReal.ofReal_toReal hFinite).symm.trans_le (ENNReal.ofReal_le_ofReal hReal)
  · intro hMass ε hε
    have hIn : J a ∈ closure (C (ENNReal.ofReal B)) := by
      rw [hC]
      exact mem_image_of_mem J hMass
    obtain ⟨_, ⟨z, ⟨U, hU, hM⟩, rfl⟩, hD⟩ := (Metric.mem_closure_iff.mp hIn) ε hε
    have hD' : dist (F U : TorusAmbientFlatChains basis) (J a) < ε := by
      rw [dist_comm]
      change dist (J a) (F U : TorusAmbientFlatChains basis) < ε
      rw [hU]
      exact hD
    have hM' : U.val.variation.real univ ≤ B := by
      have h := ENNReal.toReal_mono ENNReal.ofReal_ne_top hM
      rwa [ENNReal.toReal_ofReal hB] at h
    exact ⟨U, hD', hM'.trans_lt (lt_add_of_pos_right _ hε)⟩

end MinMax.FlatTorus
