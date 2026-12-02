import MinMax.FlatTorus.TorusPolyhedralAmbientMass
import MinMax.FlatTorus.TorusOrientedPolyhedralCompletion

/-! # The flat norm with arbitrary oriented segment residuals -/

namespace MinMax.FlatTorus

open MeasureTheory Set
open scoped ENNReal

variable {basis : LatticeBasis}

/-- The usual polyhedral residual and filling costs with the identity
imposed modulo twice an arbitrary oriented polyhedral one-chain. -/
noncomputable def torusAmbientPolyhedralFlatCosts (a b : torusPolyhedralDensities basis) : Set ℝ :=
  {r | ∃ (U W : torusPolyhedralOneChains basis) (v : torusPolyhedralDensities basis),
    torusPolyhedralBoundary basis a - torusPolyhedralBoundary basis b =
      U + torusPolyhedralBoundary basis v + W + W ∧
    r = U.val.variation.real univ + ‖v.val‖}

private theorem torusOrientedPolyhedralFlatCosts_subset_ambient (a b : torusPolyhedralDensities basis) :
    torusOrientedPolyhedralFlatCosts a b ⊆ torusAmbientPolyhedralFlatCosts a b := by
  rintro _ ⟨e, v, hEq, rfl⟩
  have hPar := (torusPolyhedralBoundaryModTwo_eq_iff _ _).mp hEq.symm
  obtain ⟨w, hw⟩ := (torusPolyhedralParity_eq_iff_even_polyhedral_boundary _ _).mp hPar
  refine ⟨torusPolyhedralBoundary basis e, torusPolyhedralBoundary basis w, v, ?_, rfl⟩
  have h := sub_eq_iff_eq_add.mp hw
  rw [map_sub, map_add] at h
  rw [h]
  abel

private theorem exists_torusOrientedPolyhedralFlatCost_le_ambient (a b : torusPolyhedralDensities basis)
    {r : ℝ} (hR : r ∈ torusAmbientPolyhedralFlatCosts a b) :
    ∃ s ∈ torusOrientedPolyhedralFlatCosts a b, s ≤ r := by
  obtain ⟨U, W, v, hEq, rfl⟩ := hR
  let B := torusPolyhedralBoundary basis
  let E := a - b - v
  let P := torusPolyhedralParityDensity E
  have hE : B E = U + W + W := by
    change B (a - b - v) = _
    rw [map_sub, map_sub, hEq]
    abel
  obtain ⟨w, hw⟩ := (torusPolyhedralParity_eq_iff_even_polyhedral_boundary E P).mp
    (torusPolyhedralParity_parityDensity E).symm
  have he : B E = B w + B w + B P := sub_eq_iff_eq_add.mp hw
  have hU : U = B P + (B w - W) + (B w - W) := by
    calc
      _ = B E - W - W := by rw [hE]; abel
      _ = _ := by rw [he]; abel
  let f := densityParityFilling E.val (ae_integer_of_mem_torusPolyhedralDensities E.property)
  have hMass := variation_torusPolyhedralIndicatorBoundary_le_of_ambient_even_difference f (B P) U (B w - W)
    (torusPolyhedralBoundary_apply P) hU
  refine ⟨_, ⟨P, v, ?_, rfl⟩, add_le_add (ENNReal.toReal_mono (measure_ne_top U.val.variation univ)
    (hMass univ)) le_rfl⟩
  let D := torusPolyhedralBoundaryModTwo basis
  have hD : D P = D E := (torusPolyhedralBoundaryModTwo_eq_iff P E).mpr (torusPolyhedralParity_parityDensity E)
  change D (P + v) = D (a - b)
  rw [map_add, hD, ← map_add, show E + v = a - b from sub_add_cancel _ _]

/-- The polyhedral flat norm modulo two allows arbitrary finite oriented
segment residuals and even corrections, and agrees with the indicator flat distance. -/
theorem torusIndicatorFlatDist_eq_inf_ambient_polyhedral (a b : torusPolyhedralDensities basis) :
    torusIndicatorFlatDist (torusPolyhedralParity a) (torusPolyhedralParity b) =
      sInf (torusAmbientPolyhedralFlatCosts a b) := by
  rw [torusIndicatorFlatDist_eq_inf_oriented_polyhedral]
  have hSubset := torusOrientedPolyhedralFlatCosts_subset_ambient a b
  have hO : (torusOrientedPolyhedralFlatCosts a b).Nonempty := by
    refine ⟨_, ⟨0, a - b, ?_, rfl⟩⟩
    rw [zero_add]
  have hB : BddBelow (torusAmbientPolyhedralFlatCosts a b) := by
    refine ⟨0, ?_⟩
    rintro _ ⟨U, _, v, _, rfl⟩
    exact add_nonneg ENNReal.toReal_nonneg (norm_nonneg _)
  refine le_antisymm ?_ (le_csInf hO fun r hr => csInf_le hB (hSubset hr))
  apply le_csInf (hO.mono hSubset)
  intro r hr
  obtain ⟨s, hs, hsR⟩ := exists_torusOrientedPolyhedralFlatCost_le_ambient a b hr
  exact (csInf_le (hB.mono hSubset) hs).trans hsR

theorem dist_torusPolyhedralBoundaryModTwo_eq_inf_ambient (a b : torusPolyhedralDensities basis) :
    letI := torusOrientedPolyhedralFlatMetric basis
    dist (torusPolyhedralBoundaryModTwo basis a) (torusPolyhedralBoundaryModTwo basis b) =
      sInf (torusAmbientPolyhedralFlatCosts a b) := by
  let _ := torusOrientedPolyhedralFlatMetric basis
  change torusIndicatorFlatDist (torusParityOfPolyhedralBoundary (torusPolyhedralBoundaryModTwo basis a))
    (torusParityOfPolyhedralBoundary (torusPolyhedralBoundaryModTwo basis b)) = _
  rw [torusParityOfPolyhedralBoundary_boundaryModTwo, torusParityOfPolyhedralBoundary_boundaryModTwo]
  exact torusIndicatorFlatDist_eq_inf_ambient_polyhedral a b

end MinMax.FlatTorus
