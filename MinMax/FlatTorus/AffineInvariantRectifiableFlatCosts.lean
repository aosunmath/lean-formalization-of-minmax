import MinMax.FlatTorus.AffinePolyhedralApproximation
import MinMax.FlatTorus.AffineTorusMassIsometries
import MinMax.FlatTorus.QuotientInvariantPolyhedralFlatCost
import MinMax.FlatTorus.TorusAmbientIndicatorAddition

/-! # Invariant indicator decompositions of the flat norm -/

namespace MinMax.FlatTorus.AffineTorusAction

open MeasureTheory Set UniformSpace
open scoped ENNReal

variable {G : Type*} [Group G] [Fintype G] {basis : LatticeBasis} (A : AffineTorusAction G basis)

attribute [local instance] torusAmbientPolyhedralFlatGroup

private noncomputable def indicatorBoundary (f : IndicatorFilling (latticeArea basis)) :
    TorusAmbientFlatChains basis :=
  torusIndicatorBoundaryInAmbientCompletion basis (IndicatorFilling.project (latticeArea basis) f)

private theorem indicatorBoundary_symmDiff (f g : IndicatorFilling (latticeArea basis)) :
    indicatorBoundary (torusFillingSymmetricDifference f g) = indicatorBoundary f + indicatorBoundary g :=
  torusIndicatorBoundaryInAmbientCompletion_symmDiff f g

omit [Fintype G] in
private theorem invariant_symmDiff (f g : IndicatorFilling (latticeArea basis))
    (hf : ∀ k : G, A.transportIndicatorFilling k f = f) (hg : ∀ k : G, A.transportIndicatorFilling k g = g) :
    ∀ k : G, A.transportIndicatorFilling k (torusFillingSymmetricDifference f g) =
      torusFillingSymmetricDifference f g := by
  intro k
  rw [← A.transportIndicatorFilling_symmetricDifference, hf, hg]

/-- The flat norm of an invariant finite-perimeter boundary is approximated
from above by the perimeter of an invariant remainder and the area of an
invariant filling, both of finite perimeter. -/
theorem exists_invariantIndicatorDecomposition_near_flatNorm
    (f : FinitePerimeterFilling basis) (hf : ∀ k : G, A.transportIndicatorFilling k f.val = f.val)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ e v : FinitePerimeterFilling basis,
      (∀ k : G, A.transportIndicatorFilling k e.val = e.val) ∧
      (∀ k : G, A.transportIndicatorFilling k v.val = v.val) ∧
      torusIndicatorBoundaryInAmbientCompletion basis (IndicatorFilling.project _ f.val) =
        torusIndicatorBoundaryInAmbientCompletion basis (IndicatorFilling.project _ e.val) +
          torusIndicatorBoundaryInAmbientCompletion basis (IndicatorFilling.project _ v.val) ∧
      (torusAreaDensityPerimeter e.val.val).toReal + ‖v.val.val‖ <
        ‖torusIndicatorBoundaryInAmbientCompletion basis (IndicatorFilling.project _ f.val)‖ + ε := by
  let _ := torusIndicatorFlatMetric (basis := basis)
  let δ : ℝ := ε / 3
  have hδ : 0 < δ := by dsimp only [δ]; positivity
  obtain ⟨p, hp, hPinv, hPclose, hPerP⟩ := A.exists_invariantPolyhedralIndicator_approximation f.val hf hδ
  let P : torusPolyhedralDensities basis := ⟨p.val, hp⟩
  have hP (k : G) : A.transportDensity k 1 P.val = P.val := congrArg Subtype.val (hPinv k)
  have hZero (k : G) : A.transportDensity k 1 (0 : torusPolyhedralDensities basis).val = 0 := by
    simp [transportDensity]
  have hB₀ : torusIndicatorBoundaryInAmbientCompletion basis
      (torusPolyhedralParity (0 : torusPolyhedralDensities basis)) = 0 := by
    simp only [torusIndicatorBoundaryInAmbientCompletion_polyhedralParity, map_zero, Completion.coe_zero]
  have hB_P : indicatorBoundary p = torusIndicatorBoundaryInAmbientCompletion basis (torusPolyhedralParity P) := by
    apply congrArg (torusIndicatorBoundaryInAmbientCompletion basis)
    apply congrArg (IndicatorFilling.project (latticeArea basis))
    exact (Subtype.ext (densityParity_eq_of_indicator p)).symm
  have hInf : sInf (A.invariantPolyhedralFlatCosts P 0) = ‖indicatorBoundary p‖ := by
    rw [A.invariantPolyhedralFlatCost_eq_flatDist P 0 hP hZero]
    change dist (torusPolyhedralParity P) (torusPolyhedralParity (0 : torusPolyhedralDensities basis)) = _
    rw [← isometry_torusIndicatorBoundaryInAmbientCompletion.dist_eq, hB₀, dist_zero_right, hB_P]
  have hNE : (A.invariantPolyhedralFlatCosts P 0).Nonempty := by
    exact ⟨_, 0, P, hZero, hP, by rw [zero_add, sub_zero], rfl⟩
  obtain ⟨r, ⟨e, v, hE, hV, hEq, rfl⟩, hBest⟩ := exists_lt_of_csInf_lt hNE
    (show sInf (A.invariantPolyhedralFlatCosts P 0) < ‖indicatorBoundary p‖ + δ by rw [hInf]; linarith)
  let E := densityParityFilling e.val (ae_integer_of_mem_torusPolyhedralDensities e.property)
  let V := densityParityFilling v.val (ae_integer_of_mem_torusPolyhedralDensities v.property)
  have hInv {u : torusPolyhedralDensities basis} (hu : ∀ k : G, A.transportDensity k 1 u.val = u.val) :
      ∀ k : G, A.transportIndicatorFilling k (densityParityFilling u.val
        (ae_integer_of_mem_torusPolyhedralDensities u.property)) =
          densityParityFilling u.val (ae_integer_of_mem_torusPolyhedralDensities u.property) := by
    intro k
    apply Subtype.ext
    change A.transportDensity k 1 (densityParity u.val) = densityParity u.val
    rw [A.transportDensity_one_densityParity, hu]
  have hBₚ : indicatorBoundary p = indicatorBoundary E + indicatorBoundary V := by
    change indicatorBoundary p = torusIndicatorBoundaryInAmbientCompletion basis (torusPolyhedralParity e) +
      torusIndicatorBoundaryInAmbientCompletion basis (torusPolyhedralParity v)
    rw [hB_P]
    simp only [torusIndicatorBoundaryInAmbientCompletion_polyhedralParity, ← Completion.coe_add]
    congr 1
    rw [← map_add, ← map_add]
    have h := congrArg (torusPolyhedralBoundaryInclusion basis) hEq
    rw [torusPolyhedralBoundaryInclusion_boundaryModTwo, torusPolyhedralBoundaryInclusion_boundaryModTwo, sub_zero] at h
    exact h.symm
  let D := torusFillingSymmetricDifference f.val p
  let W := torusFillingSymmetricDifference V D
  have hD : ‖D.val‖ ≤ ‖f.val.val - p.val‖ := norm_densityParity_le _
  have hW : ‖W.val‖ ≤ ‖V.val‖ + ‖D.val‖ := by
    change ‖densityParity (V.val - D.val)‖ ≤ _
    exact (norm_densityParity_le _).trans (norm_sub_le _ _)
  have hBD : indicatorBoundary D = indicatorBoundary f.val + indicatorBoundary p :=
    indicatorBoundary_symmDiff f.val p
  have hFp : indicatorBoundary f.val = indicatorBoundary E + indicatorBoundary W := by
    change _ = indicatorBoundary E + indicatorBoundary (torusFillingSymmetricDifference V D)
    rw [indicatorBoundary_symmDiff, hBD, ← add_assoc, ← hBₚ]
    rw [add_comm (indicatorBoundary f.val) (indicatorBoundary p), ← add_assoc,
      torusAmbientFlatChains_add_self, zero_add]
  have hNormP : ‖indicatorBoundary p‖ ≤ ‖indicatorBoundary f.val‖ + ‖D.val‖ := by
    have hFlip : indicatorBoundary p = indicatorBoundary f.val + indicatorBoundary D := by
      rw [hBD, ← add_assoc, torusAmbientFlatChains_add_self, zero_add]
    rw [hFlip]
    exact (norm_add_le _ _).trans (add_le_add le_rfl (norm_torusIndicatorBoundaryInAmbientCompletion_le_area D))
  have hPer {u : torusPolyhedralDensities basis} :
      torusAreaDensityPerimeter (densityParity u.val) ≤ (torusPolyhedralBoundary basis u).val.variation univ := by
    obtain ⟨U, hFin, hU, hLe⟩ := exists_torusAreaDensityParityBoundary_variation_le u.val
      (torusPolyhedralBoundary basis u).val (torusPolyhedralBoundary_apply u)
    let _ := hFin
    rw [torusAreaDensityPerimeter_eq_variation_univ _ U hU]
    exact hLe univ
  have hEFin : torusAreaDensityPerimeter E.val ≠ ∞ :=
    ne_of_lt (hPer.trans_lt (measure_lt_top (torusPolyhedralBoundary basis e).val.variation _))
  have hVFin : torusAreaDensityPerimeter V.val ≠ ∞ :=
    ne_of_lt (hPer.trans_lt (measure_lt_top (torusPolyhedralBoundary basis v).val.variation _))
  have hPFin : torusAreaDensityPerimeter p.val ≠ ∞ := ne_top_of_le_ne_top f.property hPerP
  have hDFin : torusAreaDensityPerimeter D.val ≠ ∞ := torusFillingMassCost_ne_top f.val p f.property hPFin
  have hWFin : torusAreaDensityPerimeter W.val ≠ ∞ := torusFillingMassCost_ne_top V D hVFin hDFin
  have hEL : (torusAreaDensityPerimeter E.val).toReal ≤ (torusPolyhedralBoundary basis e).val.variation.real univ :=
    ENNReal.toReal_mono (measure_ne_top _ _) hPer
  have hVA : ‖V.val‖ ≤ ‖v.val‖ := norm_densityParity_le _
  refine ⟨⟨E, hEFin⟩, ⟨W, hWFin⟩, hInv hE, A.invariant_symmDiff V D (hInv hV)
    (A.invariant_symmDiff f.val p hf hPinv), hFp, ?_⟩
  change (torusAreaDensityPerimeter E.val).toReal + ‖W.val‖ < ‖indicatorBoundary f.val‖ + ε
  linarith only [hEL, hW, hVA, hD, hPclose, hNormP, hBest, show 3 * δ = ε by dsimp only [δ]; ring]

end MinMax.FlatTorus.AffineTorusAction
