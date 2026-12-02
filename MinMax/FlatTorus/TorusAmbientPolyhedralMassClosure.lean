import MinMax.FlatTorus.TorusAmbientPolyhedralCompletion
import MinMax.FlatTorus.TorusFinitePerimeterPaths

/-! # Mass sublevels of the polyhedral boundary closure -/

namespace MinMax.FlatTorus

open MeasureTheory Set Topology
open scoped ENNReal UniformSpace

variable {basis : LatticeBasis}

/-- The ambient mass sublevel on a polyhedral boundary is exactly the
perimeter sublevel of its parity filling. -/
theorem exists_torusPolyhedralRepresentative_mass_le_iff
    (x : TorusPolyhedralBoundariesModTwo basis) (B : ℝ≥0∞) :
    (∃ U : torusPolyhedralOneChains basis,
      torusPolyhedralOneChainModTwo basis U = torusPolyhedralBoundaryInclusion basis x ∧
      U.val.variation univ ≤ B) ↔ torusIndicatorClassPerimeter (torusParityOfPolyhedralBoundary x) ≤ B := by
  obtain ⟨⟨_, a, rfl⟩, rfl⟩ := QuotientAddGroup.mk_surjective x
  let f := densityParityFilling a.val (ae_integer_of_mem_torusPolyhedralDensities a.property)
  let p := torusPolyhedralParityDensity a
  let P := torusPolyhedralBoundary basis p
  let E := torusPolyhedralOneChainModTwo basis
  let X := torusPolyhedralBoundaryModTwo basis a
  have hEP : E P = torusPolyhedralBoundaryInclusion basis X := by
    have hp : torusPolyhedralBoundaryModTwo basis p = X :=
      (torusPolyhedralBoundaryModTwo_eq_iff p a).mpr (torusPolyhedralParity_parityDensity a)
    rw [← hp, torusPolyhedralBoundaryInclusion_boundaryModTwo]
  have hPer : torusIndicatorClassPerimeter (torusParityOfPolyhedralBoundary X) = P.val.variation univ := by
    rw [torusParityOfPolyhedralBoundary_boundaryModTwo]
    change torusAreaDensityPerimeter f.val = P.val.variation univ
    exact torusAreaDensityPerimeter_eq_variation_univ _ _ (torusPolyhedralBoundary_apply p)
  change (∃ U : torusPolyhedralOneChains basis,
      E U = torusPolyhedralBoundaryInclusion basis X ∧ U.val.variation univ ≤ B) ↔
        torusIndicatorClassPerimeter (torusParityOfPolyhedralBoundary X) ≤ B
  rw [hPer]
  constructor
  · rintro ⟨U, hU, hB⟩
    obtain ⟨W, hW⟩ := (torusPolyhedralOneChainModTwo_eq_iff U P).mp (hU.trans hEP.symm)
    have hEven : U = P + W + W := by rw [sub_eq_iff_eq_add.mp hW]; abel
    exact ((variation_torusPolyhedralIndicatorBoundary_le_of_ambient_even_difference f P U W
      (torusPolyhedralBoundary_apply p) hEven) univ).trans hB
  · intro h
    exact ⟨P, hEP, h⟩

/-- Closing the ambient mass sublevel of polyhedral boundaries gives
the corresponding indicator perimeter sublevel inside the ambient flat group. -/
theorem closure_torusAmbientPolyhedralBoundary_mass_le (B : ℝ≥0∞) :
    letI := torusAmbientPolyhedralFlatGroup basis
    closure (torusPolyhedralBoundaryInAmbientCompletion basis '' {x |
      ∃ U : torusPolyhedralOneChains basis,
        torusPolyhedralOneChainModTwo basis U = torusPolyhedralBoundaryInclusion basis x ∧
        U.val.variation univ ≤ B}) =
      torusIndicatorBoundaryInAmbientCompletion basis '' {a | torusIndicatorClassPerimeter a ≤ B} := by
  let _ := torusAmbientPolyhedralFlatGroup basis
  let _ := torusIndicatorFlatMetric (basis := basis)
  let _ := completeSpace_torusIndicatorFlatMetric (basis := basis)
  let J := torusIndicatorBoundaryInAmbientCompletion basis
  let I := torusPolyhedralBoundaryInAmbientCompletion basis
  let P := torusParityOfPolyhedralBoundary (basis := basis)
  let S : Set (TorusPolyhedralBoundariesModTwo basis) := {x |
    ∃ U : torusPolyhedralOneChains basis,
      torusPolyhedralOneChainModTwo basis U = torusPolyhedralBoundaryInclusion basis x ∧
      U.val.variation univ ≤ B}
  have hI : I '' S = J '' (P '' S) := by
    rw [Set.image_image]
    exact congrArg (· '' S) (funext fun x => (torusIndicatorBoundaryInAmbientCompletion_polyhedral x).symm)
  have hS : P '' S = {c | c ∈ range (torusPolyhedralParity (basis := basis)) ∧ torusIndicatorClassPerimeter c ≤ B} := by
    rw [← range_torusParityOfPolyhedralBoundary]
    ext a
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact ⟨mem_range_self x, (exists_torusPolyhedralRepresentative_mass_le_iff x B).mp hx⟩
    · rintro ⟨⟨x, rfl⟩, hx⟩
      exact ⟨x, (exists_torusPolyhedralRepresentative_mass_le_iff x B).mpr hx, rfl⟩
  change closure (I '' S) = J '' _
  rw [hI, isometry_torusIndicatorBoundaryInAmbientCompletion.isClosedEmbedding.closure_image_eq, hS,
    closure_torusPolyhedralParity_perimeter_le]

/-- Finite-perimeter torus indicator boundaries form a path-connected set
in the ambient flat completion. -/
theorem isPathConnected_ambientFinitePerimeterIndicatorBoundaries :
    letI := torusAmbientPolyhedralFlatGroup basis
    IsPathConnected (torusIndicatorBoundaryInAmbientCompletion basis '' {c |
      torusIndicatorClassPerimeter c ≠ ∞}) := by
  let _ := torusAmbientPolyhedralFlatGroup basis
  let _ := torusIndicatorFlatMetric (basis := basis)
  have hSet : {c | torusIndicatorClassPerimeter c ≠ ∞} =
      {c | ∃ f : FinitePerimeterFilling basis, IndicatorFilling.project (latticeArea basis) f.val = c} := by
    ext c
    constructor
    · intro h
      obtain ⟨f, rfl⟩ := Quotient.mk''_surjective c
      exact ⟨⟨f, h⟩, rfl⟩
    · rintro ⟨f, rfl⟩
      exact f.property
  rw [hSet]
  exact (isPathConnected_finitePerimeterFillingClasses basis).image
    isometry_torusIndicatorBoundaryInAmbientCompletion.continuous

private theorem torusIndicator_joined_empty (f : IndicatorFilling (latticeArea basis)) :
    Joined f (emptyFinitePerimeterFilling basis).val := by
  let μ := latticeArea basis
  let z := emptyFinitePerimeterFilling basis
  let w : FinitePerimeterFilling basis := ⟨IndicatorFilling.complement μ z.val, by
    rw [torusAreaDensityPerimeter_complement]
    exact z.property⟩
  obtain ⟨γ⟩ := finitePerimeterFilling_joined_empty w
  have hZ : ∀ᵐ x ∂μ, z.val.val x = 0 := by
    have h0 : z.val.val = 0 := rfl
    rw [h0]
    filter_upwards [Lp.coeFn_zero ℝ 1 μ] with x hx
    simpa using hx
  have hW : ∀ᵐ x ∂μ, w.val.val x = 1 := by
    have h1 : w.val.val = Lp.const 1 μ (1 : ℝ) := by
      change Lp.const 1 μ (1 : ℝ) - 0 = _
      rw [sub_zero]
    rw [h1]
    exact Lp.coeFn_const _ _ _
  have hStart : f.inter w.val = f := by
    apply Subtype.ext
    apply Lp.ext
    filter_upwards [f.coeFn_inter w.val, hW] with x hx hw
    rw [hx, hw, mul_one]
  have hEnd : f.inter z.val = z.val := by
    apply Subtype.ext
    apply Lp.ext
    filter_upwards [f.coeFn_inter z.val, hZ] with x hx hz
    rw [hx, hz, mul_zero]
  refine ⟨⟨⟨fun t => f.inter (γ t).val,
    f.continuous_inter_right.comp (continuous_subtype_val.comp γ.continuous)⟩, ?_, ?_⟩⟩
  · change f.inter (γ 0).val = f
    rw [γ.source, hStart]
  · change f.inter (γ 1).val = z.val
    rw [γ.target, hEnd]

/-- The complete polyhedral boundary closure is path connected even when
its elements are allowed to have infinite perimeter. -/
theorem isPathConnected_range_torusIndicatorBoundaryInAmbientCompletion :
    letI := torusAmbientPolyhedralFlatGroup basis
    IsPathConnected (range (torusIndicatorBoundaryInAmbientCompletion basis)) := by
  let _ := torusAmbientPolyhedralFlatGroup basis
  let _ := torusIndicatorFlatMetric (basis := basis)
  let μ := latticeArea basis
  let _ : PathConnectedSpace (IndicatorFilling μ) :=
    ⟨⟨(emptyFinitePerimeterFilling basis).val⟩, fun f g =>
      (torusIndicator_joined_empty f).trans (torusIndicator_joined_empty g).symm⟩
  have hQ : Continuous (IndicatorFilling.project μ) := continuous_quotient_mk'
  let _ : PathConnectedSpace (IndicatorFilling.ComplementQuotient μ) :=
    Quotient.mk''_surjective.pathConnectedSpace hQ
  exact isPathConnected_range isometry_torusIndicatorBoundaryInAmbientCompletion.continuous

end MinMax.FlatTorus
