import MinMax.FlatTorus.IndicatorMassMetric
import MinMax.FlatTorus.TorusRectifiableFlatCosts

/-! # Symmetric difference of fillings in the ambient flat group -/

namespace MinMax.FlatTorus

open Filter MeasureTheory Metric Set Topology UniformSpace
open scoped ENNReal

variable {basis : LatticeBasis}

attribute [local instance] torusAmbientPolyhedralFlatGroup

/-- The symmetric difference is also the binary reduction of the sum. -/
theorem torusFillingSymmetricDifference_val_eq_densityParity_add
    (f g : IndicatorFilling (latticeArea basis)) :
    (torusFillingSymmetricDifference f g).val = densityParity (f.val + g.val) := by
  have hInt (h : IndicatorFilling (latticeArea basis)) : ∀ᵐ x ∂latticeArea basis, ∃ k : ℤ, h.val x = k :=
    h.property.mono fun _ h => h.elim (fun e => ⟨0, by simpa only [Int.cast_zero] using e⟩)
      (fun e => ⟨1, by simpa only [Int.cast_one] using e⟩)
  have h := densityParity_add_parities f.val (-g.val) (hInt f) (ae_integerDensity_neg (hInt g))
  rw [densityParity_eq_of_indicator f, densityParity_neg _ (hInt g), densityParity_eq_of_indicator g,
    ← sub_eq_add_neg] at h
  exact h.symm

/-- Addition of ambient boundaries corresponds to symmetric difference of their fillings. -/
theorem torusIndicatorBoundaryInAmbientCompletion_symmDiff (f g : IndicatorFilling (latticeArea basis)) :
    torusIndicatorBoundaryInAmbientCompletion basis (IndicatorFilling.project _ (torusFillingSymmetricDifference f g)) =
      torusIndicatorBoundaryInAmbientCompletion basis (IndicatorFilling.project _ f) +
        torusIndicatorBoundaryInAmbientCompletion basis (IndicatorFilling.project _ g) := by
  let _ := torusIndicatorFlatMetric (basis := basis)
  let μ := latticeArea basis
  let J := torusIndicatorBoundaryInAmbientCompletion basis
  let B := J ∘ IndicatorFilling.project μ
  let F (u : torusPolyhedralDensities basis) :=
    densityParityFilling u.val (ae_integer_of_mem_torusPolyhedralDensities u.property)
  have hDense : DenseRange F := by
    apply Metric.denseRange_iff.mpr
    intro h ε hε
    obtain ⟨v, hv, hNear⟩ := exists_finitePerimeter_indicator_norm_sub_lt h (half_pos hε)
    obtain ⟨u, hu, _⟩ := exists_torusPolyhedralIndicator_approximation v hv (half_pos hε)
    have hV : dist h v < ε / 2 := by
      rw [Subtype.dist_eq, dist_eq_norm, norm_sub_rev]
      exact hNear
    have hU : dist v (F u) < ε / 2 := by
      rw [Subtype.dist_eq, dist_eq_norm]
      exact hu
    exact ⟨u, (dist_triangle h v (F u)).trans_lt (by linarith only [hV, hU])⟩
  have hB : Continuous B := isometry_torusIndicatorBoundaryInAmbientCompletion.continuous.comp continuous_quotient_mk'
  have hSymm : Continuous (fun fg : IndicatorFilling μ × IndicatorFilling μ =>
      torusFillingSymmetricDifference fg.1 fg.2) := by
    apply Continuous.subtype_mk
    exact lipschitzWith_densityParity.continuous.comp
      ((continuous_subtype_val.comp continuous_fst).sub (continuous_subtype_val.comp continuous_snd))
  change B (torusFillingSymmetricDifference f g) = B f + B g
  apply isClosed_property2 hDense (p := fun f g => B (torusFillingSymmetricDifference f g) = B f + B g)
    (isClosed_eq (hB.comp hSymm) ((hB.comp continuous_fst).add (hB.comp continuous_snd)))
  intro u v
  have hEq : torusFillingSymmetricDifference (F u) (F v) = F (u + v) := by
    apply Subtype.ext
    rw [torusFillingSymmetricDifference_val_eq_densityParity_add]
    exact densityParity_add_parities u.val v.val (ae_integer_of_mem_torusPolyhedralDensities u.property)
      (ae_integer_of_mem_torusPolyhedralDensities v.property)
  rw [hEq]
  change J (torusPolyhedralParity (u + v)) = J (torusPolyhedralParity u) + J (torusPolyhedralParity v)
  simp only [J, torusIndicatorBoundaryInAmbientCompletion_polyhedralParity, map_add, Completion.coe_add]

end MinMax.FlatTorus
