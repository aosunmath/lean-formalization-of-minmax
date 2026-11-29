import MinMax.FlatTorus.TorusDensityPerimeter
import Mathlib.Topology.Semicontinuity.Basic

/-!
# Perimeter on the complement quotient

Perimeter is lower semicontinuous for `L¹` convergence and is unchanged
under taking complements. It therefore defines a lower semicontinuous
mass on the space of torus filling classes.
-/

namespace MinMax.FlatTorus

open Filter MeasureTheory Set Topology
open scoped ENNReal

variable {basis : LatticeBasis}

theorem lowerSemicontinuous_torusAreaDensityPerimeter :
    LowerSemicontinuous (torusAreaDensityPerimeter (basis := basis)) := by
  apply lowerSemicontinuous_iSup
  intro ω
  exact (ENNReal.continuous_ofReal.comp (areaDensityBoundary ω.val.val ω.val.property).continuous.abs).lowerSemicontinuous

/-- Constant torus densities have zero distributional boundary. -/
theorem areaDensityBoundary_const (c : ℝ) (ω : SmoothTorusOneForm basis) :
    areaDensityBoundary ω.val ω.property (Lp.const 1 (latticeArea basis) c) = 0 := by
  rw [areaDensityBoundary_apply]
  have he : (fun q => Lp.const 1 (latticeArea basis) c q * exteriorDerivativeCoefficient ω.val q)
      =ᵐ[latticeArea basis] fun q => c * exteriorDerivativeCoefficient ω.val q := by
    filter_upwards [Lp.coeFn_const (p := 1) (μ := latticeArea basis) c] with q hq
    exact congrArg (· * exteriorDerivativeCoefficient ω.val q) hq
  rw [integral_congr_ae he, integral_const_mul,
    integral_exteriorDerivativeCoefficient_eq_zero ω.val ω.property, mul_zero]

/-- Complementation reverses the boundary and preserves the perimeter. -/
theorem torusAreaDensityPerimeter_complement (f : IndicatorFilling (latticeArea basis)) :
    torusAreaDensityPerimeter (IndicatorFilling.complement (latticeArea basis) f).val =
      torusAreaDensityPerimeter f.val := by
  unfold torusAreaDensityPerimeter
  congr 1
  funext ω
  change ENNReal.ofReal |areaDensityBoundary ω.val.val ω.val.property (Lp.const 1 (latticeArea basis) 1 - f.val)| = _
  rw [map_sub, areaDensityBoundary_const 1 ω.val, zero_sub, abs_neg]

/-- The perimeter of a torus indicator class, independent of the choice of filling. -/
noncomputable def torusIndicatorClassPerimeter :
    IndicatorFilling.ComplementQuotient (latticeArea basis) → ℝ≥0∞ :=
  Quotient.lift (fun f => torusAreaDensityPerimeter f.val) fun f g h => by
    have he := (IndicatorFilling.project_eq_iff (latticeArea basis)).mp (Quotient.sound h)
    rcases he with rfl | rfl
    · rfl
    · exact torusAreaDensityPerimeter_complement g

@[simp] theorem torusIndicatorClassPerimeter_project (f : IndicatorFilling (latticeArea basis)) :
    torusIndicatorClassPerimeter (IndicatorFilling.project (latticeArea basis) f) =
      torusAreaDensityPerimeter f.val := rfl

/-- Perimeter is lower semicontinuous in the complement class topology. -/
theorem lowerSemicontinuous_torusIndicatorClassPerimeter :
    LowerSemicontinuous (torusIndicatorClassPerimeter (basis := basis)) := by
  apply lowerSemicontinuous_iff_isOpen_preimage.mpr
  intro a
  apply isQuotientMap_quotient_mk'.isCoinducing.isOpen_preimage.mp
  change IsOpen ((fun f : IndicatorFilling (latticeArea basis) => torusAreaDensityPerimeter f.val) ⁻¹' Ioi a)
  exact (lowerSemicontinuous_torusAreaDensityPerimeter.comp continuous_subtype_val).isOpen_preimage a

end MinMax.FlatTorus
