import MinMax.FlatTorus.TorusParityRepresentatives
import Mathlib.MeasureTheory.Function.AEEqOfIntegral

/-!
# Orientations of mass-attaining density representatives

Parity contracts the scalar projection in every direction. On a common
variation measure this gives pointwise constraints on the polar vectors.
Since both have unit norm, they agree or are opposite almost everywhere.
-/

namespace MinMax.FlatTorus

open Filter MeasureTheory Set Topology
open scoped ENNReal InnerProductSpace

variable {basis : LatticeBasis}

private theorem ae_projection_le_of_variation_le {X : Type*} [MeasurableSpace X]
    {μ : Measure X} {g w : X → Plane} (hg : Integrable g μ) (hw : Integrable w μ)
    (a : Plane)
    (h : (vectorMeasureProjection a (μ.withDensityᵥ w)).variation ≤
      (vectorMeasureProjection a (μ.withDensityᵥ g)).variation) :
    ∀ᵐ x ∂μ, |⟪a, w x⟫_ℝ| ≤ |⟪a, g x⟫_ℝ| := by
  have hI (u : X → Plane) (hu : Integrable u μ) :
      Integrable (fun x => |⟪a, u x⟫_ℝ|) μ := ((innerSL ℝ a).integrable_comp hu).abs
  apply ae_le_of_forall_setIntegral_le (hI w hw) (hI g hg)
  intro s hs _
  have hEval (u : X → Plane) (hu : Integrable u μ) :
      (vectorMeasureProjection a (μ.withDensityᵥ u)).variation s =
        ENNReal.ofReal (∫ x in s, |⟪a, u x⟫_ℝ| ∂μ) := by
    rw [variation_vectorMeasureProjection_withDensity hu, withDensity_apply _ hs,
      ofReal_integral_eq_lintegral_ofReal (hI u hu).integrableOn (Eventually.of_forall fun _ => abs_nonneg _)]
  have hM := Measure.le_iff.mp h s hs
  rw [hEval w hw, hEval g hg] at hM
  simpa only [ENNReal.toReal_ofReal (integral_nonneg fun _ => abs_nonneg _)] using
    (ENNReal.toReal_mono ENNReal.ofReal_ne_top hM)

private theorem unit_eq_or_neg_of_all_projections_le {g w : Plane}
    (hg : ‖g‖ = 1) (hw : ‖w‖ = 1) (h : ∀ a : Plane, |⟪a, w⟫_ℝ| ≤ |⟪a, g⟫_ℝ|) :
    g = w ∨ g = -w := by
  have hAbs : |⟪w, g⟫_ℝ| = 1 := le_antisymm
    (by simpa only [hg, hw, mul_one] using abs_real_inner_le_norm w g)
    (by simpa only [real_inner_self_eq_norm_sq, hw, one_pow, abs_one] using h w)
  by_cases hSign : 0 ≤ ⟪w, g⟫_ℝ
  · rw [abs_of_nonneg hSign] at hAbs
    left
    symm
    apply sub_eq_zero.mp
    have hNorm := norm_sub_sq_real w g
    rw [hg, hw, hAbs] at hNorm
    exact norm_eq_zero.mp (by nlinarith only [hNorm, norm_nonneg (w - g)])
  · rw [abs_of_neg (lt_of_not_ge hSign)] at hAbs
    right
    have hNorm := norm_add_sq_real w g
    rw [hg, hw] at hNorm
    have he : w + g = 0 := norm_eq_zero.mp (by nlinarith only [hNorm, hAbs, norm_nonneg (w + g)])
    exact eq_neg_of_add_eq_zero_right (add_comm w g ▸ he)

/-- Scalar projection domination forces two unit polar vectors over the
same measure to agree up to sign almost everywhere. -/
theorem ae_unitDensity_eq_or_neg_of_projectionVariation_le {X : Type*} [MeasurableSpace X]
    {μ : Measure X} {g w : X → Plane} (hg : Integrable g μ) (hw : Integrable w μ)
    (hgN : ∀ᵐ x ∂μ, ‖g x‖ = 1) (hwN : ∀ᵐ x ∂μ, ‖w x‖ = 1)
    (h : ∀ a : Plane, (vectorMeasureProjection a (μ.withDensityᵥ w)).variation ≤
      (vectorMeasureProjection a (μ.withDensityᵥ g)).variation) :
    ∀ᵐ x ∂μ, g x = w x ∨ g x = -w x := by
  obtain ⟨S, hS, hd⟩ := TopologicalSpace.exists_countable_dense Plane
  let : Countable S := hS.to_subtype
  have hA := ae_all_iff.mpr (fun a : S => ae_projection_le_of_variation_le hg hw a.val (h a.val))
  filter_upwards [hA, hgN, hwN] with x hx hgx hwx
  apply unit_eq_or_neg_of_all_projections_le hgx hwx
  let A := {a : Plane | |⟪a, w x⟫_ℝ| ≤ |⟪a, g x⟫_ℝ|}
  have hClosed : IsClosed A := isClosed_le
    ((continuous_id.inner continuous_const).abs) ((continuous_id.inner continuous_const).abs)
  have hSubset : closure S ⊆ A := hClosed.closure_subset_iff.mpr fun a ha => hx ⟨a, ha⟩
  intro a
  exact hSubset (by rw [hd.closure_eq]; trivial)

/-- A mass-attaining even-label representative is a measurable sign
times the parity boundary's polar vector, over their common variation. -/
theorem exists_signed_torusDensityRepresentative (U W : VectorMeasure (Torus basis) Plane)
    [IsFiniteMeasure U.variation] [IsFiniteMeasure W.variation]
    (z : lattice basis) (hz : U univ = (2 : ℝ) • (z : Plane))
    (f : IndicatorFilling (latticeArea basis))
    (hU : HasTorusDensityParity U (IndicatorFilling.project (latticeArea basis) f))
    (hW : ∀ ω : SmoothTorusOneForm basis,
      areaDensityBoundary ω.val ω.property f.val = vectorMeasureOneFormEval W ω.val)
    (hm : U.variation.real univ = W.variation.real univ)
    (w : Torus basis → Plane) (hw : Measurable w) (hwI : Integrable w W.variation)
    (hwD : W.variation.withDensityᵥ w = W) (hwN : ∀ᵐ x ∂W.variation, ‖w x‖ = 1) :
    ∃ s : Torus basis → ℝ, Measurable s ∧ (∀ x, s x = 1 ∨ s x = -1) ∧
      W.variation.withDensityᵥ (fun x => s x • w x) = U := by
  obtain ⟨g, hg, hgI, hgD, hgN⟩ := exists_planeVectorMeasure_polar U
  have hVar := parityRepresentative_variation_eq U W z hz f hU hW hm
  rw [hVar] at hgI hgD hgN
  have hS : ∀ᵐ x ∂W.variation, g x = w x ∨ g x = -w x := by
    apply ae_unitDensity_eq_or_neg_of_projectionVariation_le hgI hwI hgN hwN
    intro a
    rw [hgD, hwD]
    exact parityFilling_projectionVariation_le_of_even_label U W z hz f hU hW a
  let s (x : Torus basis) : ℝ := if g x = w x then 1 else -1
  have hMs : MeasurableSet {x | g x = w x} := measurableSet_eq_fun hg hw
  refine ⟨s, Measurable.ite hMs measurable_const measurable_const, fun x => ?_, ?_⟩
  · by_cases h : g x = w x <;> simp [s, h]
  · rw [← hgD]
    apply WithDensityᵥEq.congr_ae
    filter_upwards [hS] with x hx
    by_cases h : g x = w x
    · simp [s, h]
    · rcases hx with hx | hx
      · exact (h hx).elim
      · rw [show s x = -1 from ite_eq_right h, neg_one_smul, hx]

end MinMax.FlatTorus
