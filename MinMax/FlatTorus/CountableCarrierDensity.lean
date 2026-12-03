import Mathlib.Data.Set.Card
import Mathlib.MeasureTheory.Function.AEEqOfLIntegral
import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.MeasureTheory.Measure.Count

/-!
# Multiplicity of a countable carrier

A countable sum of restrictions of one measure has density equal to the
pointwise number of carriers through each point.  A summable family has finite
pointwise multiplicity almost everywhere.
-/

namespace MinMax.FlatTorus

open MeasureTheory Set
open scoped ENNReal

variable {X J : Type*} [MeasurableSpace X] [Countable J]

/-- The extended nonnegative number of sets in a family which contain a point. -/
noncomputable def carrierMultiplicity (S : J → Set X) (x : X) : ℝ≥0∞ :=
  ∑' j, (S j).indicator (fun _ => (1 : ℝ≥0∞)) x

/-- The indices of the members of a family which contain a point. -/
def carrierIndices (S : J → Set X) (x : X) : Set J := {j | x ∈ S j}

theorem measurable_carrierMultiplicity {S : J → Set X} (hS : ∀ j, MeasurableSet (S j)) :
    Measurable (carrierMultiplicity S) := by
  unfold carrierMultiplicity
  exact Measurable.tsum fun j => measurable_const.indicator (hS j)

omit [MeasurableSpace X] [Countable J] in
/-- The multiplicity is the extended cardinality of the set of active indices. -/
theorem carrierMultiplicity_eq_encard (S : J → Set X) (x : X) :
    carrierMultiplicity S x = (carrierIndices S x).encard := by
  calc
    carrierMultiplicity S x =
        ∑' j, (carrierIndices S x).indicator (fun _ => (1 : ℝ≥0∞)) j := by
      apply tsum_congr
      intro j
      by_cases hx : x ∈ S j <;> simp [carrierIndices, Set.indicator, hx]
    _ = ∑' _ : carrierIndices S x, (1 : ℝ≥0∞) :=
      (tsum_subtype (carrierIndices S x) (fun _ => (1 : ℝ≥0∞))).symm
    _ = (carrierIndices S x).encard := ENNReal.tsum_set_one _

omit [MeasurableSpace X] [Countable J] in
/-- At a point of finite overlap, multiplicity is the natural cardinality of
the active finite set. -/
theorem carrierMultiplicity_eq_card (S : J → Set X) (x : X)
    (h : (carrierIndices S x).Finite) :
    carrierMultiplicity S x = (h.toFinset.card : ℝ≥0∞) := by
  rw [carrierMultiplicity_eq_encard, h.encard_eq_coe_toFinset_card]
  rfl

/-- A countable sum of restrictions of one measure has the pointwise carrier
multiplicity as its density. -/
theorem sum_restrict_eq_withDensity_carrierMultiplicity (μ : Measure X)
    {S : J → Set X} (hS : ∀ j, MeasurableSet (S j)) :
    Measure.sum (fun j => μ.restrict (S j)) = μ.withDensity (carrierMultiplicity S) := by
  calc
    Measure.sum (fun j => μ.restrict (S j)) =
        Measure.sum (fun j => μ.withDensity ((S j).indicator fun _ => (1 : ℝ≥0∞))) := by
      congr 1
      funext j
      exact (withDensity_indicator_one (hS j)).symm
    _ = μ.withDensity (carrierMultiplicity S) := by
      have hfun : carrierMultiplicity S =
          ∑' j, (S j).indicator (fun _ => (1 : ℝ≥0∞)) := by
        funext x
        rw [Pi.tsum_apply (Pi.summable.2 fun _ => ENNReal.summable)]
        rfl
      rw [hfun]
      exact (withDensity_tsum (μ := μ) (f := fun j =>
        (S j).indicator fun _ => (1 : ℝ≥0∞))
          (fun j => measurable_const.indicator (hS j))).symm

/-- The same density formula based on the restriction to the union of the
carriers; the ambient measure need not be sigma-finite. -/
theorem sum_restrict_eq_restrict_withDensity_carrierMultiplicity (μ : Measure X)
    {S : J → Set X} (hS : ∀ j, MeasurableSet (S j)) :
    Measure.sum (fun j => μ.restrict (S j)) =
      (μ.restrict (⋃ j, S j)).withDensity (carrierMultiplicity S) := by
  rw [sum_restrict_eq_withDensity_carrierMultiplicity μ hS,
    ← withDensity_indicator (MeasurableSet.iUnion hS)]
  congr 1
  funext x
  by_cases hx : x ∈ ⋃ j, S j
  · simp [hx]
  · have hnone : ∀ j, x ∉ S j := by
      intro j hxj
      exact hx (mem_iUnion.mpr ⟨j, hxj⟩)
    simp [hx, carrierMultiplicity, hnone]

/-- Tonelli's formula for carrier multiplicity. -/
theorem lintegral_carrierMultiplicity (μ : Measure X) {S : J → Set X}
    (hS : ∀ j, MeasurableSet (S j)) :
    ∫⁻ x, carrierMultiplicity S x ∂μ = ∑' j, μ (S j) := by
  change (∫⁻ x, ∑' j, (S j).indicator (fun _ => (1 : ℝ≥0∞)) x ∂μ) = _
  rw [lintegral_tsum (fun j => (measurable_const.indicator (hS j)).aemeasurable)]
  congr 1
  funext j
  exact lintegral_indicator_one (hS j)

/-- Summable carrier masses force finite pointwise multiplicity almost
everywhere for the ambient measure. -/
theorem ae_finite_carrierIndices (μ : Measure X) {S : J → Set X}
    (hS : ∀ j, MeasurableSet (S j)) (hSum : (∑' j, μ (S j)) < ∞) :
    ∀ᵐ x ∂μ, (carrierIndices S x).Finite := by
  have hlt : ∀ᵐ x ∂μ, carrierMultiplicity S x < ∞ :=
    ae_lt_top (measurable_carrierMultiplicity hS) (by
      rw [lintegral_carrierMultiplicity μ hS]
      exact ne_of_lt hSum)
  filter_upwards [hlt] with x hx
  have hfinite : {j | (1 : ℝ≥0∞) ≤ (S j).indicator (fun _ => (1 : ℝ≥0∞)) x}.Finite :=
    ENNReal.finite_const_le_of_tsum_ne_top (ne_of_lt hx) one_ne_zero
  refine hfinite.subset ?_
  intro j hj
  change x ∈ S j at hj
  change (1 : ℝ≥0∞) ≤ (S j).indicator (fun _ => (1 : ℝ≥0∞)) x
  rw [indicator_of_mem hj]

/-- Summable carrier masses force finite pointwise multiplicity almost
everywhere on the carrier union. -/
theorem ae_finite_carrierIndices_restrict (μ : Measure X) {S : J → Set X}
    (hS : ∀ j, MeasurableSet (S j)) (hSum : (∑' j, μ (S j)) < ∞) :
    ∀ᵐ x ∂μ.restrict (⋃ j, S j), (carrierIndices S x).Finite :=
  ae_restrict_of_ae (ae_finite_carrierIndices μ hS hSum)

/-- The multiplicity density is the `ENNReal` natural cardinality of the
active carriers almost everywhere on their union. -/
theorem ae_carrierMultiplicity_eq_card (μ : Measure X) {S : J → Set X}
    (hS : ∀ j, MeasurableSet (S j)) (hSum : (∑' j, μ (S j)) < ∞) :
    ∀ᵐ x ∂μ.restrict (⋃ j, S j),
      ∃ h : (carrierIndices S x).Finite,
        carrierMultiplicity S x = (h.toFinset.card : ℝ≥0∞) := by
  filter_upwards [ae_finite_carrierIndices_restrict μ hS hSum] with x hx
  exact ⟨hx, carrierMultiplicity_eq_card S x hx⟩

/-- Equality of the summed carrier measure with a prescribed density identifies
that density almost everywhere on the union.  Sigma-finiteness is required
only for the restricted base measure. -/
theorem ae_eq_carrierMultiplicity_of_sum_restrict_eq_withDensity (μ : Measure X)
    {S : J → Set X} (hS : ∀ j, MeasurableSet (S j))
    [SigmaFinite (μ.restrict (⋃ j, S j))] {f : X → ℝ≥0∞}
    (hf : AEMeasurable f (μ.restrict (⋃ j, S j)))
    (hEq : Measure.sum (fun j => μ.restrict (S j)) =
      (μ.restrict (⋃ j, S j)).withDensity f) :
    carrierMultiplicity S =ᵐ[μ.restrict (⋃ j, S j)] f := by
  apply (withDensity_eq_iff_of_sigmaFinite
    (measurable_carrierMultiplicity hS).aemeasurable hf).mp
  rw [← hEq]
  exact (sum_restrict_eq_restrict_withDensity_carrierMultiplicity μ hS).symm

end MinMax.FlatTorus
