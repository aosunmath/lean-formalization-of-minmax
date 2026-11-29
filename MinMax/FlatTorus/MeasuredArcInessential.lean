import MinMax.FlatTorus.LoopFamilyFilling

/-!
# Inessentiality under null changes of carrier

The restricted length measure is unchanged when a carrier is enlarged
by a length-null set. The measure formulation of arc inessentiality
therefore gives the arc-chain condition on every such enlargement.
-/

namespace MinMax.FlatTorus

open Filter Function MeasureTheory Set
open scoped ENNReal

variable {basis : LatticeBasis}

theorem ArcGeneratedMeasure.mono {H S : Set (Torus basis)} {U : VectorMeasure (Torus basis) Plane}
    (hU : ArcGeneratedMeasure H U) (hHS : H ⊆ S) : ArcGeneratedMeasure S U := by
  induction hU with
  | zero => exact .zero
  | arc x hx hγ hinj hH => exact .arc x hx hγ hinj (hH.trans hHS)
  | add _ _ ihU ihV => exact .add ihU ihV
  | neg _ ih => exact .neg ih

/-- A measurable carrier is inessential for finite arc-generated cycles
whose variation is dominated by a finite multiple of its length measure. -/
def MeasuredArcInessential (H : Set (Torus basis)) : Prop :=
  ∀ V : VectorMeasure (Torus basis) Plane, ArcGeneratedMeasure (univ : Set (Torus basis)) V →
    (∃ n : ℕ, V.variation ≤ (n : ℝ≥0∞) • (μH[1] : Measure (Torus basis)).restrict H) →
    (∀ ψ : C(Torus basis, ℝ), ψ ∈ differentiableTestAlgebra basis →
      vectorMeasureOneFormEval V (testDerivative ψ) = 0) → V univ = 0

/-- Measure inessentiality implies arc inessentiality on every carrier
that agrees almost everywhere for length measure. -/
theorem MeasuredArcInessential.arcInessential_of_ae_eq {H S : Set (Torus basis)}
    (hH : MeasuredArcInessential H) (hS : S =ᵐ[(μH[1] : Measure (Torus basis))] H) : ArcInessential S := by
  intro V hV hLength hTest
  rw [Measure.restrict_congr_set hS] at hLength
  exact hH V (hV.mono (subset_univ _)) hLength hTest

theorem MeasuredArcInessential.arcInessential {H : Set (Torus basis)}
    (hH : MeasuredArcInessential H) : ArcInessential H :=
  hH.arcInessential_of_ae_eq EventuallyEq.rfl

/-- View the same loops as carried by a larger set. -/
def SupportedLoopFamily.of_subset {H S : Set (Torus basis)} (D : SupportedLoopFamily H)
    (hHS : H ⊆ S) : SupportedLoopFamily S where
  Index := D.Index
  countable := D.countable
  base := D.base
  loop := D.loop
  lipschitzBound := D.lipschitzBound
  lipschitz := D.lipschitz
  simple := D.simple
  supported := fun j => (D.supported j).trans hHS
  summableLength := D.summableLength

theorem SupportedLoopFamily.represents_of_subset {H S : Set (Torus basis)} {D : SupportedLoopFamily H}
    {V : VectorMeasure (Torus basis) Plane} (hD : D.Represents V) (hHS : H ⊆ S) :
    (D.of_subset hHS).Represents V := hD

/-- Changing the ambient carrier of a fixed loop family preserves its filling. -/
theorem SupportedLoopFamily.filling_of_subset {H S : Set (Torus basis)} (D : SupportedLoopFamily H)
    (hHS : H ⊆ S) (hH : (μH[1] : Measure (Torus basis)) H < ∞) (hS : (μH[1] : Measure (Torus basis)) S < ∞)
    (hHI : ArcInessential H) (hSI : ArcInessential S) :
    (D.of_subset hHS).filling hS hSI = D.filling hH hHI := rfl

end MinMax.FlatTorus
