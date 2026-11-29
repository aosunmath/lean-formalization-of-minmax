import MinMax.FlatTorus.TorusDensityClosedGraph
import MinMax.FlatTorus.TorusParityRepresentatives

/-!
# Reversing an integral part of a density representative

A restriction that is itself an integer-density cycle with lattice label
can be reversed. The change is twice its relative density and twice its
lattice label. Disjoint restrictions give equality of variation measures.
-/

namespace MinMax.FlatTorus

open Filter MeasureTheory Set
open scoped ENNReal NNReal

variable {basis : LatticeBasis}

/-- Reversing a measurable restriction preserves the entire variation measure. -/
theorem variation_sub_two_smul_restrict {X : Type*} [MeasurableSpace X]
    (U : VectorMeasure X Plane) {S : Set X} (hS : MeasurableSet S) :
    (U - (2 : ℝ) • U.restrict S).variation = U.variation := by
  let V := U - (2 : ℝ) • U.restrict S
  have hLeft : V.restrict S = -U.restrict S := by
    change (U - (2 : ℝ) • U.restrict S).restrict S = _
    rw [VectorMeasure.restrict_sub, VectorMeasure.restrict_smul,
      VectorMeasure.restrict_restrict U hS hS, inter_self]
    apply VectorMeasure.ext
    intro E _
    rw [sub_apply, smul_apply, neg_apply, two_smul]
    abel
  have hRight : V.restrict Sᶜ = U.restrict Sᶜ := by
    change (U - (2 : ℝ) • U.restrict S).restrict Sᶜ = _
    rw [VectorMeasure.restrict_sub, VectorMeasure.restrict_smul,
      VectorMeasure.restrict_restrict U hS.compl hS, compl_inter_self, VectorMeasure.restrict_empty]
    apply VectorMeasure.ext
    intro E _
    rw [sub_apply, smul_apply, zero_apply, smul_zero, sub_zero]
  have hVarLeft : V.variation.restrict S = U.variation.restrict S := by
    rw [← VectorMeasure.variation_restrict hS, hLeft, VectorMeasure.variation_neg,
      VectorMeasure.variation_restrict hS]
  have hVarRight : V.variation.restrict Sᶜ = U.variation.restrict Sᶜ := by
    rw [← VectorMeasure.variation_restrict hS.compl, hRight, VectorMeasure.variation_restrict hS.compl]
  calc
    V.variation = V.variation.restrict S + V.variation.restrict Sᶜ :=
      (Measure.restrict_add_restrict_compl hS).symm
    _ = U.variation.restrict S + U.variation.restrict Sᶜ := by rw [hVarLeft, hVarRight]
    _ = U.variation := Measure.restrict_add_restrict_compl hS

private theorem latticeReferenceEval_sub_two_smul (p q : Plane) (ω : ContinuousOneForm basis) :
    latticeReferenceEval (p - (2 : ℝ) • q) ω = latticeReferenceEval p ω - 2 * latticeReferenceEval q ω := by
  simp only [latticeReferenceEval, map_sub, map_smul, Finsupp.sub_apply, Finsupp.smul_apply, smul_eq_mul]
  ring

/-- Subtracting twice a finite measure with an integral relative density
does not change density parity. -/
theorem HasTorusDensityParity.sub_two_smul {U C : VectorMeasure (Torus basis) Plane}
    [IsFiniteMeasure U.variation] [IsFiniteMeasure C.variation]
    {σ : IndicatorFilling.ComplementQuotient (latticeArea basis)}
    (hU : HasTorusDensityParity U σ) {v : Lp ℝ 1 (latticeArea basis)} (hv : HasTorusRelativeDensity C v) :
    HasTorusDensityParity (U - (2 : ℝ) • C) σ := by
  obtain ⟨u, hu, hσ⟩ := hU
  obtain ⟨hInt, hParity⟩ := densityParity_sub_two_smul u v hu.1 hv.1
  have hRel : HasTorusRelativeDensity (U - (2 : ℝ) • C) (u - (2 : ℝ) • v) := by
    refine ⟨hInt, fun ω hω => ?_⟩
    rw [map_sub, map_smul, smul_eq_mul, hu.2 ω hω, hv.2 ω hω, vectorMeasureOneFormEval_sub,
      vectorMeasureOneFormEval_smul, sub_apply, smul_apply, latticeReferenceEval_sub_two_smul]
    ring
  exact ⟨_, hRel, (congrArg (IndicatorFilling.project (latticeArea basis)) (Subtype.ext hParity)).trans hσ⟩

set_option maxHeartbeats 850000 in
/-- An integer-density lattice cycle that is a restriction of a representative
can be reversed while preserving its parity class and attaining its mass. -/
theorem IsTorusDensityRepresentative.flip_restrict {U C : VectorMeasure (Torus basis) Plane}
    {σ : IndicatorFilling.ComplementQuotient (latticeArea basis)} {m : ℝ}
    (hU : IsTorusDensityRepresentative U σ m) {S : Set (Torus basis)} (hS : MeasurableSet S)
    (hC : C = U.restrict S) (z : lattice basis) (hz : C univ = (z : Plane))
    {v : Lp ℝ 1 (latticeArea basis)} (hv : HasTorusRelativeDensity C v) :
    IsTorusDensityRepresentative (U - (2 : ℝ) • C) σ m := by
  let := hU.finiteVariation
  have hVar : (U - (2 : ℝ) • C).variation = U.variation := hC ▸ variation_sub_two_smul_restrict U hS
  have hFin : IsFiniteMeasure C.variation := by
    rw [hC, VectorMeasure.variation_restrict hS]
    infer_instance
  let := hFin
  have hFlipFin : IsFiniteMeasure (U - (2 : ℝ) • C).variation := by
    rw [hVar]
    infer_instance
  obtain ⟨a, ha⟩ := hU.evenLabel
  refine ⟨hFlipFin, ⟨a - z, ?_⟩, hU.parity.sub_two_smul hv, ?_⟩
  · rw [sub_apply, smul_apply, ha, hz]
    change (2 : ℝ) • (a : Plane) - (2 : ℝ) • (z : Plane) =
      (2 : ℝ) • ((a : Plane) - (z : Plane))
    exact (smul_sub (2 : ℝ) (a : Plane) (z : Plane)).symm
  · rw [hVar, hU.mass]

/-- A Lipschitz loop that agrees with a restriction of a representative
can be reversed, including when its winding is nonzero. -/
theorem IsTorusDensityRepresentative.flip_loop_of_restrict {U : VectorMeasure (Torus basis) Plane}
    {σ : IndicatorFilling.ComplementQuotient (latticeArea basis)} {m : ℝ}
    (hU : IsTorusDensityRepresentative U σ m) {S : Set (Torus basis)} (hS : MeasurableSet S)
    (x : Plane) {a : Torus basis} (γ : Path a a) (hx : (x : Torus basis) = a)
    {K : ℝ≥0} (hγ : LipschitzWith K γ) (hC : torusPathVectorMeasure x γ hx = U.restrict S) :
    IsTorusDensityRepresentative (U - (2 : ℝ) • torusPathVectorMeasure x γ hx) σ m := by
  have hz := (exists_integralDensity_torusLoop_sub_translatedReference x γ hx hγ).1
  let z : lattice basis := ⟨liftTorusPath basis x γ hx 1 - x, hz⟩
  obtain ⟨_, _, hRef⟩ := exists_uniform_integralDensity_torusLoop_sub_latticeReference basis
  obtain ⟨v, hv, _, hV⟩ := hRef x γ hx hγ
  exact hU.flip_restrict hS hC z (torusPathVectorMeasure_univ x γ hx hγ) ⟨hv, hV⟩

end MinMax.FlatTorus
