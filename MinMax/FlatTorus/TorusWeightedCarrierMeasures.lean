import MinMax.FlatTorus.TorusRectifiableMultiplicity
import MinMax.FlatTorus.TorusVectorMeasureMass

/-! # Oriented integer multiplicities over a common torus carrier -/

namespace MinMax.FlatTorus

open Filter MeasureTheory Set
open scoped ENNReal symmDiff

variable {basis : LatticeBasis}

/-- The variation of an integrable integer coefficient times a unit tangent
has density equal to the absolute integer coefficient. -/
theorem variation_withDensityᵥ_integerMultiplicity (μ : Measure (Torus basis))
    {m : Torus basis → ℤ} {v : Torus basis → Plane}
    (hv : ∀ᵐ q ∂μ, ‖v q‖ = 1) (hI : Integrable (fun q => (m q : ℝ) • v q) μ) :
    (μ.withDensityᵥ fun q => (m q : ℝ) • v q).variation =
      μ.withDensity (fun q => ((m q).natAbs : ℝ≥0∞)) := by
  rw [Measure.variation_withDensityᵥ hI]
  apply withDensity_congr_ae
  filter_upwards [hv] with q hq
  rw [← ofReal_norm, norm_smul, hq, mul_one, Real.norm_eq_abs, ← Int.cast_abs, ← Int.natCast_natAbs]
  exact ENNReal.ofReal_natCast _

/-- For two unit orientations that agree up to sign, the two vector
measures can be added using one integer coefficient in the first orientation.
Its odd carrier is the symmetric difference of the original odd carriers. -/
theorem exists_integerMultiplicity_add_of_ae_aligned_orientations
    (S : Set (Torus basis)) {m n : Torus basis → ℤ} {v w : Torus basis → Plane}
    (hm : Measurable m) (hn : Measurable n) (hv : Measurable v) (hw : Measurable w)
    (hI : Integrable (fun q => (m q : ℝ) • v q) ((μH[1] : Measure (Torus basis)).restrict S))
    (hJ : Integrable (fun q => (n q : ℝ) • w q) ((μH[1] : Measure (Torus basis)).restrict S))
    (hAligned : ∀ᵐ q ∂((μH[1] : Measure (Torus basis)).restrict S), w q = v q ∨ w q = -v q) :
    let μ := (μH[1] : Measure (Torus basis)).restrict S
    ∃ k : Torus basis → ℤ, Measurable k ∧ Integrable (fun q => (k q : ℝ) • v q) μ ∧
      μ.withDensityᵥ (fun q => (k q : ℝ) • v q) =
        μ.withDensityᵥ (fun q => (m q : ℝ) • v q) + μ.withDensityᵥ (fun q => (n q : ℝ) • w q) ∧
      oddMultiplicityCarrier S k = oddMultiplicityCarrier S m ∆ oddMultiplicityCarrier S n := by
  classical
  intro μ
  let j (q : Torus basis) := if w q = v q then n q else -n q
  let k (q : Torus basis) := m q + j q
  have hj : Measurable j := Measurable.ite (measurableSet_eq_fun hw hv) hn hn.neg
  have hEq : (fun q => (m q : ℝ) • v q + (n q : ℝ) • w q) =ᵐ[μ] fun q => (k q : ℝ) • v q := by
    filter_upwards [hAligned] with q hq
    by_cases h : w q = v q
    · rw [h]
      simp only [k, j, ite_eq_left h, Int.cast_add, add_smul]
    · rw [hq.resolve_left h]
      simp only [k, j, ite_eq_right h, Int.cast_add, Int.cast_neg, add_smul, smul_neg, neg_smul]
  have hParity : oddMultiplicityCarrier S j = oddMultiplicityCarrier S n := by
    ext q
    by_cases h : w q = v q <;> simp [oddMultiplicityCarrier, j, h]
  refine ⟨k, hm.add hj, (hI.add hJ).congr hEq, ?_, ?_⟩
  · exact (WithDensityᵥEq.congr_ae hEq).symm.trans (withDensityᵥ_add hI hJ)
  · change oddMultiplicityCarrier S (fun q => m q + j q) = _
    rw [oddMultiplicityCarrier_add, hParity]

end MinMax.FlatTorus
