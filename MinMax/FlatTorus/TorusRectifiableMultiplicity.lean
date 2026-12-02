import MinMax.FlatTorus.TorusRectifiableCarrierMass
import Mathlib.Algebra.Ring.Int.Parity

/-! # Reduction of measurable integer multiplicities modulo two -/

namespace MinMax.FlatTorus

open MeasureTheory Set
open scoped ENNReal symmDiff

variable {basis : LatticeBasis}

/-- The carrier of a measurable integer multiplicity after reduction modulo two. -/
def oddMultiplicityCarrier (S : Set (Torus basis)) (m : Torus basis → ℤ) : Set (Torus basis) :=
  {q ∈ S | Odd (m q)}

theorem measurableSet_oddMultiplicityCarrier {S : Set (Torus basis)} {m : Torus basis → ℤ}
    (hS : MeasurableSet S) (hm : Measurable m) : MeasurableSet (oddMultiplicityCarrier S m) := by
  have hOdd : MeasurableSet {i : ℤ | Odd i} := (to_countable _).measurableSet
  exact hS.inter (hOdd.preimage hm)

/-- Sign reversal of an integer multiplicity preserves its mod-two carrier. -/
theorem oddMultiplicityCarrier_neg (S : Set (Torus basis)) (m : Torus basis → ℤ) :
    oddMultiplicityCarrier S (fun q => -m q) = oddMultiplicityCarrier S m := by
  ext q
  simp [oddMultiplicityCarrier]

/-- The odd-multiplicity carrier of a sum is the symmetric difference of
the two odd-multiplicity carriers. -/
theorem oddMultiplicityCarrier_add (S : Set (Torus basis)) (m n : Torus basis → ℤ) :
    oddMultiplicityCarrier S (fun q => m q + n q) = oddMultiplicityCarrier S m ∆ oddMultiplicityCarrier S n := by
  ext q
  simp only [oddMultiplicityCarrier, mem_ofPred_eq, Int.odd_add, ← Int.not_odd_iff_even,
    Set.symmDiff_def, mem_union, mem_sdiff]
  tauto

/-- A finite-length rectifiable carrier with a measurable integer
multiplicity defines a unique mod-two flat class by its odd part. -/
theorem existsUnique_hasTorusRectifiableCarrierClass_oddMultiplicity
    {S : Set (Torus basis)} {m : Torus basis → ℤ} (hS : MeasurableSet S) (hm : Measurable m)
    (hLen : (μH[1] : Measure (Torus basis)) S < ∞) (hRect : TorusArcRectifiableCarrier S) :
    ∃! z : TorusAmbientFlatChains basis, HasTorusRectifiableCarrierClass (oddMultiplicityCarrier S m) z := by
  have hSub : oddMultiplicityCarrier S m ⊆ S := fun _ h => h.1
  exact (hRect.mono hSub).existsUnique_hasTorusRectifiableCarrierClass
    (measurableSet_oddMultiplicityCarrier hS hm) ((measure_mono hSub).trans_lt hLen)

/-- The Hausdorff length of the odd part does not exceed the mass of the
original integer multiplicity. -/
theorem hausdorffMeasure_oddMultiplicityCarrier_le_lintegral_abs
    (S : Set (Torus basis)) (m : Torus basis → ℤ) (hm : Measurable m) :
    (μH[1] : Measure (Torus basis)) (oddMultiplicityCarrier S m) ≤
      ∫⁻ q in S, ENNReal.ofReal |(m q : ℝ)| ∂(μH[1] : Measure (Torus basis)) := by
  let O := {q : Torus basis | Odd (m q)}
  let μ := (μH[1] : Measure (Torus basis))
  have hOdd : MeasurableSet {i : ℤ | Odd i} := (to_countable _).measurableSet
  have hO : MeasurableSet O := hOdd.preimage hm
  have hEq : (∫⁻ q in S, O.indicator 1 q ∂μ) = μ (oddMultiplicityCarrier S m) := by
    rw [lintegral_indicator_one hO, Measure.restrict_apply hO]
    exact congrArg μ (inter_comm O S)
  rw [← hEq]
  apply lintegral_mono
  intro q
  by_cases hq : q ∈ O
  · rw [indicator_of_mem hq, Pi.one_apply, ← ENNReal.ofReal_one]
    apply ENNReal.ofReal_le_ofReal
    have hz : m q ≠ 0 := by
      intro h
      change Odd (m q) at hq
      simp [h] at hq
    exact_mod_cast Int.one_le_abs hz
  · simp [indicator_of_notMem hq]

/-- Finite weighted mass suffices for a unique mod-two class with the
corresponding relaxed mass bound. -/
theorem existsUnique_hasTorusRectifiableCarrierClass_of_finite_weighted_mass
    {S : Set (Torus basis)} {m : Torus basis → ℤ} (hS : MeasurableSet S) (hm : Measurable m)
    (hRect : TorusArcRectifiableCarrier S)
    (hMass : (∫⁻ q in S, ENNReal.ofReal |(m q : ℝ)| ∂(μH[1] : Measure (Torus basis))) < ∞) :
    ∃! z : TorusAmbientFlatChains basis, HasTorusRectifiableCarrierClass (oddMultiplicityCarrier S m) z ∧
      HasTorusAmbientMassBound z
        (∫⁻ q in S, ENNReal.ofReal |(m q : ℝ)| ∂(μH[1] : Measure (Torus basis))).toReal := by
  have hSub : oddMultiplicityCarrier S m ⊆ S := fun _ h => h.1
  have hLength := hausdorffMeasure_oddMultiplicityCarrier_le_lintegral_abs S m hm
  have hFinite := hLength.trans_lt hMass
  obtain ⟨z, hz, hb⟩ := (hRect.mono hSub).exists_hasTorusRectifiableCarrierClass
    (measurableSet_oddMultiplicityCarrier hS hm) hFinite
  exact ⟨z, ⟨hz, hb.mono_bound (ENNReal.toReal_mono hMass.ne hLength)⟩,
    fun _ hw => hw.1.unique hFinite hz⟩

end MinMax.FlatTorus
