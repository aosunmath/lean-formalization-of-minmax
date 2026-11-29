import MinMax.FlatTorus.TorusLoopFlatCompactness
import MinMax.FlatTorus.TorusModTwoTrace
import MinMax.FlatTorus.TorusSimpleLoopDecomposition

/-!
# Closure of torus representatives in the density parity model

Integer flat compactness fixes the lattice label. The density parity
class passes to the limit, and the lower mass bound then gives a
mass-additive simple-loop representative.
-/

namespace MinMax.FlatTorus

open Filter MeasureTheory Set Topology

variable {basis : LatticeBasis}

/-- At fixed limiting density parity and with a lower mass bound for
that parity class, a subsequence has a simple-loop representative with
the limiting mass and the eventual lattice label. -/
theorem exists_subseq_densityParityRepresentative_of_mass_limit {H : ℕ → Set (Torus basis)}
    (D : ∀ n, SupportedLoopFamily (H n)) (U : ℕ → VectorMeasure (Torus basis) Plane)
    [∀ n, IsFiniteMeasure (U n).variation] (hD : ∀ n, (D n).Represents (U n))
    (hAdditive : ∀ n, (D n).totalLength = (U n).variation.real univ)
    {B : ℝ} (hB : 0 ≤ B) (hBound : ∀ n, (U n).variation.real univ ≤ B) {m : ℝ}
    (hMass : Tendsto (fun n => (U n).variation.real univ) atTop (𝓝 m))
    (σ : ℕ → IndicatorFilling.ComplementQuotient (latticeArea basis))
    (τ : IndicatorFilling.ComplementQuotient (latticeArea basis))
    (hσ : ∀ n, HasTorusDensityParity (U n) (σ n)) (hτ : Tendsto σ atTop (𝓝 τ))
    (hLower : ∀ V : VectorMeasure (Torus basis) Plane, IsFiniteMeasure V.variation →
      HasTorusDensityParity V τ → m ≤ V.variation.real univ) :
    ∃ (V : VectorMeasure (Torus basis) Plane) (E : SupportedLoopFamily (univ : Set (Torus basis)))
      (k : ℕ → ℕ) (w : ℕ → Lp ℝ 1 (latticeArea basis)),
      IsFiniteMeasure V.variation ∧ E.Represents V ∧ V.variation.real univ = m ∧ E.totalLength = m ∧
      HasTorusDensityParity V τ ∧ StrictMono k ∧ (∀ n, U (k n) univ = V univ) ∧
      (∀ n, ∀ᵐ q ∂latticeArea basis, ∃ j : ℤ, w n q = j) ∧ Tendsto w atTop (𝓝 0) ∧
      ∀ n (ω : ContinuousOneForm basis) (hω : ContDiff ℝ 1 (fun p : Plane => ω (p : Torus basis))),
        areaDensityBoundary ω hω (w n) = vectorMeasureOneFormEval (U (k n)) ω - vectorMeasureOneFormEval V ω := by
  obtain ⟨V, k, w, hV, hk, _, hLabel, hWeak, hw, hW, hWB⟩ := exists_subseq_loopFamilies_flatFillings D U hD hB hBound
  have hParity := hasTorusDensityParity_of_vanishing_integer_fillings (fun n => U (k n)) V (fun n => σ (k n)) τ
    (fun n => hσ (k n)) (hτ.comp hk.tendsto_atTop) (Eventually.of_forall hLabel) w hw hW hWB
  let := hV
  have hR (n : ℕ) : (D (k n)).totalLength ≤ (B.toNNReal : ℝ) := by
    rw [Real.coe_toNNReal _ hB, hAdditive]
    exact hBound (k n)
  obtain ⟨E, hE, hLength, hM, _⟩ := exists_simpleLoopRepresentative_of_weak_mass_limit
    (fun n => D (k n)) (fun n => hD (k n)) (fun n => hAdditive (k n)) V hR (hMass.comp hk.tendsto_atTop)
    (hLower V hV hParity) (fun ω _ => hWeak ω)
  exact ⟨V, E, k, w, hV, hE, hM, hLength, hParity, hk, hLabel, hw, hW, hWB⟩

end MinMax.FlatTorus
