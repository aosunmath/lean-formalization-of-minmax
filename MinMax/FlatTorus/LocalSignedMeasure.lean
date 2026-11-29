import MinMax.FlatTorus.DifferentiableTests
import MinMax.VolumeSpectrum.SignedRiesz
import Mathlib.MeasureTheory.VectorMeasure.SetIntegral

/-!
# Local determination of signed measures by differentiable tests

Cutoffs on an exhaustion of an open set turn uniform approximation by
periodic tests into convergence to the desired local integral.
-/

namespace MinMax.FlatTorus

open Filter MeasureTheory Set
open scoped Topology

variable {basis : LatticeBasis}

/-- Equality on differentiable tests supported in an open set determines the
restriction of a signed measure to that set. -/
theorem signedMeasure_restrict_eq_of_differentiableTests {U : Set (Torus basis)}
    (hU : IsOpen U) {μ ν : SignedMeasure (Torus basis)}
    (h : ∀ φ : C(Torus basis, ℝ), φ ∈ differentiableTestAlgebra basis →
      tsupport (fun x => φ x) ⊆ U → (∫ᵛ x, φ x ∂<•μ) = ∫ᵛ x, φ x ∂<•ν) :
    μ.restrict U = ν.restrict U := by
  classical
  apply signedMeasure_eq_of_integral_eq
  intro φ
  let _ : LocallyCompactSpace U := hU.locallyCompactSpace
  let K (n : ℕ) : Set (Torus basis) := Subtype.val '' compactCovering U n
  have hK (n : ℕ) : IsCompact (K n) := (isCompact_compactCovering U n).image continuous_subtype_val
  have hKU (n : ℕ) : K n ⊆ U := by rintro _ ⟨x, _, rfl⟩; exact x.property
  have hKmono : Monotone K := fun _ _ hmn => image_mono (compactCovering_subset U hmn)
  have hKex (x : Torus basis) (hx : x ∈ U) : ∃ n, x ∈ K n := by
    obtain ⟨n, hn⟩ := exists_mem_compactCovering (⟨x, hx⟩ : U)
    exact ⟨n, ⟨⟨x, hx⟩, hn, rfl⟩⟩
  have hχ (n : ℕ) := exists_differentiableCutoff (hK n) hU (hKU n)
  choose χ hχdiff hχsupp hχone hχbounds using hχ
  have hχlim (x : Torus basis) : ∀ᶠ n in atTop, χ n x = U.indicator (fun _ => (1 : ℝ)) x := by
    by_cases hx : x ∈ U
    · obtain ⟨n, hn⟩ := hKex x hx
      filter_upwards [eventually_ge_atTop n] with j hj
      rw [indicator_of_mem hx]
      exact hχone j (hKmono hj hn)
    · filter_upwards with n
      rw [indicator_of_notMem hx]
      exact image_eq_zero_of_notMem_tsupport (fun hx' => hx (hχsupp n hx'))
  have hψ (n : ℕ) : ∃ ψ : C(Torus basis, ℝ), ψ ∈ differentiableTestAlgebra basis ∧
      dist ψ φ < 1 / ((n : ℝ) + 1) := by
    obtain ⟨ψ, hdist, hψ⟩ := (Metric.dense_iff.mp (dense_differentiableTestAlgebra basis))
      φ (1 / ((n : ℝ) + 1)) (by positivity)
    exact ⟨ψ, hψ, hdist⟩
  choose ψ hψdiff hψdist using hψ
  have hψlim : Tendsto ψ atTop (𝓝 φ) :=
    tendsto_iff_dist_tendsto_zero.mpr <|
      squeeze_zero (fun _ => dist_nonneg) (fun n => (hψdist n).le) tendsto_one_div_add_atTop_nhds_zero_nat
  have hψbound (n : ℕ) (x : Torus basis) : ‖ψ n x‖ ≤ ‖φ‖ + 1 := by
    have hnorm : ‖ψ n - φ‖ ≤ 1 := by
      rw [← dist_eq_norm]
      exact (hψdist n).le.trans ((div_le_one (by positivity)).mpr (by linarith [Nat.cast_nonneg (α := ℝ) n]))
    calc
      ‖ψ n x‖ ≤ ‖ψ n‖ := (ψ n).norm_coe_le_norm x
      _ ≤ ‖φ‖ + 1 := by
        have he : ψ n = φ + (ψ n - φ) := by abel
        calc
          ‖ψ n‖ = ‖φ + (ψ n - φ)‖ := congrArg norm he
          _ ≤ ‖φ‖ + ‖ψ n - φ‖ := norm_add_le _ _
          _ ≤ ‖φ‖ + 1 := by gcongr
  let θ (n : ℕ) : C(Torus basis, ℝ) := χ n * ψ n
  have htest (n : ℕ) : (∫ᵛ x, θ n x ∂<•μ) = ∫ᵛ x, θ n x ∂<•ν :=
    h (θ n) (mul_mem (hχdiff n) (hψdiff n)) (tsupport_mul_subset_left.trans (hχsupp n))
  have hlim (η : SignedMeasure (Torus basis)) :
      Tendsto (fun n => ∫ᵛ x, θ n x ∂<•η) atTop (𝓝 (∫ᵛ x, φ x ∂<•η.restrict U)) := by
    rw [← VectorMeasure.integral_indicator hU.measurableSet]
    apply VectorMeasure.tendsto_integral_of_dominated_convergence (fun _ => ‖φ‖ + 1)
    · exact fun n => (θ n).continuous.aestronglyMeasurable
    · rw [← η.totalVariation_eq_variation]
      exact integrable_const _
    · intro n
      filter_upwards with x
      have hχb : ‖χ n x‖ ≤ 1 := by
        rw [Real.norm_eq_abs, abs_of_nonneg (hχbounds n x).1]
        exact (hχbounds n x).2
      change ‖χ n x * ψ n x‖ ≤ _
      rw [norm_mul]
      calc
        ‖χ n x‖ * ‖ψ n x‖ ≤ 1 * ‖ψ n x‖ := mul_le_mul_of_nonneg_right hχb (norm_nonneg _)
        _ = ‖ψ n x‖ := one_mul _
        _ ≤ ‖φ‖ + 1 := hψbound n x
    · filter_upwards with x
      have hχeq : (fun n => χ n x) =ᶠ[atTop] (fun _ => U.indicator (fun _ => (1 : ℝ)) x) := hχlim x
      have h₁ : Tendsto (fun n => χ n x) atTop (𝓝 (U.indicator (fun _ => (1 : ℝ)) x)) :=
        tendsto_const_nhds.congr' hχeq.symm
      have h₂ : Tendsto (fun n => ψ n x) atTop (𝓝 (φ x)) :=
        ((continuous_eval_const x).tendsto φ).comp hψlim
      have he : U.indicator (fun _ => (1 : ℝ)) x * φ x = U.indicator (fun y => φ y) x := by
        by_cases hx : x ∈ U <;> simp [hx]
      rw [← he]
      exact h₁.mul h₂
  exact tendsto_nhds_unique (hlim μ) ((hlim ν).congr' (Eventually.of_forall fun n => (htest n).symm))

end MinMax.FlatTorus
