import MinMax.FlatTorus.TorusFlatConvergence
import Mathlib.Analysis.Calculus.ContDiff.WithLp
import Mathlib.MeasureTheory.Function.ContinuousMapDense

/-!
# Mass of torus vector measures from one-form tests

Periodic smooth functions approximate the coordinate polar densities in
`L¹`. Regularizing the resulting covectors gives bounded smooth periodic
one-forms whose evaluations tend to the total variation.
-/

namespace MinMax.FlatTorus

open Filter Function MeasureTheory Set Topology
open scoped ENNReal

variable {basis : LatticeBasis}

private theorem exists_seq_torusDifferentiable_tendsto_ae {μ : Measure (Torus basis)} [IsFiniteMeasure μ]
    {g : Torus basis → ℝ} (hg : Integrable g μ) :
    ∃ ψ : ℕ → C(Torus basis, ℝ), (∀ n, ψ n ∈ differentiableTestAlgebra basis) ∧
      ∀ᵐ q ∂μ, Tendsto (fun n => ψ n q) atTop (𝓝 (g q)) := by
  let G := (memLp_one_iff_integrable.mpr hg).toLp g
  have hG : (⇑G : Torus basis → ℝ) =ᵐ[μ] g := MemLp.coeFn_toLp _
  let T := ContinuousMap.toLp (E := ℝ) 1 μ ℝ
  let A : Set C(Torus basis, ℝ) := differentiableTestAlgebra basis
  have hDense : Dense (T '' A) := (ContinuousMap.toLp_denseRange ℝ μ ℝ (by simp : (1 : ℝ≥0∞) ≠ ∞)).dense_image
    T.continuous (dense_differentiableTestAlgebra basis)
  obtain ⟨u, hu, hU⟩ := mem_closure_iff_seq_limit.mp (hDense G)
  choose f hf he using hu
  obtain ⟨k, _, hk⟩ := (tendstoInMeasure_of_tendsto_Lp hU).exists_seq_tendsto_ae
  let ψ (n : ℕ) := f (k n)
  have hEq : ∀ᵐ q ∂μ, ∀ n, u (k n) q = ψ n q := ae_all_iff.mpr fun n => by
    rw [← he (k n)]
    exact ContinuousMap.coeFn_toLp μ (ψ n)
  refine ⟨ψ, fun n => hf (k n), ?_⟩
  filter_upwards [hEq, hG, hk] with q hq hGq hkq
  rwa [funext hq, hGq] at hkq

set_option maxHeartbeats 700000 in
/-- The mass of a torus vector measure is recovered by smooth periodic
one-forms with operator norm at most one. -/
theorem torusVectorMeasure_variation_le_of_smooth_tests (U : VectorMeasure (Torus basis) Plane)
    [IsFiniteMeasure U.variation] {B : ℝ}
    (hB : ∀ ω : ContinuousOneForm basis, ContDiff ℝ 1 (fun p : Plane => ω (p : Torus basis)) →
      (∀ x, ‖ω x‖ ≤ 1) → |vectorMeasureOneFormEval U ω| ≤ B) : U.variation.real univ ≤ B := by
  obtain ⟨g, hg, hgI, hDensity, hgn⟩ := exists_planeVectorMeasure_polar U
  choose φ hφ hφlim using fun i : Fin 2 => exists_seq_torusDifferentiable_tendsto_ae (hgI.eval_piLp i)
  let f (n : ℕ) (q : Torus basis) : Plane := WithLp.toLp 2 fun i => φ i n q
  have hCont (n : ℕ) : Continuous (f n) := (PiLp.continuous_toLp 2 (fun _ : Fin 2 => ℝ)).comp
    (continuous_pi fun i => (φ i n).continuous)
  have hSmooth (n : ℕ) : ContDiff ℝ 1 (fun p : Plane => f n (p : Torus basis)) :=
    contDiff_piLp' 2 fun i => hφ i n
  have hF : ∀ᵐ q ∂U.variation, Tendsto (fun n => f n q) atTop (𝓝 (g q)) := by
    filter_upwards [ae_all_iff.mpr hφlim] with q hq
    have hPi : Tendsto (fun (n : ℕ) (i : Fin 2) => φ i n q) atTop (𝓝 (fun i => g q i)) :=
      tendsto_pi_nhds.mpr hq
    exact ((PiLp.continuous_toLp 2 (fun _ : Fin 2 => ℝ)).tendsto _).comp hPi
  let ε (n : ℕ) : ℝ := 1 / ((n : ℝ) + 1)
  have hε (n : ℕ) : 0 < ε n := by dsimp [ε]; positivity
  let ω (n : ℕ) : ContinuousOneForm basis := ⟨fun q => regularizedPlaneCovector (ε n) (f n q),
    (contDiff_regularizedPlaneCovector (hε n)).continuous.comp (hCont n)⟩
  have hω (n : ℕ) : ContDiff ℝ 1 (fun p : Plane => ω n (p : Torus basis)) :=
    (contDiff_regularizedPlaneCovector (hε n)).comp (hSmooth n)
  have hω₁ (n : ℕ) (q : Torus basis) : ‖ω n q‖ ≤ 1 := norm_regularizedPlaneCovector_le_one (hε n) _
  have hLim : Tendsto (fun n => vectorMeasureOneFormEval U (ω n)) atTop (𝓝 (U.variation.real univ)) :=
    tendsto_oneFormEval_regularizedPlaneCovector U hg hgI hDensity hgn (fun n => (hCont n).measurable) hF
  exact le_of_tendsto hLim (Eventually.of_forall fun n => (le_abs_self _).trans (hB (ω n) (hω n) (hω₁ n)))

/-- Total variation is lower semicontinuous under weak convergence of
torus vector measures on smooth periodic one-forms. -/
theorem torusVectorMeasure_variation_le_of_weak_convergence
    (U : ℕ → VectorMeasure (Torus basis) Plane) (V : VectorMeasure (Torus basis) Plane)
    [∀ n, IsFiniteMeasure (U n).variation] [IsFiniteMeasure V.variation]
    {B : ℕ → ℝ} {b : ℝ} (hB : ∀ n, (U n).variation.real univ ≤ B n) (hLim : Tendsto B atTop (𝓝 b))
    (hWeak : ∀ ω : ContinuousOneForm basis, ContDiff ℝ 1 (fun p : Plane => ω (p : Torus basis)) →
      Tendsto (fun n => vectorMeasureOneFormEval (U n) ω) atTop (𝓝 (vectorMeasureOneFormEval V ω))) :
    V.variation.real univ ≤ b := by
  apply torusVectorMeasure_variation_le_of_smooth_tests V
  intro ω hω hω₁
  apply le_of_tendsto_of_tendsto' (hWeak ω hω).abs hLim
  intro n
  exact ((abs_vectorMeasureOneFormEval_le (U n) ω.continuous.measurable hω₁).trans_eq (one_mul _)).trans (hB n)

/-- Under weak convergence, a convergent upper mass bound equal to the
limiting mass gives convergence of the masses themselves. -/
theorem tendsto_torusVectorMeasure_mass_of_weak_of_upper
    (U : ℕ → VectorMeasure (Torus basis) Plane) (V : VectorMeasure (Torus basis) Plane)
    [∀ n, IsFiniteMeasure (U n).variation] [IsFiniteMeasure V.variation]
    {B : ℕ → ℝ} (hB : ∀ n, (U n).variation.real univ ≤ B n)
    (hLim : Tendsto B atTop (𝓝 (V.variation.real univ)))
    (hWeak : ∀ ω : ContinuousOneForm basis, ContDiff ℝ 1 (fun p : Plane => ω (p : Torus basis)) →
      Tendsto (fun n => vectorMeasureOneFormEval (U n) ω) atTop (𝓝 (vectorMeasureOneFormEval V ω))) :
    Tendsto (fun n => (U n).variation.real univ) atTop (𝓝 (V.variation.real univ)) := by
  apply tendsto_order.mpr
  constructor
  · intro a ha
    have hTest : ∃ ω : ContinuousOneForm basis, ContDiff ℝ 1 (fun p : Plane => ω (p : Torus basis)) ∧
        (∀ q, ‖ω q‖ ≤ 1) ∧ a < |vectorMeasureOneFormEval V ω| := by
      by_contra! hn
      exact (not_le_of_gt ha) (torusVectorMeasure_variation_le_of_smooth_tests V hn)
    obtain ⟨ω, hω, hNorm, hA⟩ := hTest
    have hNear : ∀ᶠ n in atTop, a < |vectorMeasureOneFormEval (U n) ω| :=
      (hWeak ω hω).abs.eventually (Ioi_mem_nhds hA)
    filter_upwards [hNear] with n hn
    have h := abs_vectorMeasureOneFormEval_le (U n) ω.continuous.measurable hNorm
    exact hn.trans_le (by simpa only [one_mul] using h)
  · intro b hb
    have hNear : ∀ᶠ n in atTop, B n < b := hLim.eventually (Iio_mem_nhds hb)
    exact hNear.mono fun n hn => (hB n).trans_lt hn

/-- The mass comparison and discrete lattice conclusion in the closed-graph
argument, for represented torus measures with the lower mass bound supplied. -/
theorem mass_eq_and_eventually_totalVector_eq_of_weak_loopFamilies {H : ℕ → Set (Torus basis)}
    (D : ∀ n, SupportedLoopFamily (H n)) {U : ℕ → VectorMeasure (Torus basis) Plane}
    [∀ n, IsFiniteMeasure (U n).variation] (hD : ∀ n, (D n).Represents (U n))
    {S : Set (Torus basis)} (D₀ : SupportedLoopFamily S) {V : VectorMeasure (Torus basis) Plane}
    [IsFiniteMeasure V.variation] (hD₀ : D₀.Represents V) {m : ℝ}
    (hMass : Tendsto (fun n => (U n).variation.real univ) atTop (𝓝 m)) (hLower : m ≤ V.variation.real univ)
    (hWeak : ∀ ω : ContinuousOneForm basis, ContDiff ℝ 1 (fun p : Plane => ω (p : Torus basis)) →
      Tendsto (fun n => vectorMeasureOneFormEval (U n) ω) atTop (𝓝 (vectorMeasureOneFormEval V ω))) :
    V.variation.real univ = m ∧ (∀ᶠ n in atTop, U n univ = V univ) :=
  ⟨le_antisymm (torusVectorMeasure_variation_le_of_weak_convergence U V (fun _ => le_rfl) hMass hWeak) hLower,
    eventually_totalVector_eq_of_weak_loopFamilies D hD D₀ hD₀ hWeak⟩

end MinMax.FlatTorus
