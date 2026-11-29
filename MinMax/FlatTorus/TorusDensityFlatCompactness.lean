import MinMax.FlatTorus.TorusAreaTrace
import MinMax.FlatTorus.TorusVectorMeasureMass

/-!
# Flat compactness for torus boundaries represented by integer densities

Normalize each density by an even constant and take an `L¹` subsequence.
The boundary trace identifies the weak limit, and the differences of
the normalized densities fill the differences of the boundaries.
-/

namespace MinMax.FlatTorus

open Filter Function MeasureTheory Set Topology

variable {basis : LatticeBasis}

theorem densityBoundaryTrace_sub (u v : Lp ℝ 1 (latticeProbability basis)) :
    densityBoundaryTrace basis (u - v) = densityBoundaryTrace basis u - densityBoundaryTrace basis v := by
  funext ω
  let d : C(Torus basis, ℝ) := ⟨exteriorDerivativeCoefficient ω.val,
    LatticePolygon.continuous_exteriorDerivativeCoefficient ω.val ω.property⟩
  let Λ := integralAgainstBoundedTest (latticeProbability basis) d d.continuous.aestronglyMeasurable
    (Eventually.of_forall d.norm_coe_le_norm)
  exact Λ.map_sub u v

/-- A bounded-variation sequence of integer densities with a weakly
convergent boundary trace has a subsequence whose boundary differences
admit vanishing integer fillings. Even normalization also preserves parity. -/
theorem exists_subseq_integralDensity_flatFillings_of_trace
    (u : ℕ → Lp ℝ 1 (latticeProbability basis)) (b : SmoothTorusOneForm basis → ℝ)
    {B : ℝ} (hB : 0 ≤ B) (hVar : ∀ n, TorusVariationBound (u n) B)
    (hu : ∀ n, ∀ᵐ q ∂latticeProbability basis, ∃ m : ℤ, u n q = m)
    (hWeak : ∀ ω : SmoothTorusOneForm basis,
      Tendsto (fun n => densityBoundaryTrace basis (u n) ω) atTop (𝓝 (b ω))) :
    ∃ (v : Lp ℝ 1 (latticeProbability basis)) (w : ℕ → Lp ℝ 1 (latticeProbability basis)) (k : ℕ → ℕ),
      StrictMono k ∧ (∀ᵐ q ∂latticeProbability basis, ∃ m : ℤ, v q = m) ∧
      (∀ ω : SmoothTorusOneForm basis, densityBoundaryTrace basis v ω = b ω) ∧
      (∀ n, ∀ᵐ q ∂latticeProbability basis, ∃ m : ℤ, w n q = m) ∧ Tendsto w atTop (𝓝 0) ∧
      (∀ n (ω : SmoothTorusOneForm basis), densityBoundaryTrace basis (w n) ω =
        densityBoundaryTrace basis (u (k n)) ω - b ω) ∧
      Tendsto (fun n => densityParity (u (k n))) atTop (𝓝 (densityParity v)) := by
  choose g hg using fun n => exists_evenNormalizedDensity (u n) hB (hu n) (hVar n)
  let a (n : ℕ) : Lp ℝ 1 (latticeProbability basis) := (g n).val
  obtain ⟨v, hv, k, hk, hStrong⟩ := (isCompact_even_normalized_integral_densities (basis := basis) B hB).tendsto_subseq
    (x := a) (fun n => (g n).property)
  have hEq (n : ℕ) : densityBoundaryTrace basis (a n) = densityBoundaryTrace basis (u n) :=
    congrArg Prod.fst (hg n)
  have hParity (n : ℕ) : densityParity (a n) = densityParity (u n) := congrArg Prod.snd (hg n)
  have hTrace (ω : SmoothTorusOneForm basis) :
      densityBoundaryTrace basis v ω = b ω := by
    have hC : Continuous (fun z => densityBoundaryTrace basis z ω) :=
      (continuous_apply ω).comp (densityBoundaryTrace basis).continuous
    have hT := (hC.tendsto v).comp hStrong
    change Tendsto (fun n => densityBoundaryTrace basis (a (k n)) ω) atTop (𝓝 (densityBoundaryTrace basis v ω)) at hT
    simp_rw [hEq] at hT
    exact tendsto_nhds_unique hT ((hWeak ω).comp hk.tendsto_atTop)
  let w (n : ℕ) := a (k n) - v
  refine ⟨v, w, k, hk, hv.1, hTrace, ?_, ?_, ?_, ?_⟩
  · intro n
    filter_upwards [(g (k n)).property.1, hv.1, Lp.coeFn_sub (a (k n)) v] with q ⟨m, hm⟩ ⟨p, hp⟩ hq
    refine ⟨m - p, ?_⟩
    rw [hq, Pi.sub_apply, show a (k n) q = m from hm, hp, Int.cast_sub]
  · simpa only [w, sub_self, Function.comp_def] using
      hStrong.sub (tendsto_const_nhds (x := v))
  · intro n ω
    simp only [w, densityBoundaryTrace_sub, Pi.sub_apply, hEq, hTrace]
  · simpa only [Function.comp_def, hParity] using
      ((lipschitzWith_densityParity (μ := latticeProbability basis)).continuous.tendsto v).comp hStrong

/-- Bounded normalized boundaries represented by integer torus densities
admit a subsequence converging through integer flat fillings. The even
normalization permits the parity of the densities to converge as well. -/
theorem exists_subseq_integralDensity_flatFillings_of_weak
    (U : ℕ → VectorMeasure (Torus basis) Plane) (V : VectorMeasure (Torus basis) Plane)
    [∀ n, IsFiniteMeasure (U n).variation] {B : ℝ} (hB : 0 ≤ B) (hMass : ∀ n, (U n).variation.real univ ≤ B)
    (u : ℕ → Lp ℝ 1 (latticeProbability basis))
    (hu : ∀ n, ∀ᵐ q ∂latticeProbability basis, ∃ m : ℤ, u n q = m)
    (hBd : ∀ n (ω : SmoothTorusOneForm basis), densityBoundaryTrace basis (u n) ω =
      vectorMeasureOneFormEval (U n) ω.val)
    (hWeak : ∀ ω : SmoothTorusOneForm basis,
      Tendsto (fun n => vectorMeasureOneFormEval (U n) ω.val) atTop (𝓝 (vectorMeasureOneFormEval V ω.val))) :
    ∃ (v : Lp ℝ 1 (latticeProbability basis)) (w : ℕ → Lp ℝ 1 (latticeProbability basis)) (k : ℕ → ℕ),
      StrictMono k ∧ (∀ᵐ q ∂latticeProbability basis, ∃ m : ℤ, v q = m) ∧
      (∀ ω : SmoothTorusOneForm basis, densityBoundaryTrace basis v ω = vectorMeasureOneFormEval V ω.val) ∧
      (∀ n, ∀ᵐ q ∂latticeProbability basis, ∃ m : ℤ, w n q = m) ∧ Tendsto w atTop (𝓝 0) ∧
      (∀ n (ω : SmoothTorusOneForm basis), densityBoundaryTrace basis (w n) ω =
        vectorMeasureOneFormEval (U (k n)) ω.val - vectorMeasureOneFormEval V ω.val) ∧
      Tendsto (fun n => densityParity (u (k n))) atTop (𝓝 (densityParity v)) := by
  have hVar (n : ℕ) : TorusVariationBound (u n) B := by
    apply torusVariationBound_of_densityBoundaryTrace hB
    intro ω
    rw [hBd n ω, Real.norm_eq_abs, mul_comm B]
    exact (abs_vectorMeasureOneFormEval_le (U n) ω.val.continuous.measurable ω.val.norm_coe_le_norm).trans
      (mul_le_mul_of_nonneg_left (hMass n) (norm_nonneg _))
  obtain ⟨v, w, k, hk, hv, hb, hw, hStrong, hFill, hParity⟩ :=
    exists_subseq_integralDensity_flatFillings_of_trace u (fun ω => vectorMeasureOneFormEval V ω.val)
      hB hVar hu (fun ω => by simpa only [hBd] using hWeak ω)
  exact ⟨v, w, k, hk, hv, hb, hw, hStrong, fun n ω => by simpa only [hBd] using hFill n ω, hParity⟩

end MinMax.FlatTorus
