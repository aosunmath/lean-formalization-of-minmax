import MinMax.FlatTorus.TorusEvenDensityCompactness
import MinMax.FlatTorus.TorusParityFlatLimits

/-!
# Mass-attaining representatives of density parity classes

The boundary of an indicator filling supplies a zero-label representative.
Along convergent parity classes and masses, every sequence of mass-attaining
representatives has a subsequence with a mass-attaining limit and vanishing
integer fillings of the differences.
-/

namespace MinMax.FlatTorus

open Filter Function MeasureTheory Set Topology
open scoped ENNReal

variable {basis : LatticeBasis}

/-- A finite even-label measure attaining the mass of a prescribed parity class. -/
structure IsTorusDensityRepresentative (U : VectorMeasure (Torus basis) Plane)
    (σ : IndicatorFilling.ComplementQuotient (latticeArea basis)) (m : ℝ) : Prop where
  finiteVariation : IsFiniteMeasure U.variation
  evenLabel : ∃ z : lattice basis, U univ = (2 : ℝ) • (z : Plane)
  parity : HasTorusDensityParity U σ
  mass : U.variation.real univ = m

private theorem exteriorDerivativeCoefficient_constant (c : Plane →L[ℝ] ℝ) (q : Torus basis) :
    exteriorDerivativeCoefficient (ContinuousMap.const (Torus basis) c) q = 0 := by
  obtain ⟨p, rfl⟩ := QuotientAddGroup.mk_surjective q
  simp [exteriorDerivativeCoefficient, testDerivative_coe]

/-- Every indicator with finite distributional boundary has a mass-attaining
representative of zero lattice label, namely its own boundary. -/
theorem isTorusDensityRepresentative_of_indicatorBoundary
    (f : IndicatorFilling (latticeArea basis)) (W : VectorMeasure (Torus basis) Plane)
    [IsFiniteMeasure W.variation]
    (hW : ∀ ω : SmoothTorusOneForm basis, areaDensityBoundary ω.val ω.property f.val =
      vectorMeasureOneFormEval W ω.val) :
    IsTorusDensityRepresentative W (IndicatorFilling.project (latticeArea basis) f) (W.variation.real univ) ∧
      W univ = 0 := by
  have hZero : W univ = 0 := by
    ext i
    let ω : SmoothTorusOneForm basis :=
      ⟨ContinuousMap.const (Torus basis) (PiLp.proj 2 (fun _ : Fin 2 => ℝ) i), contDiff_const⟩
    have h := hW ω
    rw [areaDensityBoundary_apply] at h
    simp only [ω, exteriorDerivativeCoefficient_constant, mul_zero, integral_zero] at h
    change 0 = vectorMeasureOneFormEval W (fun _ : Torus basis => PiLp.proj 2 (fun _ : Fin 2 => ℝ) i) at h
    rw [vectorMeasureOneFormEval_coordinate] at h
    exact h.symm
  have hInt : ∀ᵐ q ∂latticeArea basis, ∃ m : ℤ, f.val q = m := f.property.mono fun _ h => by
    rcases h with h | h
    · exact ⟨0, by simpa only [Int.cast_zero] using h⟩
    · exact ⟨1, by simpa only [Int.cast_one] using h⟩
  have hRelative : HasTorusRelativeDensity W f.val := by
    refine ⟨hInt, fun ω hω => ?_⟩
    rw [hW ⟨ω, hω⟩, hZero]
    simp [latticeReferenceEval]
  have hParity : densityParityFilling f.val hInt = f := by
    apply Subtype.ext
    apply Lp.ext
    filter_upwards [coeFn_densityParity f.val, f.property] with q hq h01
    change densityParity f.val q = f.val q
    rw [hq]
    rcases h01 with h | h
    · rw [h, densityParityValue_zero]
    · rw [h, ← Int.cast_one (R := ℝ), densityParityValue_intCast]
      norm_num
  exact ⟨⟨inferInstance, ⟨0, by simp [hZero]⟩, ⟨f.val, hRelative, congrArg _ hParity⟩, rfl⟩, hZero⟩

set_option maxHeartbeats 950000 in
/-- The compactness and mass-equality part of closed graph for the torus
density model, at a limit with finite indicator boundary. -/
theorem exists_subseq_torusDensityRepresentatives_of_mass_limit
    (U : ℕ → VectorMeasure (Torus basis) Plane)
    (σ : ℕ → IndicatorFilling.ComplementQuotient (latticeArea basis)) (m : ℕ → ℝ)
    (hU : ∀ n, IsTorusDensityRepresentative (U n) (σ n) (m n))
    (f : IndicatorFilling (latticeArea basis)) (W : VectorMeasure (Torus basis) Plane)
    [IsFiniteMeasure W.variation]
    (hW : ∀ ω : SmoothTorusOneForm basis, areaDensityBoundary ω.val ω.property f.val =
      vectorMeasureOneFormEval W ω.val)
    (hσ : Tendsto σ atTop (𝓝 (IndicatorFilling.project (latticeArea basis) f)))
    (hm : Tendsto m atTop (𝓝 (W.variation.real univ))) :
    ∃ (V : VectorMeasure (Torus basis) Plane) (k : ℕ → ℕ) (w : ℕ → Lp ℝ 1 (latticeArea basis)),
      StrictMono k ∧ IsTorusDensityRepresentative V (IndicatorFilling.project (latticeArea basis) f)
        (W.variation.real univ) ∧ (∀ n, U (k n) univ = V univ) ∧
      (∀ ω : ContinuousOneForm basis, Tendsto (fun n => vectorMeasureOneFormEval (U (k n)) ω)
        atTop (𝓝 (vectorMeasureOneFormEval V ω))) ∧
      (∀ n, ∀ᵐ q ∂latticeArea basis, ∃ j : ℤ, w n q = j) ∧ Tendsto w atTop (𝓝 0) ∧
      ∀ n (ω : SmoothTorusOneForm basis), areaDensityBoundary ω.val ω.property (w n) =
        vectorMeasureOneFormEval (U (k n)) ω.val - vectorMeasureOneFormEval V ω.val := by
  let _ (n : ℕ) : IsFiniteMeasure (U n).variation := (hU n).finiteVariation
  obtain ⟨B, hB⟩ := hm.bddAbove_range
  have hBound (n : ℕ) : (U n).variation.real univ ≤ B := by
    rw [(hU n).mass]
    exact hB (mem_range_self n)
  obtain ⟨V, k, z, τ, w, hV, hk, -, hZ, hLabel, hWeak, hParity, hT, hInt, hw, hTrace⟩ :=
    exists_subseq_evenLabelDensity_flatFillings U σ (fun n => (hU n).parity) (fun n => (hU n).evenLabel)
      (measureReal_nonneg.trans (hBound 0)) hBound
  let := hV
  have hμ : latticeArea basis univ ≠ 0 := by
    rw [latticeArea_univ, ENNReal.ofReal_ne_zero_iff]
    exact abs_pos.mpr (signedLatticeArea_ne_zero basis)
  let := IndicatorFilling.t2Space_complementQuotient (latticeArea basis) hμ
  rw [tendsto_nhds_unique hT (hσ.comp hk.tendsto_atTop)] at hParity
  have hUpper : V.variation.real univ ≤ W.variation.real univ :=
    torusVectorMeasure_variation_le_of_weak_convergence (fun n => U (k n)) V
      (fun n => ((hU (k n)).mass).le) (hm.comp hk.tendsto_atTop) (fun ω _ => hWeak ω)
  have hLower := parityFilling_boundaryMass_le_of_even_label V W z hZ f hParity hW
  exact ⟨V, k, w, hk, ⟨hV, ⟨z, hZ⟩, hParity, le_antisymm hUpper hLower⟩,
    hLabel, hWeak, hInt, hw, hTrace⟩

/-- In the density model a weakly convergent sequence of mass-attaining
representatives has a mass-attaining limit and an eventually constant label
whenever its parity classes and boundary masses converge. -/
theorem isTorusDensityRepresentative_of_weak_and_mass_limit
    (U : ℕ → VectorMeasure (Torus basis) Plane) (V : VectorMeasure (Torus basis) Plane)
    (σ : ℕ → IndicatorFilling.ComplementQuotient (latticeArea basis)) (m : ℕ → ℝ)
    (hU : ∀ n, IsTorusDensityRepresentative (U n) (σ n) (m n))
    (f : IndicatorFilling (latticeArea basis)) (W : VectorMeasure (Torus basis) Plane)
    [IsFiniteMeasure W.variation]
    (hW : ∀ ω : SmoothTorusOneForm basis, areaDensityBoundary ω.val ω.property f.val =
      vectorMeasureOneFormEval W ω.val)
    (hσ : Tendsto σ atTop (𝓝 (IndicatorFilling.project (latticeArea basis) f)))
    (hm : Tendsto m atTop (𝓝 (W.variation.real univ)))
    (hWeak : ∀ ω : SmoothTorusOneForm basis, Tendsto (fun n => vectorMeasureOneFormEval (U n) ω.val)
      atTop (𝓝 (vectorMeasureOneFormEval V ω.val))) :
    IsTorusDensityRepresentative V (IndicatorFilling.project (latticeArea basis) f)
      (W.variation.real univ) ∧ ∀ᶠ n in atTop, U n univ = V univ := by
  obtain ⟨A, k, _, hk, hA, -, hSubseq, -, -, -⟩ :=
    exists_subseq_torusDensityRepresentatives_of_mass_limit U σ m hU f W hW hσ hm
  have he : A = V := by
    apply torusVectorMeasure_ext_of_smooth_tests
    intro ω hω
    exact tendsto_nhds_unique (hSubseq ω) ((hWeak ⟨ω, hω⟩).comp hk.tendsto_atTop)
  subst A
  let _ (n : ℕ) : IsFiniteMeasure (U n).variation := (hU n).finiteVariation
  let := hA.finiteVariation
  have hTotal := tendsto_torusVectorMeasure_total_of_weak (fun ω hω => hWeak ⟨ω, hω⟩)
  exact ⟨hA, (eventually_evenLabel_eq_of_tendsto (fun n => (hU n).evenLabel) hTotal).2⟩

end MinMax.FlatTorus
