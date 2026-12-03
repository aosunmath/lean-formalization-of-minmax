import MinMax.FlatTorus.TorusIntegerDensityRectifiableBoundary
import MinMax.FlatTorus.TorusLoopFlatCompactness
import MinMax.FlatTorus.TorusRectifiableCycleLoopDecomposition

/-! # Flat compactness of oriented integer rectifiable torus cycles -/

namespace MinMax.FlatTorus

open Filter MeasureTheory Set Topology
open scoped ENNReal

variable {basis : LatticeBasis}

attribute [local instance] torusAmbientPolyhedralFlatGroup

/-- The difference of two rectifiable classes agrees with the mod-two
boundary of any integer density filling their oriented difference. -/
theorem TorusIntegerRectifiableOne.modTwoClass_sub_eq_integerDensityAmbientBoundary
    (R S : TorusIntegerRectifiableOne basis) (u : torusIntegerAreaDensities basis)
    (h : ∀ ω : SmoothTorusOneForm basis, areaDensityBoundary ω.val ω.property u.val =
      vectorMeasureOneFormEval R.toVectorMeasure ω.val - vectorMeasureOneFormEval S.toVectorMeasure ω.val) :
    R.modTwoClass - S.modTwoClass = torusIntegerDensityAmbientBoundary basis u := by
  let D := R.toRectifiableMeasure - S.toRectifiableMeasure
  obtain ⟨W, hW⟩ := D.property
  have hTrace (ω : SmoothTorusOneForm basis) : areaDensityBoundary ω.val ω.property u.val =
      vectorMeasureOneFormEval W.toVectorMeasure ω.val := by
    rw [hW]
    change _ = vectorMeasureOneFormEval (R.toVectorMeasure - S.toVectorMeasure) ω.val
    rw [vectorMeasureOneFormEval_sub, h ω]
  let ρ := torusIntegerRectifiableOneReduction basis
  have hB : ρ D = torusIntegerDensityAmbientBoundary basis u := by
    rw [show D = W.toRectifiableMeasure from Subtype.ext hW.symm]
    exact (torusIntegerRectifiableOneReduction_of_presentation W).trans
      (W.modTwoClass_eq_integerDensityAmbientBoundary u hTrace)
  change ρ (R.toRectifiableMeasure - S.toRectifiableMeasure) = _ at hB
  rwa [map_sub, torusIntegerRectifiableOneReduction_of_presentation,
    torusIntegerRectifiableOneReduction_of_presentation] at hB

/-- Oriented integer rectifiable cycles of uniformly bounded mass on a
flat torus admit a subsequence with a rectifiable cycle limit. The lattice
windings are fixed along the subsequence, and the oriented differences
from the limit bound integer densities of vanishing area. -/
theorem exists_subseq_rectifiableCycles_with_integral_flatFillings
    (R : ℕ → TorusIntegerRectifiableOne basis)
    (hR : ∀ n, HasTorusFiniteOrientedBoundary (R n).toVectorMeasure 0)
    {B : ℝ} (hMass : ∀ n, (R n).toVectorMeasure.variation.real univ ≤ B) :
    ∃ (S : TorusIntegerRectifiableOne basis) (k : ℕ → ℕ) (u : ℕ → torusIntegerAreaDensities basis),
      StrictMono k ∧ HasTorusFiniteOrientedBoundary S.toVectorMeasure 0 ∧ S.toVectorMeasure.variation.real univ ≤ B ∧
      (∀ n, (R (k n)).toVectorMeasure univ = S.toVectorMeasure univ) ∧
      (∀ ω : ContinuousOneForm basis, Tendsto (fun n => vectorMeasureOneFormEval (R (k n)).toVectorMeasure ω)
        atTop (𝓝 (vectorMeasureOneFormEval S.toVectorMeasure ω))) ∧ Tendsto (fun n => (u n).val) atTop (𝓝 0) ∧
      (∀ n (ω : SmoothTorusOneForm basis), areaDensityBoundary ω.val ω.property (u n).val =
        vectorMeasureOneFormEval (R (k n)).toVectorMeasure ω.val - vectorMeasureOneFormEval S.toVectorMeasure ω.val) ∧
      Tendsto (fun n => (R (k n)).modTwoClass) atTop (𝓝 S.modTwoClass) := by
  choose D hRep _ using fun n => (R n).exists_mass_additive_simpleLoopFamily_of_cycle (hR n)
  have hB : 0 ≤ B := measureReal_nonneg.trans (hMass 0)
  obtain ⟨V, k, w, hV, hk, hVMass, hLabel, hWeak, hwInt, hwLim, hwTrace⟩ :=
    exists_subseq_loopFamilies_flatFillings D (fun n => (R n).toVectorMeasure) hRep hB hMass
  let _ := hV
  let W := (R (k 0)).toVectorMeasure - V
  let _ : IsFiniteMeasure W.variation := isFiniteMeasure_of_le _ VectorMeasure.variation_sub_le
  have hW (ω : SmoothTorusOneForm basis) : areaDensityBoundary ω.val ω.property (w 0) =
      vectorMeasureOneFormEval W ω.val := by
    change _ = vectorMeasureOneFormEval ((R (k 0)).toVectorMeasure - V) ω.val
    rw [vectorMeasureOneFormEval_sub, hwTrace 0 ω.val ω.property]
  obtain ⟨Q, hQ⟩ := exists_integerRectifiableOne_of_areaIntegerDensityBoundary (w 0) (hwInt 0) W hW
  have hVRect : V ∈ torusIntegerRectifiableOneMeasures basis := by
    have he : V = (R (k 0)).toVectorMeasure - Q.toVectorMeasure := by rw [hQ]; dsimp only [W]; abel
    rw [he]
    exact sub_mem (R (k 0)).toRectifiableMeasure.property Q.toRectifiableMeasure.property
  obtain ⟨S, hS⟩ := hVRect
  have hClosed : HasTorusFiniteOrientedBoundary V 0 := by
    intro ψ hψ
    let ω : ContinuousOneForm basis := ⟨testDerivative ψ, continuous_testDerivative hψ⟩
    have hLim := hWeak ω
    have hZero (n : ℕ) : vectorMeasureOneFormEval (R (k n)).toVectorMeasure ω = 0 := by
      change vectorMeasureOneFormEval (R (k n)).toVectorMeasure (testDerivative ψ) = 0
      rw [hR (k n) ψ hψ, map_zero]
    simp_rw [hZero] at hLim
    change vectorMeasureOneFormEval V ω = _
    rw [tendsto_nhds_unique hLim tendsto_const_nhds, map_zero]
  let u (n : ℕ) : torusIntegerAreaDensities basis := ⟨w n, hwInt n⟩
  have hTrace (n : ℕ) (ω : SmoothTorusOneForm basis) : areaDensityBoundary ω.val ω.property (u n).val =
      vectorMeasureOneFormEval (R (k n)).toVectorMeasure ω.val - vectorMeasureOneFormEval S.toVectorMeasure ω.val := by
    rw [hS]
    exact hwTrace n ω.val ω.property
  refine ⟨S, k, u, hk, hS ▸ hClosed, ?_, ?_, ?_, hwLim, hTrace, ?_⟩
  · rwa [hS]
  · simpa only [hS] using hLabel
  · simpa only [hS] using hWeak
  · have hDist (n : ℕ) : dist (R (k n)).modTwoClass S.modTwoClass ≤ ‖w n‖ := by
      rw [dist_eq_norm, (R (k n)).modTwoClass_sub_eq_integerDensityAmbientBoundary S (u n) (hTrace n)]
      exact norm_torusIntegerDensityAmbientBoundary_le (u n)
    apply tendsto_iff_dist_tendsto_zero.mpr
    apply squeeze_zero (fun _ => dist_nonneg) hDist
    simpa only [norm_zero] using hwLim.norm

set_option maxHeartbeats 1200000 in
/-- Integer rectifiable torus chains of uniformly bounded mass and a fixed
finite signed boundary have a subsequential rectifiable limit with that same
boundary. Their differences from the limit bound integer densities of vanishing area. -/
theorem exists_subseq_rectifiableChains_with_fixed_endpoints
    (R : ℕ → TorusIntegerRectifiableOne basis) (d : Torus basis →₀ ℤ)
    (hR : ∀ n, HasTorusFiniteOrientedBoundary (R n).toVectorMeasure d)
    {B : ℝ} (hMass : ∀ n, (R n).toVectorMeasure.variation.real univ ≤ B) :
    ∃ (S : TorusIntegerRectifiableOne basis) (k : ℕ → ℕ) (u : ℕ → torusIntegerAreaDensities basis),
      StrictMono k ∧ HasTorusFiniteOrientedBoundary S.toVectorMeasure d ∧ S.toVectorMeasure.variation.real univ ≤ B ∧
      (∀ ω : ContinuousOneForm basis, Tendsto (fun n => vectorMeasureOneFormEval (R (k n)).toVectorMeasure ω)
        atTop (𝓝 (vectorMeasureOneFormEval S.toVectorMeasure ω))) ∧ Tendsto (fun n => (u n).val) atTop (𝓝 0) ∧
      (∀ n (ω : SmoothTorusOneForm basis), areaDensityBoundary ω.val ω.property (u n).val =
        vectorMeasureOneFormEval (R (k n)).toVectorMeasure ω.val - vectorMeasureOneFormEval S.toVectorMeasure ω.val) ∧
      Tendsto (fun n => (R (k n)).modTwoClass) atTop (𝓝 S.modTwoClass) := by
  have hDifference (n : ℕ) : ∃ Q : TorusIntegerRectifiableOne basis,
      Q.toVectorMeasure = (R n).toVectorMeasure - (R 0).toVectorMeasure :=
    ((R n).toRectifiableMeasure - (R 0).toRectifiableMeasure).property
  choose Q hQ using hDifference
  have hQClosed (n : ℕ) : HasTorusFiniteOrientedBoundary (Q n).toVectorMeasure 0 := by
    intro ψ hψ
    let ω : ContinuousOneForm basis := ⟨testDerivative ψ, continuous_testDerivative hψ⟩
    change vectorMeasureOneFormEval (Q n).toVectorMeasure ω = _
    rw [hQ n, vectorMeasureOneFormEval_sub]
    change vectorMeasureOneFormEval (R n).toVectorMeasure (testDerivative ψ) -
      vectorMeasureOneFormEval (R 0).toVectorMeasure (testDerivative ψ) = _
    rw [hR n ψ hψ, hR 0 ψ hψ, sub_self, map_zero]
  have hQMass (n : ℕ) : (Q n).toVectorMeasure.variation.real univ ≤ B + (R 0).toVectorMeasure.variation.real univ := by
    rw [hQ n]
    have h := ENNReal.toReal_mono (measure_ne_top ((R n).toVectorMeasure.variation +
      (R 0).toVectorMeasure.variation) univ)
      (VectorMeasure.variation_sub_le (μ := (R n).toVectorMeasure) (ν := (R 0).toVectorMeasure) univ)
    rw [Measure.add_apply, ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _)] at h
    calc
      _ ≤ (R n).toVectorMeasure.variation.real univ + (R 0).toVectorMeasure.variation.real univ := h
      _ ≤ _ := add_le_add (hMass n) le_rfl
  obtain ⟨T, k, u, hk, hT, _, _, hWeak, hULim, hTrace, _⟩ :=
    exists_subseq_rectifiableCycles_with_integral_flatFillings Q hQClosed hQMass
  obtain ⟨S, hS, _, _⟩ := T.exists_add (R 0)
  have hSumEval (ω : ContinuousOneForm basis) : vectorMeasureOneFormEval S.toVectorMeasure ω =
      vectorMeasureOneFormEval T.toVectorMeasure ω + vectorMeasureOneFormEval (R 0).toVectorMeasure ω := by
    rw [hS, vectorMeasureOneFormEval_add _ _ ω.continuous.measurable ω.norm_coe_le_norm]
  have hSEnd : HasTorusFiniteOrientedBoundary S.toVectorMeasure d := by
    intro ψ hψ
    exact (hSumEval ⟨testDerivative ψ, continuous_testDerivative hψ⟩).trans (by
      change vectorMeasureOneFormEval T.toVectorMeasure (testDerivative ψ) +
        vectorMeasureOneFormEval (R 0).toVectorMeasure (testDerivative ψ) = _
      rw [hT ψ hψ, hR 0 ψ hψ, map_zero, zero_add])
  have hDiffEval (n : ℕ) (ω : ContinuousOneForm basis) : vectorMeasureOneFormEval (Q n).toVectorMeasure ω =
      vectorMeasureOneFormEval (R n).toVectorMeasure ω - vectorMeasureOneFormEval (R 0).toVectorMeasure ω := by
    rw [hQ n, vectorMeasureOneFormEval_sub]
  have hSWeak (ω : ContinuousOneForm basis) :
      Tendsto (fun n => vectorMeasureOneFormEval (R (k n)).toVectorMeasure ω) atTop
        (𝓝 (vectorMeasureOneFormEval S.toVectorMeasure ω)) := by
    have h := (hWeak ω).add (tendsto_const_nhds (x := vectorMeasureOneFormEval (R 0).toVectorMeasure ω))
    simpa only [hDiffEval, sub_add_cancel, ← hSumEval] using h
  have hSMass : S.toVectorMeasure.variation.real univ ≤ B :=
    torusVectorMeasure_variation_le_of_weak_convergence (fun n => (R (k n)).toVectorMeasure) S.toVectorMeasure
      (fun n => hMass (k n)) tendsto_const_nhds fun ω _ => hSWeak ω
  have hSTrace (n : ℕ) (ω : SmoothTorusOneForm basis) : areaDensityBoundary ω.val ω.property (u n).val =
      vectorMeasureOneFormEval (R (k n)).toVectorMeasure ω.val - vectorMeasureOneFormEval S.toVectorMeasure ω.val := by
    rw [hTrace n ω, hDiffEval, hSumEval]
    abel
  refine ⟨S, k, u, hk, hSEnd, hSMass, hSWeak, hULim, hSTrace, ?_⟩
  have hDist (n : ℕ) : dist (R (k n)).modTwoClass S.modTwoClass ≤ ‖(u n).val‖ := by
    rw [dist_eq_norm, (R (k n)).modTwoClass_sub_eq_integerDensityAmbientBoundary S (u n) (hSTrace n)]
    exact norm_torusIntegerDensityAmbientBoundary_le (u n)
  exact tendsto_iff_dist_tendsto_zero.mpr (squeeze_zero (fun _ => dist_nonneg) hDist (by
    simpa only [norm_zero] using hULim.norm))

end MinMax.FlatTorus
