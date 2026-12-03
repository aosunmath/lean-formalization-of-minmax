import MinMax.FlatTorus.TorusIntegerDensityRectifiableBoundary
import MinMax.FlatTorus.TorusLoopFlatCompactness
import MinMax.FlatTorus.TorusRectifiableCycleLoopDecomposition

/-! # Flat compactness of oriented integer rectifiable torus cycles -/

namespace MinMax.FlatTorus

open Filter MeasureTheory Set Topology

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

end MinMax.FlatTorus
