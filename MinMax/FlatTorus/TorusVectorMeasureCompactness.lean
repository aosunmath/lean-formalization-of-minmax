import MinMax.FlatTorus.TorusVectorMeasureMass
import MinMax.VolumeSpectrum.SignedMeasureCompactness

/-!
# Weak sequential compactness of torus vector measures

Extract a common weakly convergent subsequence of the two signed
coordinate measures and assemble the limiting vector measure. The
smooth test bound controls its mass by the same uniform bound.
-/

namespace MinMax.FlatTorus

open Filter Function MeasureTheory Set Topology
open scoped ENNReal

variable {X : Type*} [MeasurableSpace X]

private noncomputable def vectorMeasureOfPlaneCoordinates (m : Fin 2 → SignedMeasure X) : VectorMeasure X Plane where
  measureOf' s := WithLp.toLp 2 (fun i => m i s)
  empty' := by
    ext i
    exact (m i).empty
  not_measurable' s hs := by
    ext i
    exact (m i).not_measurable hs
  m_iUnion' := by
    intro s hs hd
    have h : HasSum (fun (n : ℕ) (i : Fin 2) => m i (s n)) (fun i => m i (⋃ n, s n)) := by
      rw [HasSum, tendsto_pi_nhds]
      intro i
      simp only [Finset.sum_apply]
      exact (m i).m_iUnion hs hd
    exact h.mapL (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2 => ℝ)).symm.toContinuousLinearMap

private theorem vectorMeasureCoordinate_ofPlaneCoordinates (m : Fin 2 → SignedMeasure X) (i : Fin 2) :
    vectorMeasureCoordinate (vectorMeasureOfPlaneCoordinates m) i = m i := by
  ext s _
  rfl

private theorem variation_vectorMeasureOfPlaneCoordinates_le (m : Fin 2 → SignedMeasure X) :
    (vectorMeasureOfPlaneCoordinates m).variation ≤ (m 0).variation + (m 1).variation := by
  apply VectorMeasure.variation_le_of_forall_enorm_le
  intro s hs
  let v := (vectorMeasureOfPlaneCoordinates m) s
  have hVec : v 0 • coordinateVector 0 + v 1 • coordinateVector 1 = v := by
    ext i
    fin_cases i <;> simp [coordinateVector, PiLp.smul_apply, PiLp.add_apply]
  have hNorm : ‖v‖ₑ ≤ ‖m 0 s‖ₑ + ‖m 1 s‖ₑ := by
    have hUnit (i : Fin 2) : ‖coordinateVector i‖ₑ = 1 := by
      rw [← ofReal_norm, coordinateVector, PiLp.norm_single, norm_one, ENNReal.ofReal_one]
    calc
      ‖v‖ₑ = ‖v 0 • coordinateVector 0 + v 1 • coordinateVector 1‖ₑ := congrArg enorm hVec.symm
      _ ≤ ‖v 0 • coordinateVector 0‖ₑ + ‖v 1 • coordinateVector 1‖ₑ := enorm_add_le _ _
      _ = _ := by
        rw [enorm_smul, enorm_smul, hUnit, hUnit, mul_one, mul_one]
        rfl
  rw [Measure.add_apply]
  exact hNorm.trans (add_le_add ((m 0).enorm_measure_le_variation s) ((m 1).enorm_measure_le_variation s))

variable {basis : LatticeBasis}

set_option maxHeartbeats 650000 in
/-- Bounded torus vector measures have a weakly convergent subsequence
on all continuous one-forms, with the same mass upper bound. -/
theorem exists_subseq_torusVectorMeasure_weak (U : ℕ → VectorMeasure (Torus basis) Plane)
    [∀ n, IsFiniteMeasure (U n).variation] {B : ℝ} (hB : ∀ n, (U n).variation.real univ ≤ B) :
    ∃ (V : VectorMeasure (Torus basis) Plane) (k : ℕ → ℕ), IsFiniteMeasure V.variation ∧
      StrictMono k ∧ V.variation.real univ ≤ B ∧ ∀ ω : ContinuousOneForm basis,
      Tendsto (fun n => vectorMeasureOneFormEval (U (k n)) ω) atTop (𝓝 (vectorMeasureOneFormEval V ω)) := by
  have hCoord (n : ℕ) (i : Fin 2) : (vectorMeasureCoordinate (U n) i).variation.real univ ≤ B :=
    (ENNReal.toReal_mono (measure_ne_top (U n).variation univ)
      (variation_vectorMeasureCoordinate_le (U n) i univ)).trans (hB n)
  obtain ⟨v₀, k₀, hk₀, h₀⟩ := exists_subseq_signedMeasure_weak
    (fun n => vectorMeasureCoordinate (U n) 0) (fun n => hCoord n 0)
  obtain ⟨v₁, k₁, hk₁, h₁⟩ := exists_subseq_signedMeasure_weak
    (fun n => vectorMeasureCoordinate (U (k₀ n)) 1) (fun n => hCoord (k₀ n) 1)
  let m : Fin 2 → SignedMeasure (Torus basis) := ![v₀, v₁]
  let V := vectorMeasureOfPlaneCoordinates m
  let k := k₀ ∘ k₁
  let : ∀ i, IsFiniteMeasure (m i).variation := fun i => by
    rw [← SignedMeasure.totalVariation_eq_variation]
    infer_instance
  let hV : IsFiniteMeasure V.variation := isFiniteMeasure_of_le _ (variation_vectorMeasureOfPlaneCoordinates_le m)
  let := hV
  have hWeak (ω : ContinuousOneForm basis) :
      Tendsto (fun n => vectorMeasureOneFormEval (U (k n)) ω) atTop (𝓝 (vectorMeasureOneFormEval V ω)) := by
    let Ψ (i : Fin 2) : C(Torus basis, ℝ) := ⟨fun q => ω q (coordinateVector i),
      (ContinuousLinearMap.apply ℝ ℝ (coordinateVector i)).continuous.comp ω.continuous⟩
    have h0 := (h₀ (Ψ 0)).comp hk₁.tendsto_atTop
    have h1 := h₁ (Ψ 1)
    simp only [vectorMeasureOneFormEval, V, vectorMeasureCoordinate_ofPlaneCoordinates]
    exact h0.add h1
  exact ⟨V, k, hV, hk₀.comp hk₁, torusVectorMeasure_variation_le_of_weak_convergence
    (fun n => U (k n)) V (fun n => hB (k n)) tendsto_const_nhds (fun ω _ => hWeak ω), hWeak⟩

/-- Under a uniform mass bound, weak convergence on smooth periodic
one-forms gives weak convergence on all continuous one-forms. -/
theorem tendsto_torusVectorMeasure_eval_of_smooth_tests (U : ℕ → VectorMeasure (Torus basis) Plane)
    [∀ n, IsFiniteMeasure (U n).variation] (A : VectorMeasure (Torus basis) Plane) [IsFiniteMeasure A.variation]
    {B : ℝ} (hB : ∀ n, (U n).variation.real univ ≤ B)
    (hU : ∀ ω : ContinuousOneForm basis, ContDiff ℝ 1 (fun p : Plane => ω (p : Torus basis)) →
      Tendsto (fun n => vectorMeasureOneFormEval (U n) ω) atTop (𝓝 (vectorMeasureOneFormEval A ω)))
    (ω : ContinuousOneForm basis) :
    Tendsto (fun n => vectorMeasureOneFormEval (U n) ω) atTop (𝓝 (vectorMeasureOneFormEval A ω)) := by
  apply tendsto_of_subseq_tendsto
  intro r hr
  obtain ⟨V, k, hV, hk, -, hWeak⟩ := exists_subseq_torusVectorMeasure_weak (fun n => U (r n)) (fun n => hB (r n))
  let _ := hV
  have hEq : V = A := by
    apply torusVectorMeasure_ext_of_smooth_tests
    intro ψ hψ
    exact tendsto_nhds_unique (hWeak ψ) ((hU ψ hψ).comp (hr.comp hk.tendsto_atTop))
  exact ⟨k, hEq ▸ hWeak ω⟩

end MinMax.FlatTorus
