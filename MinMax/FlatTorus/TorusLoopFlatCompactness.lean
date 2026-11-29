import MinMax.FlatTorus.TorusDensityFlatCompactness
import MinMax.FlatTorus.TorusLoopFamilyReference
import MinMax.FlatTorus.TorusVectorMeasureCompactness

/-!
# Flat compactness for loop-represented torus measures

Weak compactness and discreteness fix the lattice label along a tail.
Subtracting a single term gives integer-density boundaries. Compactness
of the normalized densities yields vanishing fillings of the differences.
-/

namespace MinMax.FlatTorus

open Filter Function MeasureTheory Set Topology
open scoped ENNReal

variable {basis : LatticeBasis}

private theorem ae_latticeArea_eq_probability : ae (latticeArea basis) = ae (latticeProbability basis) :=
  Measure.ae_ennreal_smul_measure_eq
    (ENNReal.ofReal_pos.mpr (abs_pos.mpr (signedLatticeArea_ne_zero basis))).ne' _

private theorem areaDensityBoundary_eq_scaled_trace (ω : SmoothTorusOneForm basis)
    {u : Lp ℝ 1 (latticeArea basis)} {v : Lp ℝ 1 (latticeProbability basis)}
    (h : (⇑u : Torus basis → ℝ) =ᵐ[latticeProbability basis] v) :
    areaDensityBoundary ω.val ω.property u = |signedLatticeArea basis| * densityBoundaryTrace basis v ω := by
  rw [areaDensityBoundary_apply]
  change (∫ q, u q * exteriorDerivativeCoefficient ω.val q
    ∂(ENNReal.ofReal |signedLatticeArea basis| • latticeProbability basis)) = _
  rw [integral_smul_measure, ENNReal.toReal_ofReal (abs_nonneg _), smul_eq_mul]
  congr 1
  exact integral_congr_ae (h.mono fun q hq => congrArg (· * exteriorDerivativeCoefficient ω.val q) hq)

set_option maxHeartbeats 1100000 in
/-- A mass-bounded sequence of represented cycles on a flat torus has a
subsequence converging to a finite vector measure, with differences that
bound integer densities of vanishing unnormalized mass. -/
theorem exists_subseq_loopFamilies_flatFillings {H : ℕ → Set (Torus basis)}
    (D : ∀ n, SupportedLoopFamily (H n)) (U : ℕ → VectorMeasure (Torus basis) Plane)
    [∀ n, IsFiniteMeasure (U n).variation] (hD : ∀ n, (D n).Represents (U n))
    {B : ℝ} (hB : 0 ≤ B) (hMass : ∀ n, (U n).variation.real univ ≤ B) :
    ∃ (V : VectorMeasure (Torus basis) Plane) (k : ℕ → ℕ) (w : ℕ → Lp ℝ 1 (latticeArea basis)),
      IsFiniteMeasure V.variation ∧ StrictMono k ∧ V.variation.real univ ≤ B ∧
      (∀ n, U (k n) univ = V univ) ∧
      (∀ ω : ContinuousOneForm basis, Tendsto (fun n => vectorMeasureOneFormEval (U (k n)) ω)
        atTop (𝓝 (vectorMeasureOneFormEval V ω))) ∧
      (∀ n, ∀ᵐ q ∂latticeArea basis, ∃ m : ℤ, w n q = m) ∧ Tendsto w atTop (𝓝 0) ∧
      ∀ n (ω : ContinuousOneForm basis) (hω : ContDiff ℝ 1 (fun p : Plane => ω (p : Torus basis))),
        areaDensityBoundary ω hω (w n) = vectorMeasureOneFormEval (U (k n)) ω - vectorMeasureOneFormEval V ω := by
  obtain ⟨V, k, hV, hk, hVB, hWeak⟩ := exists_subseq_torusVectorMeasure_weak U hMass
  let := hV
  have hTot := tendsto_torusVectorMeasure_total_of_weak (U := fun n => U (k n)) (V := V) (fun ω _ => hWeak ω)
  have hLat (n : ℕ) : U (k n) univ ∈ lattice basis := SupportedLoopFamily.totalVector_mem_lattice (hD (k n))
  have hClosed : IsClosed ((lattice basis).toAddSubgroup : Set Plane) :=
    (lattice basis).toAddSubgroup.isClosed_of_discreteTopology
  have hVLat := hClosed.mem_of_tendsto hTot (Eventually.of_forall hLat)
  obtain ⟨N, hN⟩ := eventually_atTop.mp (eventually_eq_of_tendsto_lattice hLat hVLat hTot)
  let ℓ (n : ℕ) := k (n + N)
  have hShift : StrictMono (fun n : ℕ => n + N) := fun _ _ h => Nat.add_lt_add_right h N
  have hℓ : StrictMono ℓ := hk.comp hShift
  have hLabel (n : ℕ) : U (ℓ n) univ = V univ := hN (n + N) (Nat.le_add_left _ _)
  choose u hu hU using fun n => exists_integralDensity_loopFamily_sub_latticeReference (hD (ℓ n))
  let A := |signedLatticeArea basis|
  have hA : 0 < A := abs_pos.mpr (signedLatticeArea_ne_zero basis)
  let d (n : ℕ) := u n - u 0
  have hd (n : ℕ) : Integrable (d n) (latticeProbability basis) :=
    (integrable_smul_measure (ENNReal.ofReal_pos.mpr hA).ne' ENNReal.ofReal_ne_top).mp (L1.integrable_coeFn (d n))
  let p (n : ℕ) : Lp ℝ 1 (latticeProbability basis) := ((memLp_one_iff_integrable).mpr (hd n)).toLp (d n)
  have hp (n : ℕ) : (⇑(p n) : Torus basis → ℝ) =ᵐ[latticeProbability basis] d n :=
    ((memLp_one_iff_integrable).mpr (hd n)).coeFn_toLp
  have hInt (n : ℕ) : ∀ᵐ q ∂latticeProbability basis, ∃ m : ℤ, p n q = m := by
    have hdInt : ∀ᵐ q ∂latticeArea basis, ∃ m : ℤ, d n q = m := by
      filter_upwards [hu n, hu 0, Lp.coeFn_sub (u n) (u 0)] with q ⟨i, hi⟩ ⟨j, hj⟩ hq
      exact ⟨i - j, by rw [hq, Pi.sub_apply, hi, hj, Int.cast_sub]⟩
    rw [ae_latticeArea_eq_probability] at hdInt
    filter_upwards [hdInt, hp n] with q hq he
    exact he.symm ▸ hq
  have hpTrace (n : ℕ) (ω : SmoothTorusOneForm basis) : densityBoundaryTrace basis (p n) ω =
      (vectorMeasureOneFormEval (U (ℓ n)) ω.val - vectorMeasureOneFormEval (U (ℓ 0)) ω.val) / A := by
    apply (eq_div_iff hA.ne').mpr
    rw [mul_comm, ← areaDensityBoundary_eq_scaled_trace ω (hp n).symm]
    change areaDensityBoundary ω.val ω.property (u n - u 0) = _
    rw [map_sub, hU n ω.val ω.property, hU 0 ω.val ω.property, hLabel n, hLabel 0]
    ring
  let b (ω : SmoothTorusOneForm basis) :=
    (vectorMeasureOneFormEval V ω.val - vectorMeasureOneFormEval (U (ℓ 0)) ω.val) / A
  have hB' : 0 ≤ (B + B) / A := div_nonneg (add_nonneg hB hB) hA.le
  have hVar (n : ℕ) : TorusVariationBound (p n) ((B + B) / A) := by
    apply torusVariationBound_of_densityBoundaryTrace hB'
    intro ω
    have hEval (j : ℕ) : ‖vectorMeasureOneFormEval (U j) ω.val‖ ≤ B * ‖ω.val‖ := by
      rw [Real.norm_eq_abs, mul_comm B]
      exact (abs_vectorMeasureOneFormEval_le (U j) ω.val.continuous.measurable ω.val.norm_coe_le_norm).trans
        (mul_le_mul_of_nonneg_left (hMass j) (norm_nonneg _))
    rw [hpTrace, norm_div, Real.norm_eq_abs A, abs_of_nonneg hA.le]
    apply (div_le_iff₀ hA).mpr
    calc
      _ ≤ ‖vectorMeasureOneFormEval (U (ℓ n)) ω.val‖ + ‖vectorMeasureOneFormEval (U (ℓ 0)) ω.val‖ := norm_sub_le _ _
      _ ≤ B * ‖ω.val‖ + B * ‖ω.val‖ := add_le_add (hEval _) (hEval _)
      _ = _ := by rw [← add_mul, mul_comm ((B + B) / A), mul_assoc, div_mul_cancel₀ _ hA.ne', mul_comm]
  have hpWeak (ω : SmoothTorusOneForm basis) :
      Tendsto (fun n => densityBoundaryTrace basis (p n) ω) atTop (𝓝 (b ω)) := by
    simp_rw [hpTrace]
    exact (((hWeak ω.val).comp hShift.tendsto_atTop).sub_const _).div_const A
  obtain ⟨_, w, j, hj, _, _, hw, hwStrong, hwTrace, _⟩ :=
    exists_subseq_integralDensity_flatFillings_of_trace p b hB' hVar hInt hpWeak
  let W (n : ℕ) : Lp ℝ 1 (latticeArea basis) := ((Lp.memLp (w n)).smul_measure ENNReal.ofReal_ne_top).toLp (w n)
  have hW (n : ℕ) : (⇑(W n) : Torus basis → ℝ) =ᵐ[latticeArea basis] w n :=
    ((Lp.memLp (w n)).smul_measure ENNReal.ofReal_ne_top).coeFn_toLp
  have hWprob (n : ℕ) : (⇑(W n) : Torus basis → ℝ) =ᵐ[latticeProbability basis] w n := by
    have h := hW n
    rwa [ae_latticeArea_eq_probability] at h
  refine ⟨V, ℓ ∘ j, W, hV, hℓ.comp hj, hVB, fun n => hLabel (j n), ?_, ?_, ?_, ?_⟩
  · exact fun ω => ((hWeak ω).comp hShift.tendsto_atTop).comp hj.tendsto_atTop
  · intro n
    have h := hw n
    rw [← ae_latticeArea_eq_probability] at h
    filter_upwards [h, hW n] with q hq he
    exact he.symm ▸ hq
  · have hNorm (n : ℕ) : ‖W n‖ = A * ‖w n‖ := by
      rw [L1.norm_eq_integral_norm]
      change (∫ q, ‖W n q‖ ∂(ENNReal.ofReal |signedLatticeArea basis| • latticeProbability basis)) = _
      rw [integral_smul_measure, ENNReal.toReal_ofReal (abs_nonneg _),
        smul_eq_mul, L1.norm_eq_integral_norm, integral_congr_ae ((hWprob n).mono fun _ hq => congrArg norm hq)]
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    simp_rw [hNorm]
    simpa only [mul_zero, norm_zero] using (hwStrong.norm.const_mul A)
  · intro n ω hω
    let o : SmoothTorusOneForm basis := ⟨ω, hω⟩
    rw [areaDensityBoundary_eq_scaled_trace o (hWprob n), hwTrace n o, hpTrace]
    change A * ((_ - _) / A - (_ - _) / A) = _
    rw [← sub_div, mul_comm A, div_mul_cancel₀ _ hA.ne']
    simp only [o, Function.comp_apply]
    ring

end MinMax.FlatTorus
