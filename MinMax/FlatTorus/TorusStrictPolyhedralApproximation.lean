import MinMax.FlatTorus.TorusMassControlledArcApproximation
import MinMax.FlatTorus.TorusWeightedArcPolyhedralApproximation

/-! # Endpoint-preserving strict approximation of rectifiable torus currents -/

namespace MinMax.FlatTorus

open Filter MeasureTheory Set Topology
open scoped ENNReal

variable {basis : LatticeBasis}

private theorem variation_real_add_le (U V : VectorMeasure (Torus basis) Plane)
    [IsFiniteMeasure U.variation] [IsFiniteMeasure V.variation] :
    (U + V).variation.real univ ≤ U.variation.real univ + V.variation.real univ := by
  have h : (U + V).variation.real univ ≤ (U.variation + V.variation).real univ :=
    ENNReal.toReal_mono (measure_ne_top _ _) (VectorMeasure.variation_add_le univ)
  rwa [measureReal_add_apply] at h

/-- A rectifiable torus current with finite signed endpoints admits a
polyhedral approximation with those exact endpoints, controlled mass, and
arbitrarily small oriented remainder and filling. -/
theorem TorusIntegerRectifiableOne.exists_polyhedral_approximation_exact_endpoint
    (R : TorusIntegerRectifiableOne basis) (d : Torus basis →₀ ℤ)
    (hR : HasTorusFiniteOrientedBoundary R.toVectorMeasure d) {ε : ℝ} (hε : 0 < ε) :
    ∃ (P : torusPolyhedralOneChains basis) (E : torusIntegerRectifiableOneMeasures basis)
      (u : torusIntegerAreaDensities basis),
      torusPolyhedralEndpoint basis P = d ∧ P.val.variation.real univ < R.toVectorMeasure.variation.real univ + ε ∧
      E.val.variation.real univ < ε ∧ ‖u.val‖ < ε ∧
      ∀ ω : SmoothTorusOneForm basis, vectorMeasureOneFormEval R.toVectorMeasure ω.val -
        vectorMeasureOneFormEval P.val ω.val = vectorMeasureOneFormEval E.val ω.val +
          areaDensityBoundary ω.val ω.property u.val := by
  classical
  obtain ⟨J, hJ, α, k, hNear, hLen⟩ := R.exists_mass_controlled_embeddedArc_approximation (half_pos hε)
  let _ := hJ
  let A (j : J) : torusArcGeneratedOneChains basis :=
    ⟨torusPathVectorMeasure (α j).initialLift (α j).path (α j).projects,
      .arc (α j).initialLift (α j).projects (α j).lipschitz (α j).injective.injOn (subset_univ _)⟩
  let W := ∑ j, k j • A j
  have hW : W.val = ∑ j, k j • (A j).val := by
    change (torusArcGeneratedOneChains basis).subtype _ = _
    simp only [map_sum, map_zsmul, AddSubgroup.subtype_apply]
  have hEndW : torusArcGeneratedEndpoint basis W =
      ∑ j, k j • (Finsupp.single (α j).target 1 - Finsupp.single (α j).source 1) := by
    have hA (j : J) : torusArcGeneratedEndpoint basis (A j) = _ :=
      torusArcGeneratedEndpoint_arc (α j).initialLift (α j).path (α j).projects (α j).lipschitz (A j).property
    simp only [W, map_sum, map_zsmul, hA]
  let Q := R.toVectorMeasure - W.val
  have hQnear : Q.variation.real univ < ε / 2 := by simpa only [Q, hW, A] using hNear
  have hWRect : W.val ∈ torusIntegerRectifiableOneMeasures basis := by
    apply torusEmbeddedArcMeasures_le_integerRectifiable
    rw [hW]
    exact (torusEmbeddedArcMeasures basis).sum_mem fun j _ =>
      (torusEmbeddedArcMeasures basis).zsmul_mem (AddSubgroup.subset_closure ⟨α j, rfl⟩) (k j)
  have hQRect : Q ∈ torusIntegerRectifiableOneMeasures basis :=
    sub_mem R.toRectifiableMeasure.property hWRect
  let Q' : torusIntegerRectifiableOneMeasures basis := ⟨Q, hQRect⟩
  let _ : IsFiniteMeasure Q.variation := by
    obtain ⟨S, hS⟩ := hQRect
    rw [← hS]
    infer_instance
  let _ := W.property.isFiniteMeasure_variation
  have hQ : HasTorusFiniteOrientedBoundary Q (d - torusArcGeneratedEndpoint basis W) := by
    intro ψ hψ
    let ω : ContinuousOneForm basis := ⟨testDerivative ψ, continuous_testDerivative hψ⟩
    change vectorMeasureOneFormEval (R.toVectorMeasure - W.val) ω = _
    rw [vectorMeasureOneFormEval_sub, map_sub]
    exact congrArg₂ (· - ·) (hR ψ hψ) (hasTorusFiniteOrientedBoundary_torusArcGeneratedEndpoint W ψ hψ)
  obtain ⟨C, hC, hCost⟩ := hQ.exists_polyhedral_correction
  obtain ⟨B, u, hBEnd, hBMass, hULim, hFill⟩ :=
    exists_polyhedral_approximation_of_weighted_embeddedArcs_with_filling Finset.univ α k
  obtain ⟨n, hn⟩ := ((continuous_norm.continuousAt.tendsto.comp hULim).eventually_lt_const
    (by simpa only [norm_zero] using hε)).exists
  let P := B n + C
  let E : torusIntegerRectifiableOneMeasures basis :=
    Q' - ⟨C.val, torusPolyhedralOneChains_le_integerRectifiable C.property⟩
  have hEP : E.val = Q - C.val := rfl
  refine ⟨P, E, u n, ?_, ?_, ?_, hn, ?_⟩
  · change torusPolyhedralEndpoint basis (B n + C) = d
    rw [map_add, hBEnd n, ← hEndW, hC]
    abel
  · change ((B n).val + C.val).variation.real univ < _
    have hMass := variation_real_add_le (B n).val C.val
    have hLen' := hLen
    exact hMass.trans_lt (by linarith only [hBMass n, hLen', hCost, hQnear])
  · rw [hEP, sub_eq_add_neg]
    let _ : IsFiniteMeasure (-C.val).variation := by rw [VectorMeasure.variation_neg]; infer_instance
    have hMass := variation_real_add_le Q (-C.val)
    rw [VectorMeasure.variation_neg] at hMass
    exact hMass.trans_lt (by linarith only [hCost, hQnear])
  · intro ω
    have hFill' : areaDensityBoundary ω.val ω.property (u n).val =
        vectorMeasureOneFormEval W.val ω.val - vectorMeasureOneFormEval (B n).val ω.val := by
      simpa only [hW, A] using hFill n ω
    rw [hEP, hFill', vectorMeasureOneFormEval_sub, show P.val = (B n).val + C.val from rfl,
      vectorMeasureOneFormEval_add _ _ ω.val.continuous.measurable ω.val.norm_coe_le_norm]
    change _ = vectorMeasureOneFormEval (R.toVectorMeasure - W.val) ω.val - _ + _
    rw [vectorMeasureOneFormEval_sub]
    ring

/-- Every rectifiable current with finite signed endpoints is a weak limit
of polyhedral chains with those same endpoints and convergent masses. -/
theorem TorusIntegerRectifiableOne.exists_strict_polyhedral_approximation
    (R : TorusIntegerRectifiableOne basis) (d : Torus basis →₀ ℤ)
    (hR : HasTorusFiniteOrientedBoundary R.toVectorMeasure d) :
    ∃ P : ℕ → torusPolyhedralOneChains basis,
      (∀ n, torusPolyhedralEndpoint basis (P n) = d) ∧
      Tendsto (fun n => (P n).val.variation.real univ) atTop (𝓝 (R.toVectorMeasure.variation.real univ)) ∧
      ∀ ω : SmoothTorusOneForm basis, Tendsto (fun n => vectorMeasureOneFormEval (P n).val ω.val) atTop
        (𝓝 (vectorMeasureOneFormEval R.toVectorMeasure ω.val)) := by
  let ε (n : ℕ) : ℝ := 1 / ((n : ℝ) + 1)
  have hε (n : ℕ) : 0 < ε n := by dsimp only [ε]; positivity
  have hLimε : Tendsto ε atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  choose P E u hEnd hMass hE hu hEval using fun n => R.exists_polyhedral_approximation_exact_endpoint d hR (hε n)
  have hWeak (ω : SmoothTorusOneForm basis) : Tendsto (fun n => vectorMeasureOneFormEval (P n).val ω.val) atTop
      (𝓝 (vectorMeasureOneFormEval R.toVectorMeasure ω.val)) := by
    let B := areaDensityBoundary ω.val ω.property
    have hDist (n : ℕ) : dist (vectorMeasureOneFormEval (P n).val ω.val)
        (vectorMeasureOneFormEval R.toVectorMeasure ω.val) ≤ (‖ω.val‖ + ‖B‖) * ε n := by
      rw [Real.dist_eq, abs_sub_comm, hEval n ω]
      have h₁ := abs_vectorMeasureOneFormEval_le (E n).val ω.val.continuous.measurable ω.val.norm_coe_le_norm
      have h₂ : |B (u n).val| ≤ ‖B‖ * ‖(u n).val‖ := by
        simpa only [Real.norm_eq_abs] using B.le_opNorm (u n).val
      calc
        _ ≤ |vectorMeasureOneFormEval (E n).val ω.val| + |B (u n).val| := abs_add_le _ _
        _ ≤ ‖ω.val‖ * ε n + ‖B‖ * ε n := add_le_add
          (h₁.trans (mul_le_mul_of_nonneg_left (hE n).le (norm_nonneg _)))
          (h₂.trans (mul_le_mul_of_nonneg_left (hu n).le (norm_nonneg _)))
        _ = _ := (add_mul _ _ _).symm
    apply tendsto_iff_dist_tendsto_zero.mpr
    exact squeeze_zero (fun _ => dist_nonneg) hDist (by simpa only [mul_zero] using hLimε.const_mul (‖ω.val‖ + ‖B‖))
  refine ⟨P, hEnd, ?_, hWeak⟩
  apply tendsto_torusVectorMeasure_mass_of_weak_of_upper _ _ (fun n => (hMass n).le)
  · simpa only [add_zero] using tendsto_const_nhds.add hLimε
  · exact fun ω hω => hWeak ⟨ω, hω⟩

end MinMax.FlatTorus
