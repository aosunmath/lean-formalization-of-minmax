import MinMax.FlatTorus.TorusArcIntegerWeightApproximation
import MinMax.FlatTorus.TorusWeightedSubarcCells
import MinMax.VolumeSpectrum.DisjointIntervalIntegerWeights

/-! # Arc approximations controlled by oriented rectifiable mass -/

namespace MinMax.FlatTorus

open Filter Function MeasureTheory Set unitInterval
open scoped ENNReal

variable {basis : LatticeBasis}

private theorem variation_real_zsmul_univ (V : VectorMeasure (Torus basis) Plane) (k : ℤ) :
    (k • V).variation.real univ = |(k : ℝ)| * V.variation.real univ := by
  have h : (k : ℝ) • V = k • V := by
    apply VectorMeasure.ext
    intro B _
    exact Int.cast_smul_eq_zsmul ℝ k (V B)
  rw [← h, VectorMeasure.variation_smul,
    measureReal_def, Measure.smul_apply, Measure.nnreal_smul_coe_apply,
    ENNReal.toReal_mul, ENNReal.coe_toReal, coe_nnnorm, Real.norm_eq_abs]
  rfl

/-- The variation of a sum on disjoint measurable restrictions controls
the sum of the variations of the individual terms. -/
private theorem sum_weighted_restriction_mass_le {J : Type*} (s : Finset J)
    (V : VectorMeasure (Torus basis) Plane) (S : J → Set (Torus basis)) (c : J → ℤ)
    (hS : ∀ j ∈ s, MeasurableSet (S j)) (hDis : (s : Set J).PairwiseDisjoint S)
    [IsFiniteMeasure (∑ j ∈ s, c j • V.restrict (S j)).variation] :
    (∑ j ∈ s, |(c j : ℝ)| * (V.restrict (S j)).variation.real univ) ≤
      (∑ j ∈ s, c j • V.restrict (S j)).variation.real univ := by
  classical
  let W := ∑ j ∈ s, c j • V.restrict (S j)
  have hRestr (j : J) (hj : j ∈ s) : W.restrict (S j) = c j • V.restrict (S j) := by
    change VectorMeasure.restrictGm (S j) (∑ i ∈ s, c i • V.restrict (S i)) = _
    rw [map_sum, Finset.sum_eq_single j]
    · rw [map_zsmul, VectorMeasure.restrictGm_apply, VectorMeasure.restrict_restrict V (hS j hj) (hS j hj), inter_self]
    · intro i hi hij
      rw [map_zsmul, VectorMeasure.restrictGm_apply, VectorMeasure.restrict_restrict V (hS j hj) (hS i hi),
        (hDis hj hi hij.symm).inter_eq, VectorMeasure.restrict_empty, zsmul_zero]
    · exact fun h => (h hj).elim
  calc
    _ = ∑ j ∈ s, W.variation.real (S j) := by
      apply Finset.sum_congr rfl
      intro j hj
      rw [← variation_real_zsmul_univ, ← hRestr j hj, VectorMeasure.variation_restrict (hS j hj),
        measureReal_restrict_apply_univ]
    _ ≤ _ := sum_measureReal_le_measureReal_univ (μ := W.variation) hS hDis

set_option maxHeartbeats 1200000 in
/-- A rectifiable current carried in one chart has a finite weighted subarc
approximation whose weighted length is at most the current mass plus the error. -/
theorem TorusIntegerRectifiableOne.exists_mass_controlled_subarcs (R : TorusIntegerRectifiableOne basis)
    (γ : EmbeddedTorusArc basis) (hR : R.carrier ⊆ range γ.path) {ε : ℝ} (hε : 0 < ε) :
    ∃ (J : Type) (_ : Fintype J) (α : J → EmbeddedTorusArc basis) (c : J → ℤ),
      let V (j : J) := torusPathVectorMeasure (α j).initialLift (α j).path (α j).projects
      (R.toVectorMeasure - ∑ j, c j • V j).variation.real univ < ε ∧
      (∑ j, |(c j : ℝ)| * (V j).variation.real univ) < R.toVectorMeasure.variation.real univ + ε := by
  classical
  let V := torusPathVectorMeasure γ.initialLift γ.path γ.projects
  let μ := torusArcParameterVariation γ.initialLift γ.path γ.projects
  let _ : IsFiniteMeasure μ :=
    isFiniteMeasure_torusArcParameterVariation γ.initialLift γ.path γ.projects γ.lipschitz γ.injective
  let _ : NullSingletonClass μ :=
    nullSingletonClass_torusArcParameterVariation γ.initialLift γ.path γ.projects γ.lipschitz γ.injective
  have hν : V.variation = (μH[1] : Measure (Torus basis)).restrict (range γ.path) :=
    variation_torusPathVectorMeasure_eq_hausdorffMeasure γ.initialLift γ.path γ.projects γ.lipschitz γ.injective.injOn
  obtain ⟨v, hv, hvI, hvD, hvU⟩ := exists_unit_torusArc_polar γ
  obtain ⟨m, hm, hmI, hmD, _⟩ :=
    R.exists_integerMultiplicity_on_superset hR (γ.isTorusRectifiableOrientation_of_polar hv hvU hvI hvD)
  rw [← hν] at hmI hmD
  have hInt : Integrable (fun q => (m q : ℝ)) V.variation := by
    apply (integrable_norm_iff ((measurable_of_countable (fun k : ℤ => (k : ℝ))).comp hm).aestronglyMeasurable).mp
    exact hmI.norm.congr (Eventually.of_forall fun q => by
      change ‖(m q : ℝ) • v q‖ = ‖(m q : ℝ)‖
      rw [norm_smul, hvU, mul_one])
  let e := (γ.path.continuous.isClosedEmbedding γ.injective).measurableEmbedding
  have hInt' : Integrable (fun t => (m (γ.path t) : ℝ)) μ :=
    e.integrable_map_iff.mp (γ.map_torusArcParameterVariation.symm ▸ hInt)
  obtain ⟨K, T, _, hStep, hNear⟩ := exists_unitInterval_step_integral_abs_sub_lt μ (m ∘ γ.path)
    (hm.comp γ.path.continuous.measurable) hInt' hε
  obtain ⟨cuts, w, _, _, hWeight⟩ := exists_intervalCells_integer_weight_representation μ K T (fun k _ => hStep k)
  let J := ↥(intervalCells cuts)
  let A (p : J) := Ioo p.val.1 p.val.2
  let S (p : J) := γ.path '' A p
  let c (p : J) := w p.val
  have hOrder (p : J) : p.val.1 < p.val.2 := (mem_intervalCells.mp p.property).2.2.1
  choose α hArc _ using fun p : J => γ.exists_subarc_interval_restriction (hOrder p)
  have hEq (p : J) : V.restrict (S p) = torusPathVectorMeasure (α p).initialLift (α p).path (α p).projects := hArc p
  let W := ∑ p : J, c p • V.restrict (S p)
  have hWM : W ∈ torusIntegerRectifiableOneMeasures basis := by
    apply torusEmbeddedArcMeasures_le_integerRectifiable
    apply (torusEmbeddedArcMeasures basis).sum_mem
    intro j _
    rw [hEq j]
    exact (torusEmbeddedArcMeasures basis).zsmul_mem (AddSubgroup.subset_closure ⟨α j, rfl⟩) (c j)
  let _ : IsFiniteMeasure W.variation := by
    obtain ⟨Q, hQ⟩ := hWM
    rw [← hQ]
    infer_instance
  have hNear' : (∫ t, |(m (γ.path t) : ℝ) - ∑ p : J, (c p : ℝ) * (A p).indicator 1 t| ∂μ) < ε := by
    apply (lt_of_eq_of_lt _ hNear)
    apply integral_congr_ae
    filter_upwards [hWeight] with t ht
    rw [show (∑ p : J, (c p : ℝ) * (A p).indicator 1 t) =
      ∑ p ∈ intervalCells cuts, (w p : ℝ) * (Ioo p.1 p.2).indicator 1 t from
      ((intervalCells cuts).sum_subtype (fun _ => Iff.rfl) (fun p => (w p : ℝ) * (Ioo p.1 p.2).indicator 1 t)).symm,
      ← ht]
    rfl
  have hNearW : (R.toVectorMeasure - W).variation.real univ < ε := by
    rw [← hmD]
    exact embeddedArcMeasure_variation_sub_weighted_restrictions_lt γ hvI hvD hvU hmI
      (K := Finset.univ) (T := A) (c := c) (fun _ _ => measurableSet_Ioo) hNear'
  have hDis : ((Finset.univ : Finset J) : Set J).PairwiseDisjoint S := by
    intro p _ q _ hpq
    apply disjoint_left.mpr
    rintro _ ⟨t, ht, rfl⟩ ⟨u, hu, he⟩
    obtain rfl := γ.injective he
    exact disjoint_left.mp (intervalCells_pairwiseDisjoint cuts p.property q.property (Subtype.val_injective.ne hpq)) ht hu
  have hLength : (∑ j : J, |(c j : ℝ)| * (V.restrict (S j)).variation.real univ) ≤ W.variation.real univ :=
    sum_weighted_restriction_mass_le Finset.univ V S c (fun _ _ => e.measurableSet_image' measurableSet_Ioo) hDis
  let _ : IsFiniteMeasure (R.toVectorMeasure - W).variation := by
    have h : R.toVectorMeasure - W ∈ torusIntegerRectifiableOneMeasures basis :=
      sub_mem R.toRectifiableMeasure.property hWM
    obtain ⟨Q, hQ⟩ := h
    rw [← hQ]
    infer_instance
  have hBound : W.variation.real univ ≤ R.toVectorMeasure.variation.real univ +
      (R.toVectorMeasure - W).variation.real univ := by
    have h := VectorMeasure.variation_add_le (μ := R.toVectorMeasure) (ν := -(R.toVectorMeasure - W)) univ
    rw [show R.toVectorMeasure + -(R.toVectorMeasure - W) = W by abel, VectorMeasure.variation_neg] at h
    have hMass : W.variation.real univ ≤
        (R.toVectorMeasure.variation + (R.toVectorMeasure - W).variation).real univ :=
      ENNReal.toReal_mono (measure_ne_top _ _) h
    rwa [measureReal_add_apply] at hMass
  have hNearMass : W.variation.real univ < R.toVectorMeasure.variation.real univ + ε := by
    linarith only [hBound, hNearW]
  refine ⟨J, inferInstance, α, c, ?_, ?_⟩
  · simpa only [W, hEq] using hNearW
  · rw [show (∑ j : J, |(c j : ℝ)| *
      (torusPathVectorMeasure (α j).initialLift (α j).path (α j).projects).variation.real univ) =
        ∑ j : J, |(c j : ℝ)| * (V.restrict (S j)).variation.real univ from
      Finset.sum_congr rfl fun j _ => by rw [hEq j]]
    exact hLength.trans_lt hNearMass

/-- An integer rectifiable measure has a variation approximation by finitely
many weighted arcs whose total weighted length approaches its mass. -/
theorem TorusIntegerRectifiableOne.exists_mass_controlled_embeddedArc_approximation
    (R : TorusIntegerRectifiableOne basis) {ε : ℝ} (hε : 0 < ε) :
    ∃ (J : Type) (_ : Fintype J) (α : J → EmbeddedTorusArc basis) (c : J → ℤ),
      let V (j : J) := torusPathVectorMeasure (α j).initialLift (α j).path (α j).projects
      (R.toVectorMeasure - ∑ j, c j • V j).variation.real univ < ε ∧
      (∑ j, |(c j : ℝ)| * (V j).variation.real univ) < R.toVectorMeasure.variation.real univ + ε := by
  classical
  obtain ⟨N, γ, P, Q, hChart, hQ, hSum, hMass⟩ := R.exists_finite_arcChart_decomposition_with_mass (half_pos hε)
  let δ : ℝ := ε / (2 * ((N : ℝ) + 1))
  have hδ : 0 < δ := by dsimp only [δ]; positivity
  have hBudget : (N : ℝ) * δ ≤ ε / 2 := by
    calc
      _ ≤ ((N : ℝ) + 1) * δ := mul_le_mul_of_nonneg_right (by linarith) hδ.le
      _ = ε / 2 := by
        dsimp only [δ]
        field_simp [show (N : ℝ) + 1 ≠ 0 by positivity]
  choose F fF β k h using fun j : Fin N => (P j).exists_mass_controlled_subarcs (γ j) (hChart j) hδ
  let _ : ∀ j, Fintype (F j) := fF
  let J := Σ j : Fin N, F j
  let α (p : J) := β p.1 p.2
  let c (p : J) := k p.1 p.2
  let V (p : J) := torusPathVectorMeasure (α p).initialLift (α p).path (α p).projects
  let W (j : Fin N) := ∑ i : F j, k j i • V ⟨j, i⟩
  let D (j : Fin N) := (P j).toVectorMeasure - W j
  have hD (j : Fin N) : (D j).variation univ ≠ ∞ := by
    have hW : W j ∈ torusEmbeddedArcMeasures basis := by
      apply (torusEmbeddedArcMeasures basis).sum_mem
      intro i _
      exact (torusEmbeddedArcMeasures basis).zsmul_mem (AddSubgroup.subset_closure ⟨β j i, rfl⟩) (k j i)
    have hRect : D j ∈ torusIntegerRectifiableOneMeasures basis :=
      sub_mem (P j).toRectifiableMeasure.property (torusEmbeddedArcMeasures_le_integerRectifiable hW)
    obtain ⟨U, hU⟩ := hRect
    rw [← hU]
    exact measure_ne_top U.toVectorMeasure.variation univ
  have hSumP : (∑ j : Fin N, (P j).toVectorMeasure) + Q.toVectorMeasure = R.toVectorMeasure := by
    exact (congrArg (· + Q.toVectorMeasure) (Fin.sum_univ_eq_sum_range _ _)).trans hSum.symm
  have hMassP : (∑ j : Fin N, (P j).toVectorMeasure.variation.real univ) ≤ R.toVectorMeasure.variation.real univ := by
    rw [Fin.sum_univ_eq_sum_range (fun j => (P j).toVectorMeasure.variation.real univ)]
    exact (le_add_of_nonneg_right measureReal_nonneg).trans_eq hMass
  have hError : R.toVectorMeasure - (∑ p : J, c p • V p) = (∑ j, D j) + Q.toVectorMeasure := by
    rw [Fintype.sum_sigma, ← hSumP, show (∑ j, D j) = (∑ j : Fin N, (P j).toVectorMeasure) - ∑ j, W j from
      Finset.sum_sub_distrib (fun j : Fin N => (P j).toVectorMeasure) W]
    change (∑ j : Fin N, (P j).toVectorMeasure) + Q.toVectorMeasure - (∑ j, W j) = _
    abel
  have hLe : (R.toVectorMeasure - ∑ p : J, c p • V p).variation univ ≤
      (∑ j, (D j).variation univ) + Q.toVectorMeasure.variation univ := by
    rw [hError]
    refine (VectorMeasure.variation_add_le univ).trans ?_
    rw [Measure.add_apply]
    exact add_le_add (by simpa only [Measure.finsetSum_apply] using
      VectorMeasure.variation_finsetSum_le Finset.univ D univ) le_rfl
  have hFin : (∑ j, (D j).variation univ) ≠ ∞ := ENNReal.sum_ne_top.mpr fun j _ => hD j
  have hReal := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hFin, measure_ne_top _ _⟩) hLe
  rw [ENNReal.toReal_add hFin (measure_ne_top _ _), ENNReal.toReal_sum (fun j _ => hD j)] at hReal
  have hErr : (∑ j, (D j).variation.real univ) ≤ ε / 2 := by
    calc
      _ ≤ ∑ _j : Fin N, δ := Finset.sum_le_sum fun j _ => (h j).1.le
      _ = (N : ℝ) * δ := by simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      _ ≤ _ := hBudget
  refine ⟨J, inferInstance, α, c, ?_, ?_⟩
  · exact hReal.trans_lt ((add_lt_add_of_le_of_lt hErr hQ).trans_le (by linarith))
  · rw [Fintype.sum_sigma]
    calc
      _ ≤ ∑ j : Fin N, ((P j).toVectorMeasure.variation.real univ + δ) :=
        Finset.sum_le_sum fun j _ => (h j).2.le
      _ = (∑ j : Fin N, (P j).toVectorMeasure.variation.real univ) + (N : ℝ) * δ := by
        simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      _ < R.toVectorMeasure.variation.real univ + ε := by linarith only [hMassP, hBudget, hε]

end MinMax.FlatTorus
