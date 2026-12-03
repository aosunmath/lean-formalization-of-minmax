import MinMax.FlatTorus.TorusArcOrientedStepRestriction
import MinMax.FlatTorus.TorusIntegerRectifiableRestrictions
import MinMax.VolumeSpectrum.UnitIntervalIntegerApproximation

/-! # Approximation of an integer weight on an oriented embedded arc -/

namespace MinMax.FlatTorus

open Filter Function MeasureTheory Set unitInterval
open scoped ENNReal

variable {basis : LatticeBasis}

/-- Finite integer combinations of oriented embedded arc measures. -/
noncomputable def torusEmbeddedArcMeasures (basis : LatticeBasis) :
    AddSubgroup (VectorMeasure (Torus basis) Plane) :=
  AddSubgroup.closure (range fun γ : EmbeddedTorusArc basis =>
    torusPathVectorMeasure γ.initialLift γ.path γ.projects)

theorem torusEmbeddedArcMeasures_le_integerRectifiable :
    torusEmbeddedArcMeasures basis ≤ torusIntegerRectifiableOneMeasures basis := by
  apply (AddSubgroup.closure_le _).mpr
  rintro _ ⟨γ, rfl⟩
  let W : torusArcGeneratedOneChains basis :=
    ⟨torusPathVectorMeasure γ.initialLift γ.path γ.projects,
      .arc γ.initialLift γ.projects γ.lipschitz γ.injective.injOn (subset_univ _)⟩
  obtain ⟨R, hR, _⟩ := TorusIntegerRectifiableOne.exists_of_embeddedArc γ W rfl
  exact ⟨R, hR⟩

set_option maxHeartbeats 4000000 in
/-- The error of a finite integer weight on the parameter interval is
unchanged when measured as the variation of the corresponding oriented arc difference. -/
theorem embeddedArcMeasure_variation_sub_weighted_restrictions_lt
    (γ : EmbeddedTorusArc basis) {m : Torus basis → ℤ} {v : Torus basis → Plane} :
    let V := torusPathVectorMeasure γ.initialLift γ.path γ.projects
    let μ := torusArcParameterVariation γ.initialLift γ.path γ.projects
    Integrable v V.variation → V.variation.withDensityᵥ v = V → (∀ q, ‖v q‖ = 1) →
    Integrable (fun q => (m q : ℝ) • v q) V.variation →
    ∀ {J : Type*} {K : Finset J} {T : J → Set I} {c : J → ℤ}, (∀ k ∈ K, MeasurableSet (T k)) →
    ∀ {ε : ℝ}, (∫ t, |(m (γ.path t) : ℝ) - ∑ k ∈ K, (c k : ℝ) * (T k).indicator 1 t| ∂μ) < ε →
    ((V.variation.withDensityᵥ fun q => (m q : ℝ) • v q) -
      ∑ k ∈ K, c k • V.restrict (γ.path '' T k)).variation.real univ < ε := by
  classical
  intro V μ hvI hvD hvU hmI J K T c hT ε hNear
  let ν := V.variation
  let e := (γ.path.continuous.isClosedEmbedding γ.injective).measurableEmbedding
  let S (k : J) := γ.path '' T k
  have hS (k : J) (hk : k ∈ K) : MeasurableSet (S k) :=
    e.measurableSet_image' (hT k hk)
  let w (k : J) : Torus basis → Plane := (S k).indicator (fun q => (c k : ℝ) • v q)
  let f (q : Torus basis) := ∑ k ∈ K, w k q
  let g (q : Torus basis) := (m q : ℝ) • v q
  have hwI (k : J) (hk : k ∈ K) : Integrable (w k) ν := by
    change Integrable ((S k).indicator ((c k : ℝ) • v)) ν
    exact (hvI.smul (c k : ℝ)).indicator (hS k hk)
  have hfI : Integrable f ν := integrable_finsetSum K (f := w) hwI
  have hRestr (k : J) (hk : k ∈ K) : ν.withDensityᵥ (w k) = c k • V.restrict (S k) := by
    calc
      _ = (ν.restrict (S k)).withDensityᵥ ((c k : ℝ) • v) := by
        apply VectorMeasure.ext
        intro B hB
        rw [withDensityᵥ_apply (hwI k hk) hB, withDensityᵥ_apply (hvI.smul (c k : ℝ)).restrict hB]
        rw [show w k = (S k).indicator ((c k : ℝ) • v) from rfl, setIntegral_indicator (hS k hk),
          Measure.restrict_restrict hB, inter_comm]
      _ = (c k : ℝ) • (ν.restrict (S k)).withDensityᵥ v := withDensityᵥ_smul v (c k : ℝ)
      _ = (c k : ℝ) • V.restrict (S k) := congrArg ((c k : ℝ) • ·)
        ((restrict_withDensityVector hvI (hS k hk)).symm.trans (congrArg (·.restrict (S k)) hvD))
      _ = _ := by
        apply VectorMeasure.ext
        intro B _
        change (c k : ℝ) • (V.restrict (S k)) B = c k • (V.restrict (S k)) B
        exact Int.cast_smul_eq_zsmul ℝ (c k) _
  have hSum : ν.withDensityᵥ f = ∑ k ∈ K, ν.withDensityᵥ (w k) := by
    apply VectorMeasure.ext
    intro B hB
    rw [withDensityᵥ_apply hfI hB]
    let eval : VectorMeasure (Torus basis) Plane →+ Plane :=
      { toFun := fun U => U B
        map_zero' := rfl
        map_add' := fun _ _ => rfl }
    have hEval := map_sum eval (fun k => ν.withDensityᵥ (w k)) K
    change (∑ k ∈ K, ν.withDensityᵥ (w k)) B = ∑ k ∈ K, ν.withDensityᵥ (w k) B at hEval
    rw [hEval]
    calc
      _ = ∑ k ∈ K, ∫ q in B, w k q ∂ν := integral_finsetSum K fun k hk => (hwI k hk).restrict
      _ = _ := Finset.sum_congr rfl fun k hk => (withDensityᵥ_apply (hwI k hk) hB).symm
  have hWeights : ν.withDensityᵥ f = ∑ k ∈ K, c k • V.restrict (S k) :=
    hSum.trans (Finset.sum_congr rfl hRestr)
  have hI : Integrable (g - f) ν := hmI.sub hfI
  have hMap : μ.map γ.path = ν := γ.map_torusArcParameterVariation
  change (ν.withDensityᵥ g - ∑ k ∈ K, c k • V.restrict (S k)).variation.real univ < ε
  rw [← hWeights, ← withDensityᵥ_sub hmI hfI, Measure.variation_withDensityᵥ hI, measureReal_def,
    withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    ← integral_norm_eq_lintegral_enorm hI.aestronglyMeasurable,
    ← hMap, e.integral_map]
  refine (integral_congr_ae (Eventually.of_forall fun t => ?_)).trans_lt hNear
  have hTerm (k : J) : w k (γ.path t) =
      ((c k : ℝ) * (T k).indicator 1 t) • v (γ.path t) := by
    have hMem : γ.path t ∈ S k ↔ t ∈ T k :=
      ⟨fun ⟨u, hu, he⟩ => γ.injective he ▸ hu, fun ht => ⟨t, ht, rfl⟩⟩
    by_cases ht : t ∈ T k
    · simp [w, ht, hMem.mpr ht]
    · have hNot : γ.path t ∉ S k := fun h => ht (hMem.mp h)
      simp [w, ht, hNot]
  change ‖(m (γ.path t) : ℝ) • v (γ.path t) - ∑ k ∈ K, w k (γ.path t)‖ = _
  rw [Finset.sum_congr rfl (fun k _ => hTerm k), ← Finset.sum_smul, ← sub_smul,
    norm_smul, hvU, mul_one, Real.norm_eq_abs]

/-- A finite integer weight on a measurable interval step set is represented
by embedded subarcs with the same variation approximation error. -/
theorem exists_embeddedArcMeasure_variation_sub_lt
    (γ : EmbeddedTorusArc basis) {m : Torus basis → ℤ} {v : Torus basis → Plane} :
    let V := torusPathVectorMeasure γ.initialLift γ.path γ.projects
    let μ := torusArcParameterVariation γ.initialLift γ.path γ.projects
    Integrable v V.variation → V.variation.withDensityᵥ v = V → (∀ q, ‖v q‖ = 1) →
    Integrable (fun q => (m q : ℝ) • v q) V.variation →
    ∀ {K : Finset ℤ} {T : ℤ → Set I}, (∀ k ∈ K, MeasurableSet (T k) ∧ IsIntervalStepSet (T k)) →
    ∀ {ε : ℝ}, (∫ t, |(m (γ.path t) : ℝ) - ∑ k ∈ K, (k : ℝ) * (T k).indicator 1 t| ∂μ) < ε →
    ∃ U ∈ torusEmbeddedArcMeasures basis,
      ((V.variation.withDensityᵥ fun q => (m q : ℝ) • v q) - U).variation.real univ < ε := by
  intro V μ hvI hvD hvU hmI K T hT ε hNear
  refine ⟨∑ k ∈ K, k • V.restrict (γ.path '' T k), ?_,
    embeddedArcMeasure_variation_sub_weighted_restrictions_lt γ hvI hvD hvU hmI
      (fun k hk => (hT k hk).1) hNear⟩
  apply (torusEmbeddedArcMeasures basis).sum_mem
  intro k hk
  apply (torusEmbeddedArcMeasures basis).zsmul_mem
  obtain ⟨s, α, hα⟩ := γ.exists_step_restriction_eq_sum_subarcs (hT k hk).1 (hT k hk).2
  change V.restrict (γ.path '' T k) = _ at hα
  rw [hα]
  exact (torusEmbeddedArcMeasures basis).sum_mem fun p _ => AddSubgroup.subset_closure ⟨α p, rfl⟩

/-- A rectifiable measure carried by one arc is approximated in variation
by finite integer combinations of subarc measures. -/
theorem TorusIntegerRectifiableOne.exists_embeddedArcMeasure_variation_approximation_of_subset
    (R : TorusIntegerRectifiableOne basis) (γ : EmbeddedTorusArc basis)
    (hR : R.carrier ⊆ range γ.path) {ε : ℝ} (hε : 0 < ε) :
    ∃ U ∈ torusEmbeddedArcMeasures basis, (R.toVectorMeasure - U).variation.real univ < ε := by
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
  have hInt' : Integrable (fun t => (m (γ.path t) : ℝ)) μ :=
    (γ.path.continuous.isClosedEmbedding γ.injective).measurableEmbedding.integrable_map_iff.mp
      (γ.map_torusArcParameterVariation.symm ▸ hInt)
  obtain ⟨K, T, hT, hStep, hNear⟩ := exists_unitInterval_step_integral_abs_sub_lt μ (m ∘ γ.path)
    (hm.comp γ.path.continuous.measurable) hInt' hε
  obtain ⟨U, hU, hMass⟩ := exists_embeddedArcMeasure_variation_sub_lt γ hvI hvD hvU hmI
    (fun k _ => ⟨hT k, hStep k⟩) hNear
  refine ⟨U, hU, ?_⟩
  rwa [hmD] at hMass

set_option maxHeartbeats 1000000 in
/-- Every integer rectifiable torus measure can be approximated in variation
by a finite integer combination of embedded arc measures. -/
theorem TorusIntegerRectifiableOne.exists_embeddedArcMeasure_variation_approximation
    (R : TorusIntegerRectifiableOne basis) {ε : ℝ} (hε : 0 < ε) :
    ∃ U ∈ torusEmbeddedArcMeasures basis, (R.toVectorMeasure - U).variation.real univ < ε := by
  obtain ⟨N, γ, P, Q, hChart, hQ, hSum⟩ := R.exists_finite_arcChart_decomposition (half_pos hε)
  let δ : ℝ := ε / (2 * ((N : ℝ) + 1))
  have hδ : 0 < δ := by dsimp only [δ]; positivity
  choose V hV hNear using fun j => (P j).exists_embeddedArcMeasure_variation_approximation_of_subset
    (γ j) (hChart j) hδ
  let W := ∑ j ∈ Finset.range N, V j
  let D (j : ℕ) := (P j).toVectorMeasure - V j
  have hFinite (j : ℕ) : (D j).variation univ ≠ ∞ := by
    have hD : D j ∈ torusIntegerRectifiableOneMeasures basis :=
      sub_mem ((P j).toRectifiableMeasure.property) (torusEmbeddedArcMeasures_le_integerRectifiable (hV j))
    obtain ⟨U, hU⟩ := hD
    rw [← hU]
    exact measure_ne_top U.toVectorMeasure.variation univ
  have hEq : R.toVectorMeasure - W = (∑ j ∈ Finset.range N, D j) + Q.toVectorMeasure := by
    rw [hSum, show (∑ j ∈ Finset.range N, D j) =
      (∑ j ∈ Finset.range N, (P j).toVectorMeasure) - W from
        Finset.sum_sub_distrib (fun j => (P j).toVectorMeasure) V]
    abel
  have hLe : (R.toVectorMeasure - W).variation univ ≤
      (∑ j ∈ Finset.range N, (D j).variation univ) + Q.toVectorMeasure.variation univ := by
    rw [hEq]
    refine (VectorMeasure.variation_add_le univ).trans ?_
    rw [Measure.add_apply]
    exact add_le_add (by simpa only [Measure.finsetSum_apply] using
      VectorMeasure.variation_finsetSum_le (Finset.range N) D univ) le_rfl
  have hSumFin : (∑ j ∈ Finset.range N, (D j).variation univ) ≠ ∞ :=
    ENNReal.sum_ne_top.mpr fun j _ => hFinite j
  have hQFin := measure_ne_top Q.toVectorMeasure.variation univ
  have hReal := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hSumFin, hQFin⟩) hLe
  rw [ENNReal.toReal_add hSumFin hQFin, ENNReal.toReal_sum (fun j _ => hFinite j)] at hReal
  have hErr : (∑ j ∈ Finset.range N, (D j).variation.real univ) ≤ ε / 2 := by
    calc
      _ ≤ ∑ _j ∈ Finset.range N, δ := Finset.sum_le_sum fun j _ => (hNear j).le
      _ = (N : ℝ) * δ := by simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      _ ≤ ((N : ℝ) + 1) * δ := mul_le_mul_of_nonneg_right (by linarith) hδ.le
      _ = ε / 2 := by
        dsimp only [δ]
        have hPos : (N : ℝ) + 1 ≠ 0 := by positivity
        field_simp [hPos]
  exact ⟨W, (torusEmbeddedArcMeasures basis).sum_mem fun j _ => hV j,
    (show (R.toVectorMeasure - W).variation.real univ ≤
      (∑ j ∈ Finset.range N, (D j).variation.real univ) + Q.toVectorMeasure.variation.real univ from hReal).trans_lt
      (by linarith only [hErr, hQ])⟩

end MinMax.FlatTorus
