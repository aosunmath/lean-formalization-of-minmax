import MinMax.FlatTorus.TorusArcOrientedStepRestriction
import MinMax.FlatTorus.TorusIntegerRectifiableGroup

/-! # Approximation of an integer weight on an oriented embedded arc -/

namespace MinMax.FlatTorus

open Filter Function MeasureTheory Set unitInterval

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
/-- The weighted approximation on the parameter interval gives a finite
integer combination of embedded arc measures with the same variation error. -/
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
  classical
  intro V μ hvI hvD hvU hmI K T hT ε hNear
  let ν := V.variation
  let e := (γ.path.continuous.isClosedEmbedding γ.injective).measurableEmbedding
  let S (k : ℤ) := γ.path '' T k
  have hS (k : ℤ) (hk : k ∈ K) : MeasurableSet (S k) :=
    e.measurableSet_image' (hT k hk).1
  let w (k : ℤ) : Torus basis → Plane := (S k).indicator (fun q => (k : ℝ) • v q)
  let f (q : Torus basis) := ∑ k ∈ K, w k q
  let g (q : Torus basis) := (m q : ℝ) • v q
  have hwI (k : ℤ) (hk : k ∈ K) : Integrable (w k) ν := by
    change Integrable ((S k).indicator ((k : ℝ) • v)) ν
    exact (hvI.smul (k : ℝ)).indicator (hS k hk)
  have hfI : Integrable f ν := integrable_finsetSum K (f := w) hwI
  have hRestr (k : ℤ) (hk : k ∈ K) : ν.withDensityᵥ (w k) = k • V.restrict (S k) := by
    calc
      _ = (ν.restrict (S k)).withDensityᵥ ((k : ℝ) • v) := by
        apply VectorMeasure.ext
        intro B hB
        rw [withDensityᵥ_apply (hwI k hk) hB, withDensityᵥ_apply (hvI.smul (k : ℝ)).restrict hB]
        rw [show w k = (S k).indicator ((k : ℝ) • v) from rfl, setIntegral_indicator (hS k hk),
          Measure.restrict_restrict hB, inter_comm]
      _ = (k : ℝ) • (ν.restrict (S k)).withDensityᵥ v := withDensityᵥ_smul v (k : ℝ)
      _ = (k : ℝ) • V.restrict (S k) := congrArg ((k : ℝ) • ·)
        ((restrict_withDensityVector hvI (hS k hk)).symm.trans (congrArg (·.restrict (S k)) hvD))
      _ = _ := by
        apply VectorMeasure.ext
        intro B _
        change (k : ℝ) • (V.restrict (S k)) B = k • (V.restrict (S k)) B
        exact Int.cast_smul_eq_zsmul ℝ k _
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
  refine ⟨ν.withDensityᵥ f, ?_, ?_⟩
  · rw [hSum]
    apply (torusEmbeddedArcMeasures basis).sum_mem
    intro k hk
    rw [hRestr k hk]
    apply (torusEmbeddedArcMeasures basis).zsmul_mem
    obtain ⟨s, α, hα⟩ := γ.exists_step_restriction_eq_sum_subarcs (hT k hk).1 (hT k hk).2
    change V.restrict (S k) = _ at hα
    rw [hα]
    exact (torusEmbeddedArcMeasures basis).sum_mem fun p _ => AddSubgroup.subset_closure ⟨α p, rfl⟩
  · have hI : Integrable (g - f) ν := hmI.sub hfI
    have hMap : μ.map γ.path = ν := γ.map_torusArcParameterVariation
    change (ν.withDensityᵥ g - ν.withDensityᵥ f).variation.real univ < ε
    rw [← withDensityᵥ_sub hmI hfI, Measure.variation_withDensityᵥ hI, measureReal_def,
      withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
      ← integral_norm_eq_lintegral_enorm hI.aestronglyMeasurable,
      ← hMap, e.integral_map]
    refine (integral_congr_ae (Eventually.of_forall fun t => ?_)).trans_lt hNear
    have hTerm (k : ℤ) : w k (γ.path t) =
        ((k : ℝ) * (T k).indicator 1 t) • v (γ.path t) := by
      have hMem : γ.path t ∈ S k ↔ t ∈ T k :=
        ⟨fun ⟨u, hu, he⟩ => γ.injective he ▸ hu, fun ht => ⟨t, ht, rfl⟩⟩
      by_cases ht : t ∈ T k
      · simp [w, ht, hMem.mpr ht]
      · have hNot : γ.path t ∉ S k := fun h => ht (hMem.mp h)
        simp [w, ht, hNot]
    change ‖(m (γ.path t) : ℝ) • v (γ.path t) - ∑ k ∈ K, w k (γ.path t)‖ = _
    rw [Finset.sum_congr rfl (fun k _ => hTerm k), ← Finset.sum_smul, ← sub_smul,
      norm_smul, hvU, mul_one, Real.norm_eq_abs]

end MinMax.FlatTorus
