import MinMax.FlatTorus.TorusParityFlatComparison
import MinMax.FlatTorus.TorusVectorMeasureCompactness

/-!
# Boundary limits in the torus density flat topology

Choose the lifts that converge in `L¹` from a convergent sequence of
unoriented fillings. Compactness and distributional testing identify
the limiting boundary measure and its lower mass bound.
-/

namespace MinMax.FlatTorus

open Filter Function MeasureTheory Metric Set Topology

variable {basis : LatticeBasis}

/-- A sequence converging in the complement quotient admits oriented
choices that converge in the indicator `L¹` norm. -/
theorem exists_tendsto_indicatorLifts_of_tendsto_class (f : ℕ → IndicatorFilling (latticeArea basis))
    (a : IndicatorFilling (latticeArea basis))
    (h : Tendsto (fun n => IndicatorFilling.project (latticeArea basis) (f n)) atTop
      (𝓝 (IndicatorFilling.project (latticeArea basis) a))) :
    ∃ F : ℕ → IndicatorFilling (latticeArea basis),
      (∀ n, F n = f n ∨ F n = IndicatorFilling.complement (latticeArea basis) (f n)) ∧ Tendsto F atTop (𝓝 a) := by
  let μ := latticeArea basis
  let comp := IndicatorFilling.complement μ
  let F (n : ℕ) := if dist (f n) a ≤ dist (f n) (comp a) then f n else comp (f n)
  have hChoice (n : ℕ) : F n = f n ∨ F n = comp (f n) := by
    by_cases he : dist (f n) a ≤ dist (f n) (comp a)
    · exact Or.inl (ite_eq_left he)
    · exact Or.inr (ite_eq_right he)
  have hDist (n : ℕ) : dist (F n) a = torusFillingDistance (f n) a := by
    have hEq (g h : IndicatorFilling (latticeArea basis)) : dist g h = ‖g.val - h.val‖ := by
      rw [Subtype.dist_eq, dist_eq_norm]
    have he : torusFillingDistance (f n) a = min (dist (f n) a) (dist (f n) (comp a)) := by
      simp only [torusFillingDistance, hEq, comp, μ]
    rw [he]
    by_cases hLe : dist (f n) a ≤ dist (f n) (comp a)
    · rw [show F n = f n from ite_eq_left hLe, min_eq_left hLe]
    · rw [show F n = comp (f n) from ite_eq_right hLe, min_eq_right (le_of_not_ge hLe)]
      have hv := (IndicatorFilling.isometry_complement μ).dist_eq (f n) (comp a)
      simpa only [comp, IndicatorFilling.complement_complement] using hv
  refine ⟨F, hChoice, ?_⟩
  have h' := tendsto_indicatorClass_iff_fillingDistance.mp h
  apply tendsto_iff_dist_tendsto_zero.mpr
  simpa only [hDist] using h'

/-- A flat limit of unoriented fillings with convergent boundary
masses has a finite boundary whose mass is at most the limiting mass. -/
theorem exists_indicatorBoundary_of_flatCost_limit
    (f : ℕ → IndicatorFilling (latticeArea basis)) (a : IndicatorFilling (latticeArea basis))
    (W : ℕ → VectorMeasure (Torus basis) Plane) [∀ n, IsFiniteMeasure (W n).variation]
    (hW : ∀ n (ω : SmoothTorusOneForm basis), areaDensityBoundary ω.val ω.property (f n).val =
      vectorMeasureOneFormEval (W n) ω.val)
    (hFlat : Tendsto (fun n => torusFillingFlatCost (f n) a) atTop (𝓝 0))
    {M : ℝ} (hMass : Tendsto (fun n => (W n).variation.real univ) atTop (𝓝 M)) :
    ∃ V : VectorMeasure (Torus basis) Plane, IsFiniteMeasure V.variation ∧ V.variation.real univ ≤ M ∧
      ∀ ω : SmoothTorusOneForm basis, areaDensityBoundary ω.val ω.property a.val = vectorMeasureOneFormEval V ω.val := by
  obtain ⟨F, hFchoice, hF⟩ := exists_tendsto_indicatorLifts_of_tendsto_class f a
    (tendsto_indicatorClass_iff_flatCost.mpr hFlat)
  have hChoice (n : ℕ) : ∃ U : VectorMeasure (Torus basis) Plane, IsFiniteMeasure U.variation ∧
      U.variation.real univ = (W n).variation.real univ ∧
      ∀ ω : SmoothTorusOneForm basis, areaDensityBoundary ω.val ω.property (F n).val =
        vectorMeasureOneFormEval U ω.val := by
    rcases hFchoice n with h | h
    · refine ⟨W n, inferInstance, rfl, fun ω => ?_⟩
      rw [h, hW n ω]
    · refine ⟨-W n, by rw [VectorMeasure.variation_neg]; infer_instance, ?_, fun ω => ?_⟩
      · rw [VectorMeasure.variation_neg]
      · rw [h, areaDensityBoundary_complement, vectorMeasureOneFormEval_neg, hW n ω]
  choose U hUfin hUMass hU using hChoice
  let _ := hUfin
  obtain ⟨C, hC⟩ := (isBounded_range_of_tendsto _ hMass).bddAbove
  have hBound (n : ℕ) : (U n).variation.real univ ≤ C := by
    rw [hUMass n]
    exact hC (mem_range_self n)
  obtain ⟨V, k, hV, hk, -, hWeak⟩ := exists_subseq_torusVectorMeasure_weak U hBound
  let _ := hV
  have hBd (ω : SmoothTorusOneForm basis) :
      areaDensityBoundary ω.val ω.property a.val = vectorMeasureOneFormEval V ω.val := by
    have hEval : Tendsto (fun n => areaDensityBoundary ω.val ω.property (F (k n)).val) atTop
        (𝓝 (areaDensityBoundary ω.val ω.property a.val)) :=
      (((areaDensityBoundary ω.val ω.property).continuous.comp continuous_subtype_val).tendsto a).comp
        (hF.comp hk.tendsto_atTop)
    simp only [hU] at hEval
    exact tendsto_nhds_unique hEval (hWeak ω.val)
  have hLimitMass : Tendsto (fun n => (U (k n)).variation.real univ) atTop (𝓝 M) := by
    simp only [hUMass]
    exact hMass.comp hk.tendsto_atTop
  have hMV := torusVectorMeasure_variation_le_of_weak_convergence (fun n => U (k n)) V
    (fun _ => le_rfl) hLimitMass (fun ω _ => hWeak ω)
  exact ⟨V, hV, hMV, hBd⟩

end MinMax.FlatTorus
