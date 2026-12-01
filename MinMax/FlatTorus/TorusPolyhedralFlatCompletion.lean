import MinMax.FlatTorus.TorusPolyhedralFlatDistance
import MinMax.FlatTorus.TorusIndicatorCompactness
import MinMax.FlatTorus.TorusIndicatorFourierApproximation
import Mathlib.Topology.UniformSpace.Completion

/-! # Completion of the polyhedral parity classes in the torus flat metric -/

namespace MinMax.FlatTorus

open Filter MeasureTheory Set Topology
open scoped ENNReal

variable {basis : LatticeBasis}

/-- The flat metric on all torus indicator classes is complete. A rapidly
Cauchy sequence admits a Cauchy sequence of oriented `L¹` lifts. -/
theorem completeSpace_torusIndicatorFlatMetric :
    letI := torusIndicatorFlatMetric (basis := basis)
    CompleteSpace (IndicatorFilling.ComplementQuotient (latticeArea basis)) := by
  let _ := torusIndicatorFlatMetric (basis := basis)
  let μ := latticeArea basis
  let K := max 1 (torusFillingPoincareConstant basis)
  have hK : 0 < K := zero_lt_one.trans_le (le_max_left _ _)
  let ρ (n : ℕ) : ℝ := (1 / 2)^n
  apply Metric.complete_of_convergent_controlled_sequences (fun n => ρ n / K) (fun n => by
    exact div_pos (by dsimp [ρ]; positivity) hK)
  intro a ha
  let L (n : ℕ) := {f : IndicatorFilling μ // IndicatorFilling.project μ f = a n}
  have hEx (n : ℕ) : Nonempty (L n) := by
    obtain ⟨f, hf⟩ := Quotient.mk''_surjective (a n)
    exact ⟨f, hf⟩
  have hStep (n : ℕ) (f : L n) : ∃ g : L (n + 1), dist f.val g.val < ρ n := by
    obtain ⟨g⟩ := hEx (n + 1)
    have h := ha n n (n + 1) le_rfl (Nat.le_succ _)
    rw [← f.property, ← g.property] at h
    change torusFillingFlatCost f.val g.val < ρ n / K at h
    have hd : torusFillingDistance f.val g.val < ρ n := by
      apply (torusFillingFlatCost_comparison f.val g.val).2.trans_lt
      rw [mul_comm]
      exact (lt_div_iff₀ hK).mp h
    change min ‖f.val.val - g.val.val‖
      ‖f.val.val - (IndicatorFilling.complement μ g.val).val‖ < ρ n at hd
    rcases min_lt_iff.mp hd with hClose | hClose
    · exact ⟨g, by simpa only [Subtype.dist_eq, dist_eq_norm] using hClose⟩
    · let g' := IndicatorFilling.complement μ g.val
      have hg' : IndicatorFilling.project μ g' = a (n + 1) :=
        ((IndicatorFilling.project_eq_iff μ).mpr (Or.inr rfl)).trans g.property
      exact ⟨⟨g', hg'⟩, by simpa only [g', Subtype.dist_eq, dist_eq_norm] using hClose⟩
  let f : (n : ℕ) → L n := Nat.rec (Classical.choice (hEx 0)) (fun n x => (hStep n x).choose)
  have hCauchy : CauchySeq (fun n => (f n).val) := by
    apply cauchySeq_of_le_geometric (1 / 2) 1 (by norm_num)
    intro n
    simpa only [f, one_mul] using (hStep n (f n)).choose_spec.le
  let _ : CompleteSpace (IndicatorFilling μ) := (isClosed_indicatorDensities μ).completeSpace_coe
  obtain ⟨F, hF⟩ := cauchySeq_tendsto_of_complete hCauchy
  refine ⟨IndicatorFilling.project μ F, ?_⟩
  have hCont : Continuous (IndicatorFilling.project μ) := continuous_quotient_mk'
  have hT := (hCont.tendsto F).comp hF
  have hEq : IndicatorFilling.project μ ∘ (fun n => (f n).val) = a :=
    funext fun n => (f n).property
  rwa [hEq] at hT

/-- Polyhedral parity classes are dense in the complete torus flat metric.
In particular no a priori perimeter bound is needed for membership of
the completion. -/
theorem denseRange_torusPolyhedralParity :
    letI := torusIndicatorFlatMetric (basis := basis)
    DenseRange (torusPolyhedralParity (basis := basis)) := by
  let _ := torusIndicatorFlatMetric (basis := basis)
  apply Metric.denseRange_iff.mpr
  intro a ε hε
  obtain ⟨f, rfl⟩ := Quotient.mk''_surjective a
  obtain ⟨g, hg, hGap⟩ := exists_finitePerimeter_indicator_norm_sub_lt f (half_pos hε)
  obtain ⟨u, hClose, _⟩ := exists_torusPolyhedralParity_flatApproximation g hg (half_pos hε)
  refine ⟨u, (dist_triangle _ (IndicatorFilling.project (latticeArea basis) g) _).trans_lt ?_⟩
  have hFG : dist (IndicatorFilling.project (latticeArea basis) f)
      (IndicatorFilling.project (latticeArea basis) g) < ε / 2 := by
    change torusFillingFlatCost f g < ε / 2
    apply ((torusFillingFlatCost_comparison f g).1.trans (min_le_left _ _)).trans_lt
    rwa [norm_sub_rev]
  change dist (IndicatorFilling.project (latticeArea basis) f) (IndicatorFilling.project (latticeArea basis) g) +
    torusIndicatorFlatDist (IndicatorFilling.project (latticeArea basis) g) (torusPolyhedralParity u) < ε
  linarith only [hFG, hClose]

/-- The complete flat space is the completion of its polyhedral parity
classes with their induced flat metric. -/
noncomputable def torusPolyhedralFlatCompletion (basis : LatticeBasis) :
    letI := torusIndicatorFlatMetric (basis := basis)
    AbstractCompletion (range (torusPolyhedralParity (basis := basis))) := by
  let _ := torusIndicatorFlatMetric (basis := basis)
  refine ⟨IndicatorFilling.ComplementQuotient (latticeArea basis), Subtype.val,
    inferInstance, completeSpace_torusIndicatorFlatMetric, inferInstance,
    isUniformEmbedding_subtype_val.isUniformInducing, ?_⟩
  exact (denseRange_torusPolyhedralParity (basis := basis)).mono (by
    rintro _ ⟨u, rfl⟩
    exact ⟨⟨torusPolyhedralParity u, mem_range_self u⟩, rfl⟩)

/-- The completion of a polyhedral sublevel of the perimeter consists
exactly of the torus classes with that perimeter bound. -/
theorem closure_torusPolyhedralParity_perimeter_le (B : ℝ≥0∞) :
    letI := torusIndicatorFlatMetric (basis := basis)
    closure {c | c ∈ range (torusPolyhedralParity (basis := basis)) ∧ torusIndicatorClassPerimeter c ≤ B} =
      {c | torusIndicatorClassPerimeter c ≤ B} := by
  let _ := torusIndicatorFlatMetric (basis := basis)
  apply Subset.antisymm
  · exact closure_minimal (fun _ h => h.2)
      (lowerSemicontinuous_torusIndicatorClassPerimeter.isClosed_preimage B)
  · intro c hc
    by_cases hB : B = ∞
    · have hSet : {x | x ∈ range (torusPolyhedralParity (basis := basis)) ∧
          torusIndicatorClassPerimeter x ≤ B} = range torusPolyhedralParity := by
        ext x
        simp [hB]
      rw [hSet]
      exact denseRange_torusPolyhedralParity c
    obtain ⟨f, rfl⟩ := Quotient.mk''_surjective c
    change torusIndicatorClassPerimeter (IndicatorFilling.project (latticeArea basis) f) ≤ B at hc
    rw [torusIndicatorClassPerimeter_project] at hc
    apply Metric.mem_closure_iff.mpr
    intro ε hε
    obtain ⟨u, hDist, hPer⟩ := exists_torusPolyhedralParity_flatApproximation f (ne_top_of_le_ne_top hB hc) hε
    exact ⟨torusPolyhedralParity u, ⟨mem_range_self u, hPer.trans hc⟩, hDist⟩

end MinMax.FlatTorus
