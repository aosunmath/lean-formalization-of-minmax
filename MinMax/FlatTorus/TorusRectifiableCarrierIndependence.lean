import MinMax.FlatTorus.TorusArcOverlapChartIndependence
import MinMax.FlatTorus.TorusRectifiableCarrierChains

/-! # Independence of the countable chart partition of a rectifiable carrier -/

namespace MinMax.FlatTorus

open Function MeasureTheory Set unitInterval
open scoped ENNReal

variable {basis : LatticeBasis}

attribute [local instance] torusAmbientPolyhedralFlatGroup

/-- The completed mod-two representative of a finite-length carrier is
independent of the choice of its embedded arcs and measurable partition. -/
theorem HasTorusRectifiableCarrierClass.unique
    {S : Set (Torus basis)} (hLength : (μH[1] : Measure (Torus basis)) S < ∞)
    {z w : TorusAmbientFlatChains basis}
    (hZ : HasTorusRectifiableCarrierClass S z) (hW : HasTorusRectifiableCarrierClass S w) : z = w := by
  classical
  let μ := (μH[1] : Measure (Torus basis))
  obtain ⟨γ, P, u, hPm, hPd, hPs, hPcov, hu, hSumU⟩ := hZ
  obtain ⟨η, R, v, hRm, hRd, hRs, hRcov, hv, hSumV⟩ := hW
  let B (i j : ℕ) := P i ∩ R j
  have hBm (i j : ℕ) : MeasurableSet (B i j) := (hPm i).inter (hRm j)
  have hBγ (i j : ℕ) : B i j ⊆ range (γ i).path := inter_subset_left.trans ((hPs i).trans inter_subset_right)
  have hBη (i j : ℕ) : B i j ⊆ range (η j).path := inter_subset_right.trans ((hRs j).trans inter_subset_right)
  choose W hWγ _ using fun i j => existsUnique_torusMeasurableArcRestriction (γ i).initialLift (γ i).path
    (γ i).projects (γ i).lipschitz (γ i).injective ((hBm i j).preimage (γ i).path.continuous.measurable)
  have hWη (i j : ℕ) : HasTorusMeasurableArcRestriction (η j).initialLift (η j).path (η j).projects
      ((η j).path ⁻¹' B i j) (W i j) := by
    obtain ⟨a, ha, _⟩ := existsUnique_torusMeasurableArcRestriction (η j).initialLift (η j).path
      (η j).projects (η j).lipschitz (η j).injective ((hBm i j).preimage (η j).path.continuous.measurable)
    have h := (hWγ i j).eq_of_common_trace_subset (γ i).lipschitz (η j).lipschitz
      (γ i).injective (η j).injective (hBm i j) (hBγ i j) (hBη i j) ha
    rwa [h]
  have hRow (i : ℕ) : HasSum (W i) (u i) := by
    apply (γ i).hasSum_of_carrier_partition (hPm i) ((hPs i).trans inter_subset_right) (B i)
      (hBm i) (fun _ _ hne => (hRd hne).mono inter_subset_right inter_subset_right)
      (fun _ => inter_subset_left) ?_ (W i) (hWγ i) (hu i)
    apply measure_mono_null _ hRcov
    intro p hp
    refine ⟨(hPs i hp.1).1, ?_⟩
    intro h
    obtain ⟨j, hj⟩ := mem_iUnion.mp h
    exact hp.2 (mem_iUnion.mpr ⟨j, hp.1, hj⟩)
  have hCol (j : ℕ) : HasSum (fun i => W i j) (v j) := by
    apply (η j).hasSum_of_carrier_partition (hRm j) ((hRs j).trans inter_subset_right) (fun i => B i j)
      (fun i => hBm i j) (fun _ _ hne => (hPd hne).mono inter_subset_left inter_subset_left)
      (fun _ => inter_subset_right) ?_ (fun i => W i j) (fun i => hWη i j) (hv j)
    apply measure_mono_null _ hPcov
    intro p hp
    refine ⟨(hRs j hp.1).1, ?_⟩
    intro h
    obtain ⟨i, hi⟩ := mem_iUnion.mp h
    exact hp.2 (mem_iUnion.mpr ⟨i, hi, hp.1⟩)
  have hDis : Pairwise (Disjoint on fun k : ℕ × ℕ => B k.1 k.2) := by
    intro p q hpq
    by_cases h : p.1 = q.1
    · have hne : p.2 ≠ q.2 := fun e => hpq (Prod.ext h e)
      exact (hRd hne).mono inter_subset_right inter_subset_right
    · exact (hPd h).mono inter_subset_left inter_subset_left
  have hLen : Summable (fun k : ℕ × ℕ => μ.real (B k.1 k.2)) := by
    apply ENNReal.summable_toReal
    rw [← measure_iUnion hDis (fun k => hBm k.1 k.2)]
    have hSub : (⋃ k : ℕ × ℕ, B k.1 k.2) ⊆ S :=
      iUnion_subset (fun k => inter_subset_left.trans ((hPs k.1).trans inter_subset_left))
    exact ((measure_mono hSub).trans_lt hLength).ne
  have hNorm (k : ℕ × ℕ) : ‖W k.1 k.2‖ ≤ μ.real (B k.1 k.2) := by
    have h := (hWγ k.1 k.2).hasTorusAmbientMassBound (γ k.1).lipschitz (γ k.1).injective
    rw [measureReal_def, torusArcParameterVariation_preimage_eq_hausdorff (γ k.1).initialLift (γ k.1).path
      (γ k.1).projects (γ k.1).lipschitz (γ k.1).injective (hBm k.1 k.2) (hBγ k.1 k.2)] at h
    exact norm_le_of_hasTorusAmbientMassBound _ h
  have hSumW : Summable (Function.uncurry W) :=
    (hLen.of_nonneg_of_le (fun _ => norm_nonneg _) hNorm).of_norm
  calc
    z = ∑' i, u i := hSumU.tsum_eq.symm
    _ = ∑' i, ∑' j, W i j := tsum_congr (fun i => (hRow i).tsum_eq.symm)
    _ = ∑' j, ∑' i, W i j := hSumW.tsum_comm.symm
    _ = ∑' j, v j := tsum_congr (fun j => (hCol j).tsum_eq)
    _ = w := hSumV.tsum_eq

/-- The finite-length rectifiable carrier therefore has a unique completed
mod-two representative. -/
theorem TorusArcRectifiableCarrier.existsUnique_hasTorusRectifiableCarrierClass
    {S : Set (Torus basis)} (hS : MeasurableSet S) (hLength : (μH[1] : Measure (Torus basis)) S < ∞)
    (hRect : TorusArcRectifiableCarrier S) : ∃! z : TorusAmbientFlatChains basis, HasTorusRectifiableCarrierClass S z := by
  obtain ⟨z, hz, _⟩ := hRect.exists_hasTorusRectifiableCarrierClass hS hLength
  exact ⟨z, hz, fun _ hy => hy.unique hLength hz⟩

end MinMax.FlatTorus
