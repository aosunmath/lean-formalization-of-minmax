import MinMax.FlatTorus.TorusOrientedPolyhedralNormalForm
import MinMax.FlatTorus.TorusPathConcatenation

/-! # Realization of polygonal cycles by Lipschitz paths -/

namespace MinMax.FlatTorus

open Filter MeasureTheory Set Topology unitInterval
open scoped ENNReal NNReal

variable {basis : LatticeBasis}

private theorem liftTorusPath_segment_one (a b : Plane) :
    liftTorusPath basis a (torusSegmentPath basis a b) rfl 1 = b := by
  have h := torusPathVectorMeasure_univ a (torusSegmentPath basis a b) rfl (lipschitzWith_torusSegmentPath a b)
  change torusSegmentVectorMeasure basis a b univ = _ at h
  rw [torusSegmentVectorMeasure_univ] at h
  exact sub_left_injective h.symm

private theorem eVariationOn_torusSegmentPath (a b : Plane) :
    eVariationOn (torusSegmentPath basis a b) univ = ENNReal.ofReal (dist a b) := by
  let γ := torusSegmentPath basis a b
  let F := liftTorusPath basis a γ rfl
  change eVariationOn γ univ = _
  rw [← eVariationOn_liftTorusPath basis a γ rfl]
  have hLip := lipschitzWith_liftTorusPath basis a γ rfl (lipschitzWith_torusSegmentPath a b)
  apply le_antisymm
  · rw [← eVariationOn_pathExtension, dist_comm, dist_eq_norm, ofReal_norm]
    change eVariationOn (pathExtension F) (Icc 0 1) ≤ (‖b - a‖₊ : ℝ≥0∞)
    simpa only [sub_zero, ENNReal.ofReal_one, mul_one] using
      eVariationOn_Icc_le_of_lipschitz (lipschitzWith_pathExtension hLip) (0 : ℝ) 1
  · have h := eVariationOn.edist_le F (mem_univ (0 : I)) (mem_univ (1 : I))
    change edist (F 0) (F 1) ≤ eVariationOn F univ at h
    rw [show F 0 = a from liftTorusPath_zero basis a γ rfl,
      show F 1 = b from liftTorusPath_segment_one a b, edist_dist] at h
    exact h

private theorem exists_segment_prefix (v : ℕ → Plane) (n : ℕ) :
    ∃ (γ : Path (v 0 : Torus basis) (v n : Torus basis)) (K : ℝ≥0),
      LipschitzWith K γ ∧ liftTorusPath basis (v 0) γ rfl 1 = v n ∧
      torusPathVectorMeasure (v 0) γ rfl =
        ∑ i ∈ Finset.range n, torusSegmentVectorMeasure basis (v i) (v (i + 1)) ∧
      eVariationOn γ univ = ENNReal.ofReal (∑ i ∈ Finset.range n, dist (v i) (v (i + 1))) := by
  induction n with
  | zero =>
    let γ := torusSegmentPath basis (v 0) (v 0)
    refine ⟨γ, _, lipschitzWith_torusSegmentPath _ _, liftTorusPath_segment_one _ _, ?_, ?_⟩
    · change torusSegmentVectorMeasure basis (v 0) (v 0) = _
      simp only [torusSegmentVectorMeasure_self, Finset.range_zero, Finset.sum_empty]
    · rw [show eVariationOn γ univ = ENNReal.ofReal (dist (v 0) (v 0)) from eVariationOn_torusSegmentPath _ _]
      simp
  | succ n ih =>
    obtain ⟨γ, K, hγ, hLift, hMeasure, hLen⟩ := ih
    let δ := torusSegmentPath basis (v n) (v (n + 1))
    have hδ := lipschitzWith_torusSegmentPath (basis := basis) (v n) (v (n + 1))
    have hLast (x : Plane) (hx : (x : Torus basis) = (v n : Torus basis)) (h : x = v n) :
        liftTorusPath basis x δ hx 1 = v (n + 1) ∧
          torusPathVectorMeasure x δ hx = torusSegmentVectorMeasure basis (v n) (v (n + 1)) := by
      subst x
      exact ⟨liftTorusPath_segment_one _ _, rfl⟩
    have hδLift := hLast _ (coe_liftTorusPath_one basis (v 0) γ rfl) hLift
    refine ⟨γ.trans δ, _, lipschitzWith_path_trans γ δ hγ hδ, ?_, ?_, ?_⟩
    · rw [liftTorusPath_trans_one]
      exact hδLift.1
    · rw [torusPathVectorMeasure_trans (v 0) γ δ rfl hγ hδ, hMeasure, hδLift.2, Finset.sum_range_succ]
    · rw [eVariationOn_path_trans, hLen, show eVariationOn δ univ = _ from eVariationOn_torusSegmentPath _ _,
        Finset.sum_range_succ, ENNReal.ofReal_add (Finset.sum_nonneg fun _ _ => dist_nonneg) dist_nonneg]

/-- A polygonal loop has a projected Lipschitz parametrization with
exactly the original measure and length. -/
theorem TorusPolygonalLoop.exists_lipschitz_realization (P : TorusPolygonalLoop basis) :
    ∃ (γ : Path (P.vertex 0 : Torus basis) (P.vertex 0 : Torus basis)) (K : ℝ≥0),
      LipschitzWith K γ ∧ torusPathVectorMeasure (P.vertex 0) γ rfl = P.vectorMeasure ∧
      eVariationOn γ univ = ENNReal.ofReal P.length := by
  obtain ⟨γ, K, hγ, _, hMeasure, hLen⟩ := exists_segment_prefix (basis := basis) P.vertex P.edges
  refine ⟨γ.cast rfl P.closed_projection.symm, K, hγ, ?_, hLen⟩
  exact (torusPathVectorMeasure_cast (P.vertex 0) γ rfl rfl P.closed_projection.symm).trans hMeasure

/-- An oriented polyhedral torus cycle admits a mass-additive countable
decomposition into simple Lipschitz loops. -/
theorem exists_simpleLoopFamily_of_polyhedral_cycle (U : torusPolyhedralOneChains basis)
    (hEnd : torusPolyhedralEndpoint basis U = 0) :
    ∃ D : SupportedLoopFamily (univ : Set (Torus basis)), D.Represents U.val ∧
      D.totalLength = U.val.variation.real univ := by
  obtain ⟨J, instJ, P, hRep, hMass⟩ := exists_polyhedral_cycle_polygonalLoops U hEnd
  let _ := instJ
  choose γ K hγ hMeasure hLength using fun j => (P j).exists_lipschitz_realization
  let x (j : J) := (P j).vertex 0
  let F (j : J) := liftTorusPath basis (x j) (γ j) rfl
  have hF (j : J) : LipschitzWith (K j) (F j) := lipschitzWith_liftTorusPath basis (x j) (γ j) rfl (hγ j)
  have hDisp (j : J) : F j 1 - F j 0 ∈ lattice basis := by
    apply (QuotientAddGroup.eq_iff_sub_mem (N := (lattice basis).toAddSubgroup)).mp
    rw [show F j 0 = x j from liftTorusPath_zero basis (x j) (γ j) rfl]
    exact coe_liftTorusPath_one basis (x j) (γ j) rfl
  have hVLen (j : J) : eVariationOn (F j) univ = ENNReal.ofReal (P j).length := by
    rw [eVariationOn_liftTorusPath basis (x j) (γ j) rfl, hLength j]
  have hLen : (∑' j, eVariationOn (F j) univ) = U.val.variation univ := by
    have hNonneg (j : J) : 0 ≤ (P j).length := Finset.sum_nonneg fun _ _ => dist_nonneg
    rw [tsum_fintype]
    simp_rw [hVLen]
    rw [← ENNReal.ofReal_sum_of_nonneg (fun j _ => hNonneg j), hMass]
    exact ENNReal.ofReal_toReal (measure_ne_top U.val.variation univ)
  have hProj (j : J) : projectedPlanePathMeasure (F j) = (P j).vectorMeasure :=
    (map_planePathVectorMeasure_liftTorusPath (x j) (γ j) rfl).trans (hMeasure j)
  apply exists_mass_additive_simpleTorusLoopFamily F hF hDisp U.val hLen
  intro s
  let Eval : VectorMeasure (Torus basis) Plane →+ Plane := ⟨⟨fun V => V s, rfl⟩, fun _ _ => rfl⟩
  have hEq := congrArg Eval hRep
  rw [map_sum] at hEq
  change ∑ j, (P j).vectorMeasure s = U.val s at hEq
  simp_rw [hProj]
  exact hEq ▸ hasSum_fintype _

end MinMax.FlatTorus
