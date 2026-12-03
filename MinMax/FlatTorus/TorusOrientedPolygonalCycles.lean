import MinMax.FlatTorus.TorusBalancedPolygonalLoops
import MinMax.FlatTorus.TorusAmbientArcMass
import MinMax.FlatTorus.TorusShortSegmentCoefficients

/-! # Polygonal loops from finite oriented segment chains -/

namespace MinMax.FlatTorus

open MeasureTheory Set

variable {basis : LatticeBasis}

private theorem balanced_of_zero_polyhedralEndpoint {E : Type*} [Fintype E] (a b : E → Plane)
    (h : torusPolyhedralEndpoint basis (∑ e, torusPolyhedralSegment basis (a e) (b e)) = 0) :
    IsBalancedEdgeSystem (basis := basis) a b := by
  classical
  intro q
  let v (c : E → Plane) := ∑ e, Finsupp.single (c e : Torus basis) (1 : ℤ)
  have hV : v b = v a := by
    rw [map_sum] at h
    simp only [torusPolyhedralSegment, torusPolyhedralEndpoint_segment, Finset.sum_sub_distrib] at h
    exact sub_eq_zero.mp h
  have hCount (c : E → Plane) : v c q = (Nat.card {e : E // (c e : Torus basis) = q} : ℤ) := by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
    simp only [v, Finsupp.finsetSum_apply, Finsupp.single_apply, Finset.sum_boole]
  exact Int.ofNat_inj.mp ((hCount b).symm.trans ((congrFun (congrArg DFunLike.coe hV) q).trans (hCount a)))

/-- Convert signed coefficients to repeated oriented edges, including the
correct real length contribution of each signed coefficient. -/
private theorem exists_edge_system_of_signed_segments (s : Finset (ShortTorusSegment basis))
    (k : ShortTorusSegment basis → ℤ) :
    ∃ (E : Type) (_ : Fintype E) (a b : E → Plane),
      (∑ e, torusSegmentVectorMeasure basis (a e) (b e)) = ∑ P ∈ s, k P • P.vectorMeasure ∧
      (∑ e, dist (a e) (b e)) = ∑ P ∈ s, |(k P : ℝ)| * P.vectorMeasure.variation.real univ := by
  classical
  let E := Σ P : s, Fin (k P.val).natAbs
  let a (e : E) := if 0 ≤ k e.1.val then e.1.val.start else e.1.val.finish
  let b (e : E) := if 0 ≤ k e.1.val then e.1.val.finish else e.1.val.start
  refine ⟨E, inferInstance, a, b, ?_, ?_⟩
  · rw [Fintype.sum_sigma, s.sum_subtype (fun _ => Iff.rfl) (fun P => k P • P.vectorMeasure)]
    apply Finset.sum_congr rfl
    intro P _
    by_cases h : 0 ≤ k P.val
    · simp only [a, b, ite_eq_left h, Finset.sum_const, Finset.card_univ, Fintype.card_fin]
      rw [← natCast_zsmul, Int.natAbs_of_nonneg h]
      rfl
    · simp only [a, b, ite_eq_right h, torusSegmentVectorMeasure_reverse P.val.start P.val.finish,
        Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_neg]
      rw [← natCast_zsmul, ← Int.natAbs_neg, Int.natAbs_of_nonneg (by omega : 0 ≤ -k P.val), neg_zsmul, neg_neg]
      rfl
  · rw [Fintype.sum_sigma, s.sum_subtype (fun _ => Iff.rfl)
      (fun P => |(k P : ℝ)| * P.vectorMeasure.variation.real univ)]
    apply Finset.sum_congr rfl
    intro P _
    have hDist (i : Fin (k P.val).natAbs) : dist (a ⟨P, i⟩) (b ⟨P, i⟩) = dist P.val.start P.val.finish := by
      by_cases h : 0 ≤ k P.val
      · simp [a, b, h]
      · simp [a, b, h, dist_comm P.val.finish P.val.start]
    simp_rw [hDist]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [show |(k P.val : ℝ)| = ((k P.val).natAbs : ℝ) by
      rw [← Int.cast_abs, ← Int.natCast_natAbs, Int.cast_natCast]]
    congr 1
    rw [ShortTorusSegment.vectorMeasure, measureReal_def, variation_torusSegmentVectorMeasure_univ,
      ENNReal.toReal_ofReal (norm_nonneg _), dist_comm, dist_eq_norm]

/-- An oriented endpoint-zero polyhedral chain with a mass-exact segment
representation is a finite sum of closed polygonal loops of the same mass. -/
theorem exists_polygonalLoop_decomposition_of_mass_exact_segments
    (U : torusPolyhedralOneChains basis) (hEnd : torusPolyhedralEndpoint basis U = 0)
    (s : Finset (ShortTorusSegment basis)) (k : ShortTorusSegment basis → ℤ)
    (hU : U.val = ∑ P ∈ s, k P • P.vectorMeasure)
    (hMass : U.val.variation.real univ = ∑ P ∈ s, |(k P : ℝ)| * P.vectorMeasure.variation.real univ) :
    ∃ (J : Type) (_ : Fintype J) (P : J → TorusPolygonalLoop basis),
      (∑ j, (P j).vectorMeasure) = U.val ∧ (∑ j, (P j).length) = U.val.variation.real univ := by
  obtain ⟨E, hE, a, b, hSum, hLen⟩ := exists_edge_system_of_signed_segments s k
  let _ := hE
  have hEq : (∑ e, torusPolyhedralSegment basis (a e) (b e)) = U := by
    apply Subtype.ext
    rw [show (∑ e, torusPolyhedralSegment basis (a e) (b e)).val =
      ∑ e, torusSegmentVectorMeasure basis (a e) (b e) from
      map_sum (torusPolyhedralOneChains basis).subtype (fun e => torusPolyhedralSegment basis (a e) (b e)) Finset.univ]
    exact hSum.trans hU.symm
  obtain ⟨D⟩ := exists_balancedEdgeDecomposition a b (balanced_of_zero_polyhedralEndpoint a b (hEq ▸ hEnd))
  choose P hLength hMeasure using D.exists_polygonalLoop
  refine ⟨D.LoopIndex, inferInstance, P, ?_, ?_⟩
  · simp_rw [hMeasure, D.sum_loopVectorMeasure]
    exact hSum.trans hU.symm
  · simp_rw [hLength, D.sum_loopEdges]
    exact hLen.trans hMass.symm

end MinMax.FlatTorus
