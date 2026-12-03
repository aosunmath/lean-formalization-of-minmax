import MinMax.FlatTorus.QuotientGeodesicSegments
import MinMax.FlatTorus.TorusAmbientArcMass
import MinMax.FlatTorus.TorusFiniteOrientedBoundary
import MinMax.VolumeSpectrum.FiniteEndpointMatchingDual

/-! # Segment chains matching finite signed endpoints -/

namespace MinMax.FlatTorus

open MeasureTheory Set
open scoped ENNReal

variable {basis : LatticeBasis}

private noncomputable def endpointList (L : List (Torus basis)) : Torus basis →₀ ℤ :=
  (L.map fun q => Finsupp.single q (1 : ℤ)).sum

private theorem endpointList_append (P Q : List (Torus basis)) :
    endpointList (P ++ Q) = endpointList P + endpointList Q := by
  simp [endpointList]

private theorem endpointList_replicate (q : Torus basis) (n : ℕ) :
    endpointList (List.replicate n q) = Finsupp.single q (n : ℤ) := by
  induction n with
  | zero => simp [endpointList]
  | succ n ih =>
    rw [List.replicate_succ]
    change Finsupp.single q 1 + endpointList (List.replicate n q) = _
    rw [ih, ← Finsupp.single_add, Nat.cast_succ, add_comm 1]

private theorem exists_endpointLists (d : Torus basis →₀ ℤ) :
    ∃ P Q : List (Torus basis), d = endpointList Q - endpointList P := by
  classical
  induction d using Finsupp.induction with
  | zero => exact ⟨[], [], by simp [endpointList]⟩
  | single_add q a d _ _ ih =>
    obtain ⟨P, Q, hd⟩ := ih
    by_cases ha : 0 ≤ a
    · refine ⟨P, List.replicate a.toNat q ++ Q, ?_⟩
      rw [endpointList_append, endpointList_replicate, Int.toNat_of_nonneg ha, hd]
      abel
    · refine ⟨List.replicate (-a).toNat q ++ P, Q, ?_⟩
      rw [endpointList_append, endpointList_replicate, Int.toNat_of_nonneg (by omega), Finsupp.single_neg, hd]
      abel

private theorem torusEndpointDegree_endpointList (L : List (Torus basis)) :
    torusEndpointDegree basis (endpointList L) = (L.length : ℤ) := by
  induction L with
  | nil => simp [endpointList]
  | cons q L ih =>
    change torusEndpointDegree basis (Finsupp.single q 1 + endpointList L) = _
    rw [map_add, torusEndpointDegree_single, ih, List.length_cons, Nat.cast_succ, add_comm 1]

private theorem endpointList_eq_sum (L : List (Torus basis)) :
    endpointList L = ∑ i : Fin L.length, Finsupp.single (L.get i) 1 := by
  rw [← List.sum_ofFn]
  change (L.map (fun q => Finsupp.single q (1 : ℤ))).sum =
    (List.ofFn ((fun q => Finsupp.single q (1 : ℤ)) ∘ L.get)).sum
  rw [← List.map_ofFn, List.ofFn_get]

/-- A finite signed endpoint chain of degree zero is a finite sum of
terminal atoms minus initial atoms, with repetitions allowed. -/
theorem exists_pairedEndpoints_of_degree_zero (d : Torus basis →₀ ℤ)
    (hd : torusEndpointDegree basis d = 0) :
    ∃ (n : ℕ) (p q : Fin n → Torus basis),
      d = ∑ i, (Finsupp.single (q i) 1 - Finsupp.single (p i) 1) := by
  obtain ⟨P, Q, he⟩ := exists_endpointLists d
  have hLen : P.length = Q.length := by
    rw [he, map_sub, torusEndpointDegree_endpointList, torusEndpointDegree_endpointList, sub_eq_zero] at hd
    exact_mod_cast hd.symm
  let e : Fin P.length ≃ Fin Q.length := finCongr hLen
  refine ⟨P.length, P.get, Q.get ∘ e, ?_⟩
  rw [he, Finset.sum_sub_distrib, endpointList_eq_sum, endpointList_eq_sum]
  congr 1
  exact (Fintype.sum_equiv e (fun i => Finsupp.single (Q.get (e i)) 1)
    (fun j => Finsupp.single (Q.get j) 1) (fun _ => rfl)).symm

/-- A pairing of signed endpoints is realized by an oriented polyhedral
chain whose variation is at most the total distance of the pairs. -/
theorem exists_torusPolyhedralOneChain_endpoint_le_paired_dist
    {n : ℕ} (p q : Fin n → Torus basis) (σ : Equiv.Perm (Fin n)) :
    ∃ W : torusPolyhedralOneChains basis,
      torusPolyhedralEndpoint basis W =
        ∑ i, (Finsupp.single (q i) 1 - Finsupp.single (p i) 1) ∧
      W.val.variation.real univ ≤ ∑ i, dist (p i) (q (σ i)) := by
  choose a b ha hb hDist using fun i => exists_plane_lifts_dist_eq (p i) (q (σ i))
  let Wj (i : Fin n) : torusPolyhedralOneChains basis :=
    ⟨torusSegmentVectorMeasure basis (a i) (b i), torusSegmentVectorMeasure_mem_oneChains (a i) (b i)⟩
  let W : torusPolyhedralOneChains basis := ∑ i, Wj i
  refine ⟨W, ?_, ?_⟩
  · change torusPolyhedralEndpoint basis (∑ i, Wj i) = _
    rw [map_sum]
    have hW (i : Fin n) : torusPolyhedralEndpoint basis (Wj i) =
        Finsupp.single (q (σ i)) 1 - Finsupp.single (p i) 1 := by
      rw [show Wj i = ⟨torusSegmentVectorMeasure basis (a i) (b i), _⟩ from rfl,
        torusPolyhedralEndpoint_segment, ha, hb]
    simp_rw [hW]
    rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib]
    congr 1
    exact Fintype.sum_equiv σ _ _ fun _ => rfl
  · have hW (i : Fin n) : (Wj i).val.variation univ = ENNReal.ofReal (dist (p i) (q (σ i))) := by
      change (torusSegmentVectorMeasure basis (a i) (b i)).variation univ = _
      rw [variation_torusSegmentVectorMeasure_univ, hDist]
    have hSum : W.val = ∑ i, (Wj i).val := map_sum (torusPolyhedralOneChains basis).subtype Wj Finset.univ
    have hBound : W.val.variation univ ≤
        ∑ i, ENNReal.ofReal (dist (p i) (q (σ i))) := by
      rw [hSum]
      simpa only [Measure.finsetSum_apply, hW] using
        VectorMeasure.variation_finsetSum_le Finset.univ (fun i => (Wj i).val) univ
    have hFinite : (∑ i, ENNReal.ofReal (dist (p i) (q (σ i)))) ≠ ∞ :=
      ENNReal.sum_ne_top.mpr fun _ _ => ENNReal.ofReal_ne_top
    have hReal := ENNReal.toReal_mono hFinite hBound
    rw [ENNReal.toReal_sum (fun _ _ => ENNReal.ofReal_ne_top)] at hReal
    simpa only [Measure.real, ENNReal.toReal_ofReal dist_nonneg] using hReal

/-- A one-Lipschitz test attaining the cost of a pairing bounds that cost by
the variation of any vector measure with those oriented endpoints. -/
theorem HasTorusFiniteOrientedBoundary.pairing_cost_le_variation
    {U : VectorMeasure (Torus basis) Plane} [IsFiniteMeasure U.variation] {d : Torus basis →₀ ℤ}
    (hU : HasTorusFiniteOrientedBoundary U d)
    {n : ℕ} {p q : Fin n → Torus basis}
    (hd : d = ∑ i, (Finsupp.single (q i) 1 - Finsupp.single (p i) 1))
    (σ : Equiv.Perm (Fin n)) (f : Torus basis → ℝ) (hf : LipschitzWith 1 f)
    (hCost : (∑ i, dist (p i) (q (σ i))) = ∑ i, (f (q i) - f (p i))) :
    (∑ i, dist (p i) (q (σ i))) ≤ U.variation.real univ := by
  have hEval : endpointEval f d = ∑ i, (f (q i) - f (p i)) := by
    rw [hd, map_sum]
    simp only [map_sub, endpointEval_single, one_zsmul]
  rw [hCost, ← hEval]
  exact (le_abs_self _).trans (hU.abs_endpointEval_le_variation f hf)

/-- A finite signed distributional endpoint can be filled by an oriented
segment chain of mass at most the variation of the original measure. -/
theorem HasTorusFiniteOrientedBoundary.exists_polyhedral_correction
    {U : VectorMeasure (Torus basis) Plane} [IsFiniteMeasure U.variation] {d : Torus basis →₀ ℤ}
    (hU : HasTorusFiniteOrientedBoundary U d) :
    ∃ W : torusPolyhedralOneChains basis, torusPolyhedralEndpoint basis W = d ∧
      W.val.variation.real univ ≤ U.variation.real univ := by
  obtain ⟨n, p, q, hd⟩ := exists_pairedEndpoints_of_degree_zero d hU.degree_eq_zero
  obtain ⟨σ, f, hf, hCost⟩ := exists_perm_lipschitzWith_one_sum_dist_eq_sum_sub p q
  obtain ⟨W, hW, hMass⟩ := exists_torusPolyhedralOneChain_endpoint_le_paired_dist p q σ
  exact ⟨W, hW.trans hd.symm, hMass.trans (hU.pairing_cost_le_variation hd σ f hf hCost)⟩

end MinMax.FlatTorus
