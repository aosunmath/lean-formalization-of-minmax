import MinMax.FlatTorus.TorusBalancedPolyhedralFlow
import MinMax.FlatTorus.TorusPolygonalReferenceChains
import Mathlib.Dynamics.PeriodicPts.Lemmas

/-! # Polygonal loops of a balanced torus segment system -/

namespace MinMax.FlatTorus.BalancedEdgeDecomposition

open Function MeasureTheory Set

variable {basis : LatticeBasis} {E : Type*} [Fintype E] {a b : E → Plane}

/-- A successor orbit is enumerated without repetitions by the iterates of
one edge up to its first return. -/
theorem exists_loopEdgeEnumeration (D : BalancedEdgeDecomposition (basis := basis) a b)
    (C : D.LoopIndex) :
    ∃ (n : ℕ) (edge : ℕ → E), 0 < n ∧ edge n = edge 0 ∧
      (∀ j, edge (j + 1) = D.next (edge j)) ∧
      ∃ hMem : ∀ j, edge j ∈ D.loopEdges C,
        Function.Bijective (fun j : Fin n => ⟨edge j, hMem j⟩ : Fin n → D.loopEdges C) := by
  classical
  obtain ⟨x, hx⟩ := Quotient.exists_rep C
  let σ : E → E := D.next
  let n := minimalPeriod σ x
  have hn : 0 < n := minimalPeriod_pos_of_mem_periodicPts (D.next.injective.mem_periodicPts x)
  let edge (j : ℕ) := σ^[j] x
  have hMem (j : ℕ) : edge j ∈ D.loopEdges C := by
    rw [mem_loopEdges, ← hx]
    apply Quotient.sound
    change D.next.SameCycle (edge j) x
    rw [show edge j = (D.next ^ j) x by simp only [edge, σ, Equiv.Perm.coe_pow]]
    exact Equiv.Perm.sameCycle_pow_left.mpr Equiv.Perm.SameCycle.rfl
  refine ⟨n, edge, hn, iterate_minimalPeriod, fun j => iterate_succ_apply' σ j x, hMem, ?_, ?_⟩
  · intro i j hij
    apply Fin.ext
    exact iterate_injOn_Iio_minimalPeriod i.isLt j.isLt (congrArg Subtype.val hij)
  · intro e
    have hCycle : D.next.SameCycle x e.val :=
      Quotient.exact (hx.trans ((mem_loopEdges D C e.val).mp e.property).symm)
    obtain ⟨j, hj⟩ := hCycle.exists_nat_pow_eq
    have he : σ^[j] x = e.val := by simpa only [Equiv.Perm.coe_pow] using hj
    exact ⟨⟨j % n, Nat.mod_lt _ hn⟩, Subtype.ext (iterate_mod_minimalPeriod_eq.trans he)⟩

private theorem segment_measure_add_period (p q d : Plane) (hd : (d : Torus basis) = 0) :
    torusSegmentVectorMeasure basis (p + d) (q + d) = torusSegmentVectorMeasure basis p q := by
  let π : Plane →+ Torus basis := QuotientAddGroup.mk' _
  have hSub : q + d - (p + d) = q - p := by abel
  have hPath : ((torusSegmentPath basis (p + d) (q + d)).extend : ℝ → Torus basis) =
      (torusSegmentPath basis p q).extend := by
    funext t
    let s := projIcc 0 1 zero_le_one t
    change ((Path.segment (p + d) (q + d) s : Plane) : Torus basis) =
      ((Path.segment p q s : Plane) : Torus basis)
    simp only [Path.segment_apply, AffineMap.lineMap_apply_module', hSub]
    change π ((s : ℝ) • (q - p) + (p + d)) = π ((s : ℝ) • (q - p) + p)
    rw [← add_assoc, map_add, show π d = 0 from hd, add_zero]
  rw [torusSegmentVectorMeasure_eq_withDensity_const, torusSegmentVectorMeasure_eq_withDensity_const, hPath, hSub]

/-- Lift each finite successor orbit to a polygonal loop. The loop has
the sum of the lifted edge lengths and carries exactly the orbit measure. -/
theorem exists_polygonalLoop (D : BalancedEdgeDecomposition (basis := basis) a b)
    (C : D.LoopIndex) :
    ∃ P : TorusPolygonalLoop basis,
      P.length = ∑ e ∈ D.loopEdges C, dist (a e) (b e) ∧
      P.vectorMeasure = D.loopVectorMeasure C := by
  classical
  obtain ⟨n, edge, _, hReturn, hNext, hMem, hBij⟩ := D.exists_loopEdgeEnumeration C
  let π : Plane →+ Torus basis := QuotientAddGroup.mk' _
  let v (j : ℕ) := a (edge 0) + ∑ i ∈ Finset.range j, (b (edge i) - a (edge i))
  have hStep (j : ℕ) : v (j + 1) = v j + (b (edge j) - a (edge j)) := by
    simp only [v, Finset.sum_range_succ, add_assoc]
  have hProj (j : ℕ) : π (v j) = π (a (edge j)) := by
    induction j with
    | zero => simp [v]
    | succ j ih =>
      rw [hStep, map_add, map_sub, ih]
      calc
        _ = π (b (edge j)) := by abel
        _ = _ := (D.target_eq_next_source (edge j)).trans (congrArg (π ∘ a) (hNext j).symm)
  let P : TorusPolygonalLoop basis := ⟨n, v, by
    change π (v n) = π (v 0)
    rw [hProj, hProj, hReturn]⟩
  have hSum {A : Type} [AddCommMonoid A] (f : E → A) :
      (∑ j ∈ Finset.range n, f (edge j)) = ∑ e ∈ D.loopEdges C, f e := by
    let e : Fin n ≃ D.loopEdges C := Equiv.ofBijective _ hBij
    change (∑ j ∈ Finset.range n, (f ∘ edge) j) = _
    rw [← Fin.sum_univ_eq_sum_range (f ∘ edge) n,
      (D.loopEdges C).sum_subtype (fun _ => Iff.rfl) f]
    exact Equiv.sum_comp e fun i => f i.val
  refine ⟨P, ?_, ?_⟩
  · change (∑ j ∈ Finset.range n, dist (v j) (v (j + 1))) = _
    refine (Finset.sum_congr rfl fun j _ => ?_).trans (hSum (fun e => dist (a e) (b e)))
    rw [hStep, dist_eq_norm, dist_eq_norm, show v j - (v j + (b (edge j) - a (edge j))) =
      a (edge j) - b (edge j) by abel]
  · change (∑ j ∈ Finset.range n, torusSegmentVectorMeasure basis (v j) (v (j + 1))) = _
    refine (Finset.sum_congr rfl fun j _ => ?_).trans (hSum (fun e => torusSegmentVectorMeasure basis (a e) (b e)))
    let d := v j - a (edge j)
    have hd : (d : Torus basis) = 0 := by
      change π (v j - a (edge j)) = 0
      rw [map_sub, hProj, sub_self]
    rw [show v j = a (edge j) + d by dsimp [d]; abel,
      show v (j + 1) = b (edge j) + d by rw [hStep]; dsimp [d]; abel]
    exact segment_measure_add_period _ _ _ hd

end MinMax.FlatTorus.BalancedEdgeDecomposition
