import MinMax.FlatTorus.TorusPolyhedralCycleWinding
import Mathlib.GroupTheory.Perm.Cycle.Basic

/-!
# Balanced finite polyhedral flows on a flat torus

A balanced finite directed segment system admits a successor permutation:
each edge is followed by an edge whose projected source is its projected
target.  The cycle orbits of this permutation are the finite polygonal-loop
components of the system.
-/

namespace MinMax.FlatTorus

open scoped BigOperators

variable {basis : LatticeBasis} {E : Type*} [Fintype E]

/-- Incoming and outgoing edge multiplicities agree at every projected
vertex. -/
def IsBalancedEdgeSystem (a b : E → Plane) : Prop :=
  ∀ q : Torus basis,
    Nat.card {e : E // (b e : Torus basis) = q} =
      Nat.card {e : E // (a e : Torus basis) = q}

/-- The finite cycle data underlying the polygonal-loop decomposition of a
balanced directed segment system. -/
structure BalancedEdgeDecomposition (a b : E → Plane) where
  next : Equiv.Perm E
  target_eq_next_source : ∀ e, (b e : Torus basis) = (a (next e) : Torus basis)

/-- Balance supplies a permutation matching every incoming edge at a vertex
to one outgoing edge at the same vertex. -/
theorem exists_balancedEdgeSuccessor (a b : E → Plane)
    (hbal : IsBalancedEdgeSystem (basis := basis) a b) :
    ∃ σ : Equiv.Perm E, ∀ e, (b e : Torus basis) = (a (σ e) : Torus basis) := by
  classical
  let matchEdge (q : Torus basis) :
      {e : E // (b e : Torus basis) = q} ≃ {e : E // (a e : Torus basis) = q} :=
    Fintype.equivOfCardEq (by
      simpa only [Nat.card_eq_fintype_card] using hbal q)
  let incoming : E ≃ (Σ q : Torus basis, {e : E // (b e : Torus basis) = q}) :=
    { toFun := fun e => ⟨(b e : Torus basis), e, rfl⟩
      invFun := fun x => x.2.1
      left_inv := fun _ => rfl
      right_inv := fun x => by
        rcases x with ⟨q, e, he⟩
        subst q
        rfl }
  let outgoing : E ≃ (Σ q : Torus basis, {e : E // (a e : Torus basis) = q}) :=
    { toFun := fun e => ⟨(a e : Torus basis), e, rfl⟩
      invFun := fun x => x.2.1
      left_inv := fun _ => rfl
      right_inv := fun x => by
        rcases x with ⟨q, e, he⟩
        subst q
        rfl }
  let σ : Equiv.Perm E :=
    incoming.trans ((Equiv.sigmaCongrRight matchEdge).trans outgoing.symm)
  refine ⟨σ, fun e => ?_⟩
  exact (matchEdge (b e : Torus basis) ⟨e, rfl⟩).2.symm

/-- A balanced finite edge system has a cycle decomposition whose successor
joins projected endpoints. -/
theorem exists_balancedEdgeDecomposition (a b : E → Plane)
    (hbal : IsBalancedEdgeSystem (basis := basis) a b) :
    Nonempty (BalancedEdgeDecomposition (basis := basis) a b) := by
  obtain ⟨σ, hσ⟩ := exists_balancedEdgeSuccessor a b hbal
  exact ⟨⟨σ, hσ⟩⟩

namespace BalancedEdgeDecomposition

variable {a b : E → Plane}

/-- The finite index type of cycle orbits of the successor permutation. -/
abbrev LoopIndex (D : BalancedEdgeDecomposition (basis := basis) a b) :=
  Quotient (Equiv.Perm.SameCycle.setoid D.next)

noncomputable instance (D : BalancedEdgeDecomposition (basis := basis) a b) :
    Fintype (LoopIndex D) := Fintype.ofFinite (LoopIndex D)

/-- The edges in one successor orbit. -/
noncomputable def loopEdges (D : BalancedEdgeDecomposition (basis := basis) a b)
    (C : LoopIndex D) : Finset E := by
  classical
  exact Finset.univ.filter fun e => Quotient.mk'' e = C

@[simp] theorem mem_loopEdges (D : BalancedEdgeDecomposition (basis := basis) a b)
    (C : LoopIndex D) (e : E) :
    e ∈ loopEdges D C ↔ Quotient.mk'' e = C := by
  classical
  simp [loopEdges]

/-- Applying the successor stays in the same polygonal-loop orbit. -/
theorem next_mem_loopEdges (D : BalancedEdgeDecomposition (basis := basis) a b)
    (C : LoopIndex D) {e : E} (he : e ∈ loopEdges D C) :
    D.next e ∈ loopEdges D C := by
  rw [mem_loopEdges] at he ⊢
  rw [← he]
  apply Quotient.sound
  exact (D.next.sameCycle_apply_left).mpr (Equiv.Perm.SameCycle.rfl)

theorem next_mem_loopEdges_iff (D : BalancedEdgeDecomposition (basis := basis) a b)
    (C : LoopIndex D) (e : E) :
    D.next e ∈ loopEdges D C ↔ e ∈ loopEdges D C := by
  rw [mem_loopEdges, mem_loopEdges]
  have hnext : (Quotient.mk'' (D.next e) : LoopIndex D) = Quotient.mk'' e := by
    apply Quotient.sound
    exact (D.next.sameCycle_apply_left).mpr (Equiv.Perm.SameCycle.rfl)
  rw [hnext]

/-- Consecutive edges in every orbit have matching projected endpoints. -/
theorem loopEdges_target_eq_next_source
    (D : BalancedEdgeDecomposition (basis := basis) a b) (C : LoopIndex D) {e : E}
    (_he : e ∈ loopEdges D C) :
    (b e : Torus basis) = (a (D.next e) : Torus basis) :=
  D.target_eq_next_source e

/-- Summing orbit by orbit is exactly summing over all edges. -/
theorem sum_loopEdges (D : BalancedEdgeDecomposition (basis := basis) a b)
    {A : Type*} [AddCommMonoid A] (f : E → A) :
    (∑ C : LoopIndex D, ∑ e ∈ loopEdges D C, f e) = ∑ e, f e := by
  classical
  simpa only [loopEdges] using
    (Finset.sum_fiberwise (Finset.univ : Finset E)
      (fun e => (Quotient.mk'' e : LoopIndex D)) f)

/-- The total winding obtained by summing the displacements of all loop
orbits is the displacement sum of the original edge system. -/
theorem sum_loopWinding (D : BalancedEdgeDecomposition (basis := basis) a b) :
    (∑ C : LoopIndex D, ∑ e ∈ loopEdges D C, (b e - a e)) =
      ∑ e, (b e - a e) :=
  sum_loopEdges D fun e => b e - a e

/-- The plane displacement accumulated around one successor orbit. -/
noncomputable def loopWinding (D : BalancedEdgeDecomposition (basis := basis) a b)
    (C : LoopIndex D) : Plane :=
  ∑ e ∈ loopEdges D C, (b e - a e)

/-- Every successor orbit closes after projection, so its accumulated
displacement is a lattice vector. -/
theorem loopWinding_mem_lattice (D : BalancedEdgeDecomposition (basis := basis) a b)
    (C : LoopIndex D) : D.loopWinding C ∈ lattice basis := by
  classical
  apply (QuotientAddGroup.eq_zero_iff
    (N := (lattice basis).toAddSubgroup) (D.loopWinding C)).mp
  let π : Plane →+ Torus basis := QuotientAddGroup.mk' _
  change π (D.loopWinding C) = 0
  rw [loopWinding, map_sum]
  simp_rw [map_sub]
  rw [Finset.sum_sub_distrib]
  have htarget :
      (∑ e ∈ loopEdges D C, π (b e)) =
        ∑ e ∈ loopEdges D C, π (a (D.next e)) := by
    apply Finset.sum_congr rfl
    intro e _
    exact D.target_eq_next_source e
  have hperm :
      (∑ e ∈ loopEdges D C, π (a (D.next e))) =
        ∑ e ∈ loopEdges D C, π (a e) := by
    apply Finset.sum_equiv D.next
    · exact fun e => (D.next_mem_loopEdges_iff C e).symm
    · intro e _
      rfl
  rw [htarget, hperm, sub_self]

/-- The original projected polyhedral flow, obtained by summing all oriented
segment vector measures. -/
noncomputable def vectorMeasure
    (_D : BalancedEdgeDecomposition (basis := basis) a b) :
    MeasureTheory.VectorMeasure (Torus basis) Plane :=
  ∑ e, torusSegmentVectorMeasure (basis := basis) (a e) (b e)

/-- The projected segment current carried by one successor orbit. -/
noncomputable def loopVectorMeasure
    (D : BalancedEdgeDecomposition (basis := basis) a b) (C : LoopIndex D) :
    MeasureTheory.VectorMeasure (Torus basis) Plane :=
  ∑ e ∈ loopEdges D C, torusSegmentVectorMeasure (basis := basis) (a e) (b e)

/-- The finite family of orbit currents sums exactly to the original segment
flow. -/
theorem sum_loopVectorMeasure
    (D : BalancedEdgeDecomposition (basis := basis) a b) :
    (∑ C : LoopIndex D, D.loopVectorMeasure C) = D.vectorMeasure := by
  exact D.sum_loopEdges fun e => torusSegmentVectorMeasure (basis := basis) (a e) (b e)

end BalancedEdgeDecomposition

/-- A balanced segment flow of zero total displacement bounds a finite
signed combination of projected triangles. -/
theorem exists_torusPolyhedralFilling_of_balanced_zeroWinding (a b : E → Plane)
    (hbal : IsBalancedEdgeSystem (basis := basis) a b) (hWind : ∑ e, (b e - a e) = 0) :
    ∃ u : torusPolyhedralDensities basis, (torusPolyhedralBoundary basis u).val =
      ∑ e, torusSegmentVectorMeasure (basis := basis) (a e) (b e) := by
  classical
  obtain ⟨σ, hσ⟩ := exists_balancedEdgeSuccessor a b hbal
  let U : torusPolyhedralOneChains basis := ∑ e, torusPolyhedralSegment basis (a e) (b e)
  let V : torusPolyhedralOneChains basis →+ Plane := ⟨⟨fun U => U.val Set.univ, rfl⟩, fun _ _ => rfl⟩
  have hE : torusPolyhedralEndpoint basis U = 0 := by
    rw [show U = _ from rfl, map_sum]
    simp only [torusPolyhedralSegment, torusPolyhedralEndpoint_segment, Finset.sum_sub_distrib]
    apply sub_eq_zero.mpr
    let s (e : E) : Torus basis →₀ ℤ := Finsupp.single (a e : Torus basis) 1
    calc
      _ = ∑ e, s (σ e) := by
        apply Finset.sum_congr rfl
        intro e _
        change Finsupp.single (b e : Torus basis) 1 = Finsupp.single (a (σ e) : Torus basis) 1
        rw [hσ e]
      _ = _ := Equiv.sum_comp σ s
  have hV : U.val Set.univ = 0 := by
    change V U = 0
    rw [show U = _ from rfl, map_sum]
    have hEdge (e : E) : V (torusPolyhedralSegment basis (a e) (b e)) = b e - a e :=
      torusSegmentVectorMeasure_univ (a e) (b e)
    simpa only [hEdge] using hWind
  obtain ⟨u, hu⟩ := (mem_torusPolyhedralBoundaries_iff_endpoint_and_totalVector_eq_zero U).mpr ⟨hE, hV⟩
  refine ⟨u, ?_⟩
  rw [hu]
  exact map_sum (torusPolyhedralOneChains basis).subtype (fun e => torusPolyhedralSegment basis (a e) (b e)) Finset.univ

end MinMax.FlatTorus
