import MinMax.FlatTorus.AffineLocalPolyhedralOrbitIndicator

/-! # Polyhedral fundamental domains for effective affine torus actions -/

namespace MinMax.FlatTorus.AffineTorusAction

open Filter MeasureTheory Set
open scoped Pointwise

variable {G : Type*} [Group G] [Finite G] {basis : LatticeBasis} (A : AffineTorusAction G basis)

/-- An effective finite affine torus action admits a measurable fundamental
set with a polyhedral indicator. Its translates are pairwise disjoint and
cover the torus up to area zero. -/
theorem exists_polyhedral_affineFundamentalDomain
    (hEffective : ∀ g : G, A.linear g = 1 → A.translation g = 0 → g = 1) :
    letI := A.torusMulAction
    ∃ T : Set (Torus basis), MeasurableSet T ∧ HasPolyhedralIndicator T ∧
      Pairwise (fun g k : G => Disjoint (g • T) (k • T)) ∧
      (⋃ g : G, g • T) =ᵐ[latticeArea basis] univ := by
  classical
  let _ := A.torusMulAction
  choose S Q hSM hPS hPQ hOpen hMem hSub hInv hPair hCover using
    A.exists_local_affineOrbit_polyhedralIndicator hEffective
  have hAll : (univ : Set (Torus basis)) ⊆ ⋃ q, Q q := fun q _ => mem_iUnion.mpr ⟨q, hMem q⟩
  obtain ⟨s, hs⟩ := isCompact_univ.elim_finite_subcover Q hOpen hAll
  have hUnion (t : Finset (Torus basis)) : ∃ T : Set (Torus basis),
      MeasurableSet T ∧ HasPolyhedralIndicator T ∧ T ⊆ (⋃ i ∈ t, Q i) ∧
      Pairwise (fun g k : G => Disjoint (g • T) (k • T)) ∧
      (⋃ g : G, g • T) =ᵐ[latticeArea basis] (⋃ i ∈ t, Q i) := by
    induction t using Finset.induction_on with
    | empty =>
        refine ⟨∅, MeasurableSet.empty, HasPolyhedralIndicator.empty, empty_subset _, ?_, ?_⟩
        · intro g k _
          simp
        · simp
    | insert i t hi ih =>
        obtain ⟨T, hTM, hPT, hTV, hSep, hC⟩ := ih
        let V := ⋃ j ∈ t, Q j
        let W := T ∪ (S i \ V)
        have hVM : MeasurableSet V := MeasurableSet.biUnion t.countable_toSet
          (fun j _ => (hOpen j).measurableSet)
        have hPV : HasPolyhedralIndicator V := HasPolyhedralIndicator.biUnion_finset t Q (fun j _ => hPQ j)
        have hVI (g : G) (x : Torus basis) : g • x ∈ V ↔ x ∈ V := by
          simp only [V, mem_iUnion, hInv]
        have hTrans (g : G) : g • W = (g • T) ∪ ((g • S i) \ V) := by
          ext x
          simp only [W, mem_smul_set_iff_inv_smul_mem, mem_union, Set.mem_sdiff, hVI]
        have hOldSub (g : G) : g • T ⊆ V := fun x hx =>
          (hVI g⁻¹ x).mp (hTV (mem_smul_set_iff_inv_smul_mem.mp hx))
        refine ⟨W, hTM.union ((hSM i).diff hVM), hPT.union ((hPS i).sdiff hPV), ?_, ?_, ?_⟩
        · rw [Finset.set_biUnion_insert]
          exact union_subset (hTV.trans subset_union_right) ((sdiff_subset.trans (hSub i)).trans subset_union_left)
        · intro g k hne
          rw [hTrans, hTrans, disjoint_left]
          rintro x (hx | hx) (hy | hy)
          · exact (disjoint_left.mp (hSep hne)) hx hy
          · exact hy.2 (hOldSub g hx)
          · exact hx.2 (hOldSub k hy)
          · exact (disjoint_left.mp (hPair i hne)) hx.1 hy.1
        · simp_rw [hTrans]
          rw [iUnion_union_distrib, ← iUnion_sdiff, Finset.set_biUnion_insert]
          filter_upwards [hC, hCover i] with x hOld hNew
          change (x ∈ (⋃ g : G, g • T)) = (x ∈ V) at hOld
          change (x ∈ (⋃ g : G, g • S i)) = (x ∈ Q i) at hNew
          change (x ∈ (⋃ g : G, g • T) ∪ ((⋃ g : G, g • S i) \ V)) = (x ∈ Q i ∪ V)
          rw [mem_union, mem_union, Set.mem_sdiff, hOld, hNew]
          exact propext (by tauto)
  obtain ⟨T, hTM, hPT, _, hSep, hC⟩ := hUnion s
  have hQ : (⋃ i ∈ s, Q i) = univ := (subset_univ _).antisymm hs
  exact ⟨T, hTM, hPT, hSep, hC.trans (by rw [hQ])⟩

end MinMax.FlatTorus.AffineTorusAction
