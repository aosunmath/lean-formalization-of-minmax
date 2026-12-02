import MinMax.FlatTorus.TorusAmbientWindingSeparation
import Mathlib.Topology.Homeomorph.Lemmas

/-! # The four connected components of the completed torus flat cycles -/

namespace MinMax.FlatTorus

open MeasureTheory Set Topology UniformSpace

variable {basis : LatticeBasis}

private theorem windingReference_sub_not_boundary (r s : Fin 2 → Fin 2) (hrs : r ≠ s) :
    torusPolyhedralWindingReference basis r - torusPolyhedralWindingReference basis s ∉
      range (torusPolyhedralBoundaryInclusion basis) := by
  let R (t : Fin 2 → Fin 2) := torusPolyhedralSegment basis 0 (latticeParityRepresentative basis t)
  let F := torusPolyhedralOneChainModTwo basis
  intro h
  change F (R r) - F (R s) ∈ range (torusPolyhedralBoundaryInclusion basis) at h
  rw [← map_sub] at h
  have hE : torusPolyhedralEndpoint basis (R r - R s) = 0 := by simp [R]
  obtain ⟨w, hw⟩ := (mem_range_torusPolyhedralBoundaryInclusion_iff_even_winding (R r - R s) hE).mp h
  change (torusSegmentVectorMeasure basis 0 (latticeParityRepresentative basis r)) univ -
    (torusSegmentVectorMeasure basis 0 (latticeParityRepresentative basis s)) univ = _ at hw
  simp only [torusSegmentVectorMeasure_univ, sub_zero] at hw
  have hL : latticeParityRepresentative basis r - latticeParityRepresentative basis s = w + w := Subtype.ext hw
  apply hrs
  funext i
  apply Fin.ext
  let ρ : lattice basis ≃ₗ[ℤ] (Fin 2 →₀ ℤ) := (basis.restrictScalars ℤ).repr
  have hρ : ρ (latticeParityRepresentative basis r - latticeParityRepresentative basis s) = ρ (w + w) :=
    congrArg ρ hL
  have hF : ρ (latticeParityRepresentative basis r) - ρ (latticeParityRepresentative basis s) = ρ w + ρ w :=
    ((ρ.map_sub _ _).symm.trans hρ).trans (ρ.map_add _ _)
  have h := congrArg (fun f : Fin 2 →₀ ℤ => f i) hF
  change (ρ (latticeParityRepresentative basis r) - ρ (latticeParityRepresentative basis s)) i = (ρ w + ρ w) i at h
  rw [Finsupp.sub_apply, Finsupp.add_apply] at h
  have hr : ρ (latticeParityRepresentative basis r) i = ((r i).val : ℤ) := latticeParityRepresentative_repr r i
  have hs : ρ (latticeParityRepresentative basis s) i = ((s i).val : ℤ) := latticeParityRepresentative_repr s i
  have hCoords := (congrArg₂ (· - ·) hr.symm hs.symm).trans h
  omega

/-- The translate of the completed boundary space in one winding class. -/
noncomputable def torusAmbientWindingCoset (basis : LatticeBasis) (r : Fin 2 → Fin 2) :
    letI := torusAmbientPolyhedralFlatGroup basis
    Set (TorusAmbientFlatChains basis) :=
  letI := torusAmbientPolyhedralFlatGroup basis
  (fun x : TorusAmbientFlatChains basis => x + (torusPolyhedralWindingReference basis r : TorusAmbientFlatChains basis)) ''
    range (torusIndicatorBoundaryInAmbientCompletion basis)

/-- The four winding cosets are pairwise disjoint in the completion. -/
theorem pairwiseDisjoint_torusAmbientWindingCoset :
    letI := torusAmbientPolyhedralFlatGroup basis
    Pairwise (fun r s => Disjoint (torusAmbientWindingCoset basis r) (torusAmbientWindingCoset basis s)) := by
  let _ := torusAmbientPolyhedralFlatGroup basis
  let J := torusAmbientBoundarySubgroup basis
  let v (r : Fin 2 → Fin 2) := torusPolyhedralWindingReference basis r
  intro r s hrs
  apply disjoint_left.mpr
  rintro _ ⟨p, hp, rfl⟩ ⟨q, hq, hEq⟩
  change p ∈ range (torusIndicatorBoundaryInAmbientCompletion basis) at hp
  change q ∈ range (torusIndicatorBoundaryInAmbientCompletion basis) at hq
  rw [← coe_torusAmbientBoundarySubgroup] at hp hq
  have hDiff := J.sub_mem hq hp
  have hEq' : (v r : TorusAmbientFlatChains basis) - (v s : TorusAmbientFlatChains basis) = q - p := by
    change q + (v s : TorusAmbientFlatChains basis) = p + (v r : TorusAmbientFlatChains basis) at hEq
    calc
      _ = (p + (v r : TorusAmbientFlatChains basis)) - (p + (v s : TorusAmbientFlatChains basis)) := by abel
      _ = _ := by rw [← hEq]; abel
  rw [← hEq', ← Completion.coe_sub] at hDiff
  have hCycle : torusPolyhedralEndpointModTwo basis (v r - v s) = 0 := by
    simp [v, torusPolyhedralWindingReference]
  apply windingReference_sub_not_boundary r s hrs
  apply mem_range_torusPolyhedralBoundaryInclusion_of_ambientBoundary _ hCycle
  exact coe_torusAmbientBoundarySubgroup ▸ hDiff

/-- Every completed torus cycle belongs to a winding coset. -/
theorem torusAmbientCycles_eq_iUnion_windingCoset :
    letI := torusAmbientPolyhedralFlatGroup basis
    {x : TorusAmbientFlatChains basis | torusAmbientEndpoint basis x = 0} =
      ⋃ r, torusAmbientWindingCoset basis r := by
  let _ := torusAmbientPolyhedralFlatGroup basis
  rw [show {x : TorusAmbientFlatChains basis | torusAmbientEndpoint basis x = 0} =
    closure (torusPolyhedralCyclesInAmbientCompletion basis) from Set.ext torusAmbientEndpoint_eq_zero_iff]
  exact closure_torusPolyhedralCyclesInAmbientCompletion

/-- Each winding coset is the connected component of its reference loop. -/
theorem connectedComponentIn_torusAmbientCycles_windingReference (r : Fin 2 → Fin 2) :
    letI := torusAmbientPolyhedralFlatGroup basis
    connectedComponentIn {x : TorusAmbientFlatChains basis | torusAmbientEndpoint basis x = 0}
      (torusPolyhedralWindingReference basis r : TorusAmbientFlatChains basis) = torusAmbientWindingCoset basis r := by
  let _ := torusAmbientPolyhedralFlatGroup basis
  let Y := {x : TorusAmbientFlatChains basis | torusAmbientEndpoint basis x = 0}
  let v := (torusPolyhedralWindingReference basis r : TorusAmbientFlatChains basis)
  let e := Homeomorph.addRight v
  have hv : torusAmbientEndpoint basis v = 0 := by
    apply (torusAmbientEndpoint_eq_zero_iff v).mpr
    apply subset_closure
    exact ⟨torusPolyhedralWindingReference basis r, by simp [torusPolyhedralWindingReference], rfl⟩
  have hImage : e '' Y = Y := by
    ext x
    constructor
    · rintro ⟨t, ht, rfl⟩
      change torusAmbientEndpoint basis (t + v) = 0
      rw [map_add, hv, add_zero]
      exact ht
    · intro hx
      refine ⟨x - v, ?_, sub_add_cancel _ _⟩
      change torusAmbientEndpoint basis (x - v) = 0
      rw [map_sub, hv, sub_zero]
      exact hx
  have hZero : (0 : TorusAmbientFlatChains basis) ∈ Y := map_zero _
  have hC := e.image_connectedComponentIn hZero
  rw [hImage, show e 0 = v by change 0 + v = v; exact zero_add _, connectedComponentIn_torusAmbientCycles_zero] at hC
  exact hC.symm

end MinMax.FlatTorus
