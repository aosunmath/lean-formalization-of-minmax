import MinMax.FlatTorus.LatticePolygonStripCoordinates
import MinMax.FlatTorus.LatticeZonotopeCount

/-!
# Removing a primitive segment from a symmetric lattice hull

Use primitive strip coordinates along a supporting edge. Removing the
unit segment in those coordinates leaves a finite lattice hull with
fewer lattice points and with its symmetry center shifted by half the
removed generator.
-/

namespace MinMax.FlatTorus

open Set
open scoped Pointwise

variable {basis : LatticeBasis}

/-- All lattice points of a finite lattice hull. -/
def latticeGeneratorHullPoints (points : Finset (lattice basis)) : Set (lattice basis) :=
  {z | (z : Plane) ∈ latticeGeneratorHull points}

theorem finite_latticeGeneratorHullPoints (points : Finset (lattice basis)) :
    (latticeGeneratorHullPoints points).Finite :=
  finite_lattice_inter basis (isCompact_latticeGeneratorHull points).isBounded

private theorem exists_latticeGenerators_of_grid {W : Set (ℝ × ℝ)} (hW : W.Finite)
    (L : Plane ≃ₗ[ℝ] (ℝ × ℝ))
    (hGrid : ∀ p : Plane, p ∈ lattice basis ↔ ∃ i j : ℤ, L p = ((i : ℝ), (j : ℝ)))
    (hWgrid : ∀ p ∈ W, ∃ i j : ℤ, p = ((i : ℝ), (j : ℝ))) :
    ∃ points : Finset (lattice basis), L '' latticeGeneratorHull points = convexHull ℝ W := by
  let f (z : lattice basis) := L (z : Plane)
  let S := f ⁻¹' W
  have hFinite : S.Finite := hW.preimage (L.injective.comp Subtype.val_injective).injOn
  have hImage : f '' S = W := by
    apply Subset.antisymm
    · rintro _ ⟨z, hz, rfl⟩
      exact hz
    · intro p hp
      have hl : L.symm p ∈ lattice basis := (hGrid (L.symm p)).mpr (by
        rw [LinearEquiv.apply_symm_apply]
        exact hWgrid p hp)
      refine ⟨⟨L.symm p, hl⟩, ?_, LinearEquiv.apply_symm_apply L p⟩
      change L (L.symm p) ∈ W
      rwa [LinearEquiv.apply_symm_apply]
  refine ⟨hFinite.toFinset, ?_⟩
  rw [latticeGeneratorHull, hFinite.coe_toFinset]
  have h : L '' convexHull ℝ (Subtype.val '' S) = convexHull ℝ (L '' (Subtype.val '' S)) :=
    L.toLinearMap.image_convexHull _
  rw [h, image_image]
  change convexHull ℝ (f '' S) = convexHull ℝ W
  rw [hImage]

set_option maxHeartbeats 1000000 in
/-- A primitive segment can be removed from every nonsingleton symmetric
lattice hull, leaving a symmetric lattice hull with fewer lattice points. -/
theorem exists_remove_primitiveSegment (points : Finset (lattice basis)) (d : lattice basis)
    (hSym : ∀ p ∈ latticeGeneratorHull points, (d : Plane) - p ∈ latticeGeneratorHull points)
    (hPoints : ∃ a ∈ points, ∃ b ∈ points, a ≠ b) :
    ∃ (e : lattice basis) (rest : Finset (lattice basis)), IsPrimitiveLatticeVector e ∧
      rest.Nonempty ∧ latticeGeneratorHull points = latticeGeneratorHull rest + segment ℝ 0 (e : Plane) ∧
      (∀ p ∈ latticeGeneratorHull rest, ((d - e : lattice basis) : Plane) - p ∈ latticeGeneratorHull rest) ∧
      (latticeGeneratorHullPoints rest).ncard < (latticeGeneratorHullPoints points).ncard := by
  obtain ⟨e, L, he, hLe, hGrid, hWidth⟩ := exists_primitiveStripCoordinates points d hSym hPoints
  let K := latticeGeneratorHull points
  let C := L '' K
  let V := L '' (Subtype.val '' (points : Set (lattice basis)))
  have hC : C = convexHull ℝ V := L.toLinearMap.image_convexHull _
  have hCompact : IsCompact C := (isCompact_latticeGeneratorHull points).image L.toContinuousLinearEquiv.continuous
  have hConv : Convex ℝ C := (convex_latticeGeneratorHull points).linear_image L.toLinearMap
  have h₁ : IsCompact (convexHull ℝ V) := hC ▸ hCompact
  have h₂ : ∀ y : ℝ, (horizontalSlice (convexHull ℝ V) y).Nonempty →
      ∃ t, t ∈ horizontalSlice (convexHull ℝ V) y ∧ t + 1 ∈ horizontalSlice (convexHull ℝ V) y := hC ▸ hWidth
  obtain ⟨W, hW, hR⟩ := exists_convexHull_horizontalUnitRemainder h₁ h₂
  have hR' : horizontalUnitRemainder C = convexHull ℝ W := hC.symm ▸ hR
  have hVFinite : V.Finite := ((Finset.finite_toSet points).image Subtype.val).image L
  have hWfinite := (hVFinite.union (hVFinite.image (fun p : ℝ × ℝ => p - (1, 0)))).subset hW
  have hVgrid (p : ℝ × ℝ) (hp : p ∈ V) : ∃ i j : ℤ, p = ((i : ℝ), (j : ℝ)) := by
    obtain ⟨p, ⟨z, _, rfl⟩, rfl⟩ := hp
    exact (hGrid (z : Plane)).mp z.property
  have hWgrid (p : ℝ × ℝ) (hp : p ∈ W) : ∃ i j : ℤ, p = ((i : ℝ), (j : ℝ)) := by
    rcases hW hp with hp' | ⟨q, hq, rfl⟩
    · exact hVgrid p hp'
    · obtain ⟨i, j, rfl⟩ := hVgrid q hq
      refine ⟨i - 1, j, ?_⟩
      apply Prod.ext
      · change (i : ℝ) - 1 = ((i - 1 : ℤ) : ℝ)
        push_cast
        rfl
      · exact sub_zero _
  obtain ⟨rest, hRest⟩ := exists_latticeGenerators_of_grid hWfinite L hGrid hWgrid
  let K' := latticeGeneratorHull rest
  have hRestR : L '' K' = horizontalUnitRemainder C := hRest.trans hR'.symm
  have hMemRest (p : Plane) : p ∈ K' ↔ L p ∈ horizontalUnitRemainder C := by
    rw [← hRestR]
    exact ⟨fun hp => ⟨p, hp, rfl⟩, fun ⟨z, hz, he⟩ => L.injective he ▸ hz⟩
  have hImageSeg : L '' segment ℝ 0 (e : Plane) = horizontalUnitSegment := by
    rw [show L '' segment ℝ 0 (e : Plane) = segment ℝ (L 0) (L (e : Plane)) from
      image_segment ℝ L.toLinearMap.toAffineMap _ _, map_zero, hLe, segment_eq_horizontalUnitSegment]
  have hRestore := horizontalUnitRemainder_add_unit hCompact hConv hWidth
  have hSplit : K = K' + segment ℝ 0 (e : Plane) := by
    apply L.injective.image_injective
    rw [Set.image_add L, hRestR, hImageSeg, hRestore]
  obtain ⟨a, ha, _⟩ := hPoints
  have hRestNonempty : rest.Nonempty := by
    by_contra hEmpty
    have hh : K' = ∅ := by
      change latticeGeneratorHull rest = ∅
      rw [Finset.not_nonempty_iff_eq_empty.mp hEmpty]
      simp [latticeGeneratorHull]
    have hA : (a : Plane) ∈ K := mem_latticeGeneratorHull ha
    rw [hSplit, hh, empty_add] at hA
    exact hA
  refine ⟨e, rest, he, hRestNonempty, hSplit, ?_, ?_⟩
  · intro p hp
    apply (hMemRest _).mpr
    have hSymC (q : ℝ × ℝ) (hq : q ∈ C) : L (d : Plane) - q ∈ C := by
      obtain ⟨v, hv, rfl⟩ := hq
      exact ⟨(d : Plane) - v, hSym v hv, map_sub L _ _⟩
    have h := horizontalUnitRemainder_centrallySymmetric (L (d : Plane)) hSymC (L p) ((hMemRest p).mp hp)
    simpa only [Submodule.coe_sub, map_sub, hLe] using h
  · apply Set.ncard_lt_ncard ?_ (finite_latticeGeneratorHullPoints points)
    apply Set.ssubset_iff_subset_ne.mpr
    have hSub : latticeGeneratorHullPoints rest ⊆ latticeGeneratorHullPoints points := by
      intro z hz
      obtain ⟨w, hw, hEq⟩ := ((hMemRest (z : Plane)).mp hz).1
      change (z : Plane) ∈ K
      exact L.injective hEq ▸ hw
    refine ⟨hSub, ?_⟩
    let F := (LinearMap.fst ℝ ℝ ℝ).comp L.toLinearMap
    obtain ⟨z, hz, hMax⟩ := Finset.exists_max_image points (fun w : lattice basis => F (w : Plane)) ⟨a, ha⟩
    have hB : ∀ p ∈ K, F p ≤ F (z : Plane) :=
      convexHull_min (fun p ⟨w, hw, hEq⟩ => hEq ▸ hMax w hw) ((convex_Iic _).linear_preimage F)
    have hzK : z ∈ latticeGeneratorHullPoints points := mem_latticeGeneratorHull hz
    intro hEq
    have hz' : z ∈ latticeGeneratorHullPoints rest := hEq.symm ▸ hzK
    have hStep := ((hMemRest (z : Plane)).mp hz').2
    obtain ⟨p, hp, hpEq⟩ := hStep
    have hp' : p = (z : Plane) + e := by
      apply L.injective
      rwa [map_add, hLe]
    have h := hB p hp
    rw [hp', map_add] at h
    have hFe : F (e : Plane) = 1 := by
      change (L (e : Plane)).1 = 1
      rw [hLe]
    rw [hFe] at h
    linarith

end MinMax.FlatTorus
