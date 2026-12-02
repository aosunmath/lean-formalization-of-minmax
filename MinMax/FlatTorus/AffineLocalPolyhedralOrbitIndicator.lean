import MinMax.FlatTorus.AffineLocalOrbitSector
import MinMax.FlatTorus.TorusPolyhedralIndicatorSets
import MinMax.FlatTorus.TorusProjectedHalfspaceDensities

/-! # Polyhedral indicators for affine torus orbit sectors -/

namespace MinMax.FlatTorus

open MeasureTheory Metric Set
open scoped Pointwise

variable {basis : LatticeBasis}

private theorem hasPolyhedralIndicator_projected_translate_inter_gt
    (o : Plane) (lines : List ((Plane →L[ℝ] ℝ) × ℝ)) (hNormal : ∀ l ∈ lines, l.1 ≠ 0)
    (hBound : Bornology.IsBounded {x : Plane | ∀ l ∈ lines, l.2 < l.1 x}) :
    HasPolyhedralIndicator ((fun x : Plane => ((o + x : Plane) : Torus basis)) ''
      {x : Plane | ∀ l ∈ lines, l.2 < l.1 x}) := by
  let E : Set Plane := {x : Plane | ∀ l ∈ lines, l.2 < l.1 x}
  let shifted := lines.map fun l => (-l.1, -l.2 - l.1 o)
  let F : Set Plane := {x : Plane | ∀ l ∈ shifted, l.1 x < l.2}
  have hNormal' (l) (hl : l ∈ shifted) : l.1 ≠ 0 := by
    obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hl
    exact neg_ne_zero.mpr (hNormal k hk)
  have hF : F = (fun x : Plane => o + x) '' E := by
    ext x
    have hEq : x ∈ F ↔ x - o ∈ E := by
      change (∀ l ∈ shifted, l.1 x < l.2) ↔ ∀ l ∈ lines, l.2 < l.1 (x - o)
      simp only [shifted, List.forall_mem_map, neg_apply, map_sub]
      constructor <;> intro h l hl <;> have h' := h l hl <;> linarith
    rw [hEq]
    constructor
    · exact fun h => ⟨x - o, h, by abel⟩
    · rintro ⟨y, hy, rfl⟩
      simpa only [add_sub_cancel_left] using hy
  have hBound' : Bornology.IsBounded F := hF ▸ (isometry_add_left o).lipschitzWith.isBounded_image hBound
  have h := exists_polyhedralDensity_indicator_projected_inter_lt (basis := basis) shifted hNormal' hBound'
  change HasPolyhedralIndicator ((fun x : Plane => (x : Torus basis)) '' F) at h
  rwa [hF, image_image] at h

namespace AffineTorusAction

variable {G : Type*} [Group G] [Finite G] (A : AffineTorusAction G basis)

private theorem planarInvariantBoxFunctional_ne_zero {H : Type*} [Group H]
    (L : H →* (Plane ≃ₗᵢ[ℝ] Plane)) (h : H) (i : Fin 2) (ε : Bool) :
    planarInvariantBoxFunctional L h i ε ≠ 0 := by
  intro hZero
  have hEval := congrArg (fun f : Plane →L[ℝ] ℝ => f ((L h).symm (coordinateVector i))) hZero
  cases ε <;> simp [planarInvariantBoxFunctional, coordinateVector] at hEval

/-- Every orbit has an invariant open neighborhood with a polyhedral sector.
The affine images of the sector are disjoint and cover the neighborhood
almost everywhere. -/
theorem exists_local_affineOrbit_polyhedralIndicator
    (hEffective : ∀ g : G, A.linear g = 1 → A.translation g = 0 → g = 1) (q : Torus basis) :
    letI := A.torusMulAction
    ∃ S Q : Set (Torus basis), MeasurableSet S ∧ HasPolyhedralIndicator S ∧ HasPolyhedralIndicator Q ∧
      IsOpen Q ∧ q ∈ Q ∧ S ⊆ Q ∧ (∀ (g : G) (x : Torus basis), g • x ∈ Q ↔ x ∈ Q) ∧
      Pairwise (fun g h : G => Disjoint (g • S) (h • S)) ∧
      (⋃ g : G, g • S) =ᵐ[latticeArea basis] Q := by
  classical
  let _ := A.torusMulAction
  let _ := Fintype.ofFinite G
  obtain ⟨o, rfl⟩ := QuotientAddGroup.mk_surjective q
  let H := MulAction.stabilizer G (o : Torus basis)
  let L := A.linear.comp H.subtype
  let _ := Fintype.ofFinite H
  let _ := Fintype.ofFinite {g : H // g ≠ 1}
  obtain ⟨R, hR, ξ, hξ, hSector⟩ := A.exists_local_affineOrbitBoxSector hEffective o
  let r := R / 3
  have hr : 0 < r := by positivity
  have hrR : 2 * r < R := by dsimp [r]; linarith
  let p (x : Plane) := ((o + x : Plane) : Torus basis)
  let B := planarInvariantBox L r
  let D := B ∩ ⋂ g : {g : H // g ≠ 1}, {x | 0 < ξ g.val x}
  let S := p '' D
  let Q := ⋃ g : G, g • (p '' B)
  obtain ⟨_, hSM, hPair, hCover⟩ := hSector r hrR
  let boxLines := (Finset.univ : Finset (H × Fin 2 × Bool)).toList.map fun i =>
    (planarInvariantBoxFunctional L i.1 i.2.1 i.2.2, -r)
  let sectorLines := (Finset.univ : Finset {g : H // g ≠ 1}).toList.map fun g => (ξ g.val, (0 : ℝ))
  have hBox : B = {x : Plane | ∀ l ∈ boxLines, l.2 < l.1 x} := by
    ext x
    simp only [B, planarInvariantBox, mem_iInter, mem_ofPred_eq, boxLines,
      List.forall_mem_map, Finset.mem_toList, Finset.mem_univ, true_implies, Prod.forall]
  have hD : D = {x : Plane | ∀ l ∈ boxLines ++ sectorLines, l.2 < l.1 x} := by
    ext x
    simp only [D, mem_inter_iff, hBox, mem_ofPred_eq, List.forall_mem_append, sectorLines,
      List.forall_mem_map, Finset.mem_toList, Finset.mem_univ, true_implies, mem_iInter]
  have hBN (l) (hl : l ∈ boxLines) : l.1 ≠ 0 := by
    obtain ⟨⟨g, i, ε⟩, _, rfl⟩ := List.mem_map.mp hl
    exact planarInvariantBoxFunctional_ne_zero L g i ε
  have hSN (l) (hl : l ∈ sectorLines) : l.1 ≠ 0 := by
    obtain ⟨g, _, rfl⟩ := List.mem_map.mp hl
    exact hξ g.val g.property
  have hBB : Bornology.IsBounded B := isBounded_ball.subset (planarInvariantBox_subset_ball L r)
  have hPB : HasPolyhedralIndicator (p '' B) := by
    rw [hBox]
    exact hasPolyhedralIndicator_projected_translate_inter_gt o boxLines hBN (hBox ▸ hBB)
  have hPS : HasPolyhedralIndicator S := by
    change HasPolyhedralIndicator (p '' D)
    rw [hD]
    exact hasPolyhedralIndicator_projected_translate_inter_gt o _ (fun l hl =>
      (List.mem_append.mp hl).elim (hBN l) (hSN l)) (hD ▸ hBB.subset inter_subset_left)
  have hPQ : HasPolyhedralIndicator Q := by
    simpa only [Q, Finset.mem_univ, iUnion_true] using
      HasPolyhedralIndicator.biUnion_finset Finset.univ (fun g : G => g • (p '' B))
        (fun g _ => A.hasPolyhedralIndicator_smul g hPB)
  have hImageOpen : IsOpen (p '' B) := by
    have ho := (Homeomorph.addLeft o).isOpenMap B (isOpen_planarInvariantBox L r)
    have hp : IsOpen ((fun x : Plane => (x : Torus basis)) '' ((fun x : Plane => o + x) '' B)) :=
      QuotientAddGroup.isOpenMap_coe _ ho
    simpa only [image_image] using hp
  have hQOpen : IsOpen Q := isOpen_iUnion fun g => (A.smulHomeomorph g).isOpenMap _ hImageOpen
  have hBQ : p '' B ⊆ Q := by
    intro x hx
    exact mem_iUnion.mpr ⟨1, by simpa using hx⟩
  have hQMem : (o : Torus basis) ∈ Q := hBQ ⟨0,
    ball_subset_planarInvariantBox L r (mem_ball_self hr), by simp [p]⟩
  have hQMove (g : G) {x : Torus basis} (hx : x ∈ Q) : g • x ∈ Q := by
    obtain ⟨h, y, hy, rfl⟩ := mem_iUnion.mp hx
    exact mem_iUnion.mpr ⟨g * h, y, hy, mul_smul _ _ _⟩
  refine ⟨S, Q, hSM, hPS, hPQ, hQOpen, hQMem, (image_mono inter_subset_left).trans hBQ, ?_, hPair, hCover⟩
  exact fun g x => ⟨fun h => by simpa only [inv_smul_smul] using hQMove g⁻¹ h, hQMove g⟩

end AffineTorusAction

end MinMax.FlatTorus
