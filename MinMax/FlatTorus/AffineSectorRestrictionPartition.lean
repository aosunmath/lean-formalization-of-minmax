import MinMax.FlatTorus.AffineFiniteOrbitPartition
import MinMax.FlatTorus.AffineLocalOrbitSector
import MinMax.FlatTorus.PlanarRestrictionBounds
import MinMax.FlatTorus.TorusSquareTraceTransfer

/-!
# Bounded orbit partitions from planar halfspace traces

The invariant box and its sector are both finite intersections of affine
halfspaces. Transfer their fixed-cut estimates through the local torus
chart, then disjoint a finite invariant cover.
-/

namespace MinMax.FlatTorus.AffineTorusAction

open Filter MeasureTheory Metric Set
open scoped Pointwise

variable {G : Type*} [Group G] [Finite G] {basis : LatticeBasis} (A : AffineTorusAction G basis)

set_option maxHeartbeats 1500000 in
/-- An affine halfspace trace bound gives arbitrarily small orbit patches
with fixed restriction bounds for every effective finite affine action. -/
theorem exists_finite_affineOrbitPartition_of_halfspace_trace
    (hEffective : ∀ g : G, A.linear g = 1 → A.translation g = 0 → g = 1)
    (hTrace : ∀ (ξ : Plane →L[ℝ] ℝ) (a : ℝ),
      HasNonnegativePlanarRestrictionBound ({x | a < ξ x} : Set Plane)
        (measurableSet_lt measurable_const ξ.continuous.measurable))
    {r : ℝ} (hr : 0 < r) :
    letI := A.torusMulAction
    ∃ N > 0, ∃ (o : Fin N → Plane) (S : Fin N → Set (Torus basis)) (hS : ∀ i, MeasurableSet (S i)),
      (∀ i, S i ⊆ (fun p : Plane => (p : Torus basis)) '' planarDyadicSquare (o i) r ∧
        HasTorusIndicatorRestrictionBound (S i) (hS i)) ∧
      Pairwise (fun gh ij : Fin N × G => Disjoint (gh.2 • S gh.1) (ij.2 • S ij.1)) ∧
      (⋃ i, ⋃ g : G, g • S i) =ᵐ[latticeArea basis] univ := by
  classical
  let _ := A.torusMulAction
  let π (x : Plane) := (x : Torus basis)
  obtain ⟨R₀, hR₀, hTransfer⟩ := exists_uniform_torusIndicatorRestrictionBound_of_planar_trace basis
  apply A.exists_finite_affineOrbitPartition_of_local_restriction_bounds r
  intro q
  obtain ⟨o, rfl⟩ := QuotientAddGroup.mk_surjective q
  let H := MulAction.stabilizer G (π o)
  let L := A.linear.comp H.subtype
  obtain ⟨R, hR, ξ, _, hSector⟩ := A.exists_local_affineOrbitBoxSector hEffective o
  let s := min (r / 3) (min (R / 3) (R₀ / 3))
  have hsPos : 0 < s := lt_min (by positivity) (lt_min (by positivity) (by positivity))
  have hsR : 2 * s < R := by
    have h : s ≤ R / 3 := (min_le_right _ _).trans (min_le_left _ _)
    linarith
  have hsR₀ : 2 * s < R₀ := by
    have h : s ≤ R₀ / 3 := (min_le_right _ _).trans (min_le_right _ _)
    linarith
  have hsr : 2 * s ≤ r := by
    have h : s ≤ r / 3 := min_le_left _ _
    linarith
  let B := planarInvariantBox L s
  let W := ⋂ g : {g : H // g ≠ 1}, {x | 0 < ξ g.val x}
  let D := B ∩ W
  let p (x : Plane) := π (o + x)
  let S := p '' D
  let Q := ⋃ g : G, g • (p '' B)
  obtain ⟨hD, hS, hPair, hCover⟩ := hSector s hsR
  have hImageOpen : IsOpen (p '' B) := by
    have hT : IsOpen ((fun x : Plane => o + x) '' B) :=
      (Homeomorph.addLeft o).isOpenMap _ (isOpen_planarInvariantBox L s)
    have hTp : IsOpen (π '' ((fun x : Plane => o + x) '' B)) :=
      QuotientAddGroup.isOpenMap_coe _ hT
    simpa only [image_image] using hTp
  have hQOpen : IsOpen Q :=
    isOpen_iUnion fun g => (A.smulHomeomorph g).isOpenMap _ hImageOpen
  have hQMem : π o ∈ Q := by
    refine mem_iUnion.mpr ⟨1, p 0, ⟨0, ball_subset_planarInvariantBox L s (mem_ball_self hsPos), rfl⟩, ?_⟩
    change (1 : G) • π (o + 0) = π o
    rw [one_smul, add_zero]
  have hQMove (g : G) {x : Torus basis} (hx : x ∈ Q) : g • x ∈ Q := by
    obtain ⟨h, y, hy, rfl⟩ := mem_iUnion.mp hx
    exact mem_iUnion.mpr ⟨g * h, y, hy, mul_smul _ _ _⟩
  have hQInv (g : G) (x : Torus basis) : g • x ∈ Q ↔ x ∈ Q :=
    ⟨fun h => by simpa only [inv_smul_smul] using hQMove g⁻¹ h, hQMove g⟩
  let o' := o - s • (coordinateVector 0 + coordinateVector 1)
  have hSquare : S ⊆ π '' planarDyadicSquare o' r := by
    rintro q ⟨v, hv, rfl⟩
    refine ⟨o + v, fun i => ?_, rfl⟩
    have hOne : L 1 v = v := by rw [map_one]; rfl
    have hCoord := (mem_planarInvariantBox_iff L s v).mp hv.1 1 i
    rw [hOne] at hCoord
    obtain ⟨hlo, hhi⟩ := abs_lt.mp hCoord
    have hUnits : (coordinateVector 0 + coordinateVector 1) i = 1 := by
      fin_cases i <;> simp [coordinateVector, PiLp.add_apply]
    change o' i ≤ (o + v) i ∧ (o + v) i < o' i + r
    simp only [o', PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, hUnits, smul_eq_mul, mul_one]
    exact ⟨by linarith, by linarith⟩
  let t (x : Plane) := x - o
  have ht : Measurable t := (continuous_id.sub continuous_const).measurable
  have hHalf (l : Plane →L[ℝ] ℝ) (a : ℝ) :
      HasNonnegativePlanarRestrictionBound (t ⁻¹' {x | a < l x})
        ((measurableSet_lt measurable_const l.continuous.measurable).preimage ht) := by
    refine (hTrace l (a + l o)).congr ?_
    ext x
    change a + l o < l x ↔ a < l (x - o)
    rw [map_sub]
    exact lt_sub_iff_add_lt.symm
  have hBoxTrace : HasNonnegativePlanarRestrictionBound (t ⁻¹' B)
      ((measurableSet_planarInvariantBox L s).preimage ht) := by
    have h := HasNonnegativePlanarRestrictionBound.iInter _ _ (fun g : H =>
      HasNonnegativePlanarRestrictionBound.iInter _ _ (fun i : Fin 2 =>
        HasNonnegativePlanarRestrictionBound.iInter _ _ (fun z : Bool =>
          hHalf (planarInvariantBoxFunctional L g i z) (-s))))
    refine h.congr ?_
    ext x
    simp only [B, planarInvariantBox, mem_iInter, mem_preimage]
  have hWTrace : HasNonnegativePlanarRestrictionBound (t ⁻¹' W)
      ((MeasurableSet.iInter fun g : {g : H // g ≠ 1} =>
        measurableSet_lt measurable_const (ξ g.val).continuous.measurable).preimage ht) := by
    have h := HasNonnegativePlanarRestrictionBound.iInter _ _
      (fun g : {g : H // g ≠ 1} => hHalf (ξ g.val) 0)
    refine h.congr ?_
    ext x
    simp only [W, mem_iInter, mem_preimage]
  let E := t ⁻¹' D
  have hE : MeasurableSet E := hD.preimage ht
  have hEBound : HasNonnegativePlanarRestrictionBound E hE := hBoxTrace.inter hWTrace
  have hER : E ⊆ ball o R₀ := by
    intro x hx
    have hx' : t x ∈ B := hx.1
    have hNear := (mem_ball.mp (planarInvariantBox_subset_ball L s hx')).trans hsR₀
    simpa only [mem_ball, dist_eq_norm, t, sub_zero] using hNear
  have hEq : π '' E = S := by
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact ⟨t y, hy, congrArg π (by dsimp [t]; abel)⟩
    · rintro ⟨y, hy, rfl⟩
      refine ⟨o + y, ?_, rfl⟩
      change o + y - o ∈ D
      simpa only [add_sub_cancel_left] using hy
  obtain ⟨C, D', hC, hD', hCut⟩ := hEBound
  have hSB : HasTorusIndicatorRestrictionBound S hS :=
    (hTransfer o E hE hER (fun _ => ⟨C, D', hC, hD', fun v U _ hU hVal _ =>
      hCut v U hU (hVal.mono fun _ h => h.1)⟩)).congr hEq
  exact ⟨o', S, Q, hS, hQOpen, hQMem, hQInv, hSquare, hSB, hPair, hCover⟩

end MinMax.FlatTorus.AffineTorusAction
