import MinMax.VolumeSpectrum.UnitGridFaces
import MinMax.VolumeSpectrum.ClosedBallCellExtension
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# Continuous attachment of unit grid cells

The closed-ball extension theorem applies simultaneously to all faces of
a fixed dimension. The chart uses that dimension for the parameter cube
even when individual faces have different active coordinates.
-/

namespace MinMax

open Metric Set

private theorem unitCube_reindex_mem {J K : Type*} [Fintype J] [Fintype K]
    (e : K ≃ J) (x : J → ℝ) :
    x ∈ closedBall (0 : J → ℝ) 1 ↔ (fun k => x (e k)) ∈ closedBall (0 : K → ℝ) 1 := by
  rw [closedBall_pi_real_zero_one, closedBall_pi_real_zero_one]
  exact e.surjective.forall

private theorem unitSphere_reindex_mem {J K : Type*} [Fintype J] [Fintype K]
    (e : K ≃ J) (x : J → ℝ) :
    x ∈ sphere (0 : J → ℝ) 1 ↔ (fun k => x (e k)) ∈ sphere (0 : K → ℝ) 1 := by
  rw [sphere_pi_real_zero_one, sphere_pi_real_zero_one]
  exact and_congr e.surjective.forall e.surjective.exists

namespace UnitGridFace

variable {ι : Type*} [DecidableEq ι]

/-- Reindex a grid-face chart by a fixed standard coordinate set of
the same cardinality. -/
noncomputable def chartFin (f : UnitGridFace ι) {d : ℕ} (hd : f.active.card = d) :
    closedBall (0 : Fin d → ℝ) 1 ≃ₜ f.carrier := by
  let e := Fintype.equivFinOfCardEq ((Fintype.card_coe f.active).trans hd)
  let u := (Homeomorph.piCongrLeft (Y := fun _ : Fin d => ℝ) e).symm
  exact (u.subtype (fun x => unitCube_reindex_mem e x)).trans f.chart

/-- The reindexed chart carries the unit sphere to the grid boundary. -/
theorem chartFin_mem_boundary_iff (f : UnitGridFace ι) {d : ℕ} (hd : f.active.card = d)
    (t : closedBall (0 : Fin d → ℝ) 1) :
    (f.chartFin hd t).val ∈ f.boundary ↔ t.val ∈ sphere (0 : Fin d → ℝ) 1 := by
  let e := Fintype.equivFinOfCardEq ((Fintype.card_coe f.active).trans hd)
  let u := (Homeomorph.piCongrLeft (Y := fun _ : Fin d => ℝ) e).symm
  let U := u.subtype (fun x => unitCube_reindex_mem e x)
  change (f.chart (U t)).val ∈ f.boundary ↔ _
  rw [f.chart_mem_boundary_iff]
  exact (unitSphere_reindex_mem e t.val).symm

/-- A uniform ball extension gives a uniform extension across a finite
layer of unit grid faces of the same positive dimension. -/
theorem exists_paste_finite_grid_faces_of_fixed_extension
    {I Y : Type*} [Finite I] [PseudoMetricSpace Y] {d : ℕ}
    (face : I → UnitGridFace ι) (hDim : ∀ i, (face i).active.card = d + 1)
    (hDistinct : Function.Injective face) (perimeter : Y → ℝ) (ε : ℝ)
    {δ : ℝ} (hExtension : ∀ (a : Y) (b : C(sphere (0 : Fin (d + 1) → ℝ) 1, Y)),
      (∀ t, dist a (b t) ≤ δ) →
      ∃ p : C(closedBall (0 : Fin (d + 1) → ℝ) 1, Y),
        p ⟨0, mem_closedBall_self zero_le_one⟩ = a ∧
        (∀ x : sphere (0 : Fin (d + 1) → ℝ) 1, p ⟨x.val, sphere_subset_closedBall x.property⟩ = b x) ∧
        ∀ x, dist a (p x) ≤ ε ∧ perimeter (p x) ≤ perimeter a + ε) :
    ∀ {S : Set (ι → ℝ)}, IsClosed S →
      ∀ (hBoundary : ∀ i, (face i).boundary ⊆ S)
        (_ : ∀ i, S ∩ (face i).carrier ⊆ (face i).boundary)
        (a : I → Y) (b : C(S, Y)),
        (∀ i (t : (face i).boundary),
          dist (a i) (b ⟨t.val, hBoundary i t.property⟩) ≤ δ) →
        ∃ F : C((S ∪ ⋃ i, (face i).carrier : Set (ι → ℝ)), Y),
          (∀ x : S, F ⟨x.val, Or.inl x.property⟩ = b x) ∧
          ∀ i (x : (face i).carrier),
            dist (a i) (F ⟨x.val, Or.inr (mem_iUnion.mpr ⟨i, x.property⟩)⟩) ≤ ε ∧
            perimeter (F ⟨x.val, Or.inr (mem_iUnion.mpr ⟨i, x.property⟩)⟩) ≤ perimeter (a i) + ε := by
  intro S hS hBoundary hOverlap a b hNear
  have hPaste := exists_paste_finite_closed_ball_cells_of_fixed_extension
    (J := I) (X := ι → ℝ) perimeter ε hExtension (A := S) (B := fun i => (face i).carrier)
  let e (i : I) := (face i).chartFin (hDim i)
  let j (t : sphere (0 : Fin (d + 1) → ℝ) 1) :
      closedBall (0 : Fin (d + 1) → ℝ) 1 :=
    ⟨t.val, sphere_subset_closedBall t.property⟩
  have hSphere (i : I) (s : sphere (0 : Fin (d + 1) → ℝ) 1) :
      (e i (j s)).val ∈ (face i).boundary :=
    ((face i).chartFin_mem_boundary_iff (hDim i) (j s)).mpr s.property
  refine hPaste hS (fun i => (face i).isClosed_carrier) (fun i k hik => ?_) e
    (fun i s => hBoundary i (hSphere i s)) (fun i x hx hx' => ?_) a b
    (fun i s => hNear i ⟨(e i (j s)).val, hSphere i s⟩)
  · exact ((face i).inter_carrier_subset_boundary_of_card_le
      (fun he => hik (hDistinct he)) (by rw [hDim i, hDim k])).trans (hBoundary i)
  · let q := (e i).symm ⟨x, hx'⟩
    have hq : e i q = ⟨x, hx'⟩ := (e i).apply_symm_apply _
    have hb : (e i q).val ∈ (face i).boundary := by rw [hq]; exact hOverlap i ⟨hx, hx'⟩
    let s : sphere (0 : Fin (d + 1) → ℝ) 1 :=
      ⟨q.val, ((face i).chartFin_mem_boundary_iff (hDim i) q).mp hb⟩
    exact ⟨s, congrArg Subtype.val hq⟩

/-- Choose the common attachment threshold from the local ball extension. -/
theorem exists_paste_finite_grid_faces_of_extension
    {I Y : Type*} [Finite I] [PseudoMetricSpace Y] {d : ℕ}
    (face : I → UnitGridFace ι) (hDim : ∀ i, (face i).active.card = d + 1)
    (hDistinct : Function.Injective face) (perimeter : Y → ℝ) (ε : ℝ)
    (hExtension : ∃ δ > 0, ∀ (a : Y) (b : C(sphere (0 : Fin (d + 1) → ℝ) 1, Y)),
      (∀ t, dist a (b t) ≤ δ) →
      ∃ p : C(closedBall (0 : Fin (d + 1) → ℝ) 1, Y),
        p ⟨0, mem_closedBall_self zero_le_one⟩ = a ∧
        (∀ x : sphere (0 : Fin (d + 1) → ℝ) 1, p ⟨x.val, sphere_subset_closedBall x.property⟩ = b x) ∧
        ∀ x, dist a (p x) ≤ ε ∧ perimeter (p x) ≤ perimeter a + ε) :
    ∃ δ > 0, ∀ {S : Set (ι → ℝ)}, IsClosed S →
      ∀ (hBoundary : ∀ i, (face i).boundary ⊆ S)
        (_ : ∀ i, S ∩ (face i).carrier ⊆ (face i).boundary)
        (a : I → Y) (b : C(S, Y)),
        (∀ i (t : (face i).boundary),
          dist (a i) (b ⟨t.val, hBoundary i t.property⟩) ≤ δ) →
        ∃ F : C((S ∪ ⋃ i, (face i).carrier : Set (ι → ℝ)), Y),
          (∀ x : S, F ⟨x.val, Or.inl x.property⟩ = b x) ∧
          ∀ i (x : (face i).carrier),
            dist (a i) (F ⟨x.val, Or.inr (mem_iUnion.mpr ⟨i, x.property⟩)⟩) ≤ ε ∧
            perimeter (F ⟨x.val, Or.inr (mem_iUnion.mpr ⟨i, x.property⟩)⟩) ≤ perimeter (a i) + ε := by
  obtain ⟨δ, hδ, hExtend⟩ := hExtension
  exact ⟨δ, hδ, exists_paste_finite_grid_faces_of_fixed_extension face hDim hDistinct perimeter ε hExtend⟩


end UnitGridFace

end MinMax
