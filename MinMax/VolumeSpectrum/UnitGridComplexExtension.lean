import MinMax.VolumeSpectrum.UnitGridCellAttachment

/-!
# Continuous realization on finite unit-grid complexes

Extend over the skeleta with successively chosen tolerances. A bound on
the distance between the anchors of each incident face and coordinate
face suffices, and values at vertices are preserved.
-/

namespace MinMax

open Metric Set

/-- A finite collection of unit grid faces containing all their coordinate faces. -/
structure UnitGridComplex (ι : Type*) [DecidableEq ι] where
  faces : Set (UnitGridFace ι)
  finite_faces : faces.Finite
  fix_mem {f i} : f ∈ faces → i ∈ f.active → ∀ upper, f.fixCoordinate i upper ∈ faces

namespace UnitGridComplex

variable {ι : Type*} [DecidableEq ι] (K : UnitGridComplex ι)

/-- The carriers of all faces of dimension at most `n`. -/
def skeleton (n : ℕ) : Set (ι → ℝ) :=
  ⋃ f : {f : UnitGridFace ι // f ∈ K.faces ∧ f.active.card ≤ n}, f.val.carrier

theorem mem_skeleton_iff {n : ℕ} {x : ι → ℝ} :
    x ∈ K.skeleton n ↔ ∃ f ∈ K.faces, f.active.card ≤ n ∧ x ∈ f.carrier := by
  constructor
  · intro hx
    obtain ⟨f, hf⟩ := mem_iUnion.mp hx
    exact ⟨f.val, f.property.1, f.property.2, hf⟩
  · rintro ⟨f, hf, hd, hx⟩
    exact mem_iUnion.mpr ⟨⟨f, hf, hd⟩, hx⟩

theorem carrier_subset_skeleton {n : ℕ} {f : UnitGridFace ι}
    (hf : f ∈ K.faces) (hd : f.active.card ≤ n) :
    f.carrier ⊆ K.skeleton n :=
  fun _ hx => K.mem_skeleton_iff.mpr ⟨f, hf, hd, hx⟩

theorem isClosed_skeleton (n : ℕ) : IsClosed (K.skeleton n) := by
  classical
  let _ : Fintype {f : UnitGridFace ι // f ∈ K.faces ∧ f.active.card ≤ n} :=
    (K.finite_faces.subset (t := {f : UnitGridFace ι | f ∈ K.faces ∧ f.active.card ≤ n})
    fun _ hf => hf.1).fintype
  exact isClosed_iUnion_of_finite fun f => f.val.isClosed_carrier

theorem isCompact_skeleton (n : ℕ) : IsCompact (K.skeleton n) := by
  classical
  let _ : Fintype {f : UnitGridFace ι // f ∈ K.faces ∧ f.active.card ≤ n} :=
    (K.finite_faces.subset (t := {f : UnitGridFace ι | f ∈ K.faces ∧ f.active.card ≤ n})
    fun _ hf => hf.1).fintype
  exact isCompact_iUnion fun f => f.val.isCompact_carrier

private theorem skeleton_succ (n : ℕ) : K.skeleton (n + 1) =
    K.skeleton n ∪ ⋃ f : {f : UnitGridFace ι // f ∈ K.faces ∧ f.active.card = n + 1}, f.val.carrier := by
  ext x
  constructor
  · intro hx
    obtain ⟨f, hf, hDim, hxf⟩ := K.mem_skeleton_iff.mp hx
    by_cases h : f.active.card ≤ n
    · exact Or.inl (K.carrier_subset_skeleton hf h hxf)
    · exact Or.inr (mem_iUnion.mpr ⟨⟨f, hf, by omega⟩, hxf⟩)
  · rintro (hx | hx)
    · obtain ⟨f, hf, hDim, hxf⟩ := K.mem_skeleton_iff.mp hx
      exact K.carrier_subset_skeleton hf (hDim.trans (Nat.le_succ n)) hxf
    · obtain ⟨f, hf⟩ := mem_iUnion.mp hx
      exact K.carrier_subset_skeleton f.property.1 f.property.2.le hf

private theorem boundary_subset_skeleton {n : ℕ} {f : UnitGridFace ι} (hf : f ∈ K.faces)
    (hn : f.active.card = n + 1) : f.boundary ⊆ K.skeleton n := by
  intro x hx
  rw [f.boundary_eq_iUnion_fixCoordinate] at hx
  obtain ⟨i, hi⟩ := mem_iUnion.mp hx
  obtain ⟨hi', hi''⟩ := mem_iUnion.mp hi
  obtain ⟨upper, hxu⟩ := mem_iUnion.mp hi''
  refine K.carrier_subset_skeleton (K.fix_mem hf hi' upper) ?_ hxu
  change (f.active.erase i).card ≤ n
  rw [Finset.card_erase_of_mem hi', hn]
  omega

set_option maxHeartbeats 1800000 in
/-- Finite cubical interpolation from uniform ball extensions. With
sufficiently close incident anchors, there is a continuous map on the
requested skeleton that fixes its prescribed vertex values and has the
prescribed distance and perimeter bounds on each face. -/
theorem exists_continuous_extension_of_small_grid_steps_uniform
    {Y : Type*} [PseudoMetricSpace Y] (perimeter : Y → ℝ)
    (hExtend : ∀ (d : ℕ) {ε : ℝ}, 0 < ε →
      ∃ δ > 0, ∀ (a : Y) (b : C(sphere (0 : Fin (d + 1) → ℝ) 1, Y)),
        (∀ t, dist a (b t) ≤ δ) →
        ∃ p : C(closedBall (0 : Fin (d + 1) → ℝ) 1, Y),
          p ⟨0, mem_closedBall_self zero_le_one⟩ = a ∧
          (∀ t : sphere (0 : Fin (d + 1) → ℝ) 1, p ⟨t.val, sphere_subset_closedBall t.property⟩ = b t) ∧
          ∀ t, dist a (p t) ≤ ε ∧ perimeter (p t) ≤ perimeter a + ε)
    (n : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ (K : UnitGridComplex ι) (a : UnitGridFace ι → Y),
      (∀ f ∈ K.faces, ∀ i ∈ f.active, ∀ upper : Bool,
        dist (a f) (a (f.fixCoordinate i upper)) ≤ δ) →
      ∃ F : C(K.skeleton n, Y),
        (∀ f (hf : f ∈ K.faces) (hDim : f.active.card = 0) (x : f.carrier),
          F ⟨x.val, K.carrier_subset_skeleton hf (hDim.trans_le (Nat.zero_le n)) x.property⟩ = a f) ∧
        ∀ f (hf : f ∈ K.faces) (hDim : f.active.card ≤ n) (x : f.carrier),
          dist (a f) (F ⟨x.val, K.carrier_subset_skeleton hf hDim x.property⟩) ≤ ε ∧
          perimeter (F ⟨x.val, K.carrier_subset_skeleton hf hDim x.property⟩) ≤ perimeter (a f) + ε := by
  classical
  induction n generalizing ε with
  | zero =>
    refine ⟨1, zero_lt_one, fun K a _ => ?_⟩
    let I := {f : UnitGridFace ι // f ∈ K.faces ∧ f.active.card ≤ 0}
    let _ : Fintype I := (K.finite_faces.subset fun _ (hf : _ ∧ _) => hf.1).fintype
    let b (f : I) : C(f.val.carrier, Y) := ContinuousMap.const _ (a f.val)
    have hAgree (f g : I) (x : ι → ℝ) (hx : x ∈ f.val.carrier) (hy : x ∈ g.val.carrier) :
        b f ⟨x, hx⟩ = b g ⟨x, hy⟩ := by
      by_cases h : f.val = g.val
      · change a f.val = a g.val
        rw [h]
      · exact False.elim (by
          have hDim : g.val.active.card ≤ f.val.active.card := g.property.2.trans (Nat.zero_le _)
          have hB := f.val.inter_carrier_subset_boundary_of_card_le h hDim ⟨hx, hy⟩
          obtain ⟨_, i, hi, _⟩ := hB
          have hPos := Finset.card_pos.mpr ⟨i, hi⟩
          exact (not_lt_of_ge f.property.2 hPos))
    obtain ⟨F, hF, _⟩ := exists_continuous_glue_finite_closed_cover (fun f : I => f.val.carrier)
      (fun f => f.val.isClosed_carrier) b hAgree
    refine ⟨F, fun f hf hd x => hF ⟨f, hf, hd.le⟩ x, fun f hf hd x => ?_⟩
    have hEq : F ⟨x.val, K.carrier_subset_skeleton hf hd x.property⟩ = a f := hF ⟨f, hf, hd⟩ x
    exact ⟨(congrArg (dist (a f)) hEq).trans_le (by simpa using hε.le),
      (congrArg perimeter hEq).trans_le (le_add_of_nonneg_right hε.le)⟩
  | succ n ih =>
    obtain ⟨τ, hτ, hExtend'⟩ := hExtend n hε
    let e := min ε (τ / 2)
    have he : 0 < e := lt_min hε (half_pos hτ)
    obtain ⟨σ, hσ, hRec⟩ := ih he
    refine ⟨min σ (τ / 2), lt_min hσ (half_pos hτ), fun K a hStep => ?_⟩
    let I := {f : UnitGridFace ι // f ∈ K.faces ∧ f.active.card = n + 1}
    let _ : Fintype I := (K.finite_faces.subset fun _ (hf : _ ∧ _) => hf.1).fintype
    have hPaste := UnitGridFace.exists_paste_finite_grid_faces_of_fixed_extension
      (fun f : I => f.val) (fun f => f.property.2) Subtype.val_injective perimeter ε hExtend'
      (S := K.skeleton n)
    obtain ⟨b, hVertex, hb⟩ := hRec K a fun f hf i hi upper =>
      (hStep f hf i hi upper).trans (min_le_left _ _)
    have hBoundary (f : I) : f.val.boundary ⊆ K.skeleton n :=
      K.boundary_subset_skeleton f.property.1 f.property.2
    have hOverlap (f : I) : K.skeleton n ∩ f.val.carrier ⊆ f.val.boundary := by
      rintro x ⟨hx, hxf⟩
      obtain ⟨g, _, hDim, hxg⟩ := K.mem_skeleton_iff.mp hx
      have hle : g.active.card ≤ f.val.active.card := by
        rw [f.property.2]
        exact hDim.trans (Nat.le_succ n)
      have hne : f.val ≠ g := fun h => by
        rw [← h, f.property.2] at hDim
        omega
      exact f.val.inter_carrier_subset_boundary_of_card_le hne hle ⟨hxf, hxg⟩
    have hNear (f : I) (x : f.val.boundary) :
        dist (a f.val) (b ⟨x.val, hBoundary f x.property⟩) ≤ τ := by
      have hx := (Set.ext_iff.mp f.val.boundary_eq_iUnion_fixCoordinate x.val).mp x.property
      obtain ⟨i, hi⟩ := mem_iUnion.mp hx
      obtain ⟨hi', hi''⟩ := mem_iUnion.mp hi
      obtain ⟨upper, hxu⟩ := mem_iUnion.mp hi''
      let g := f.val.fixCoordinate i upper
      have hg : g ∈ K.faces := K.fix_mem f.property.1 hi' upper
      have hDim : g.active.card ≤ n := by
        change (f.val.active.erase i).card ≤ n
        rw [Finset.card_erase_of_mem hi', f.property.2]
        omega
      have hs := (hStep f.val f.property.1 i hi' upper).trans (min_le_right _ _)
      have hb' : dist (a g) (b ⟨x.val, hBoundary f x.property⟩) ≤ e :=
        (hb g hg hDim ⟨x.val, hxu⟩).1
      exact (dist_triangle _ (a g) _).trans (by
        have he' : e ≤ τ / 2 := min_le_right _ _
        linarith)
    obtain ⟨F, hPrior, hFaces⟩ := hPaste (K.isClosed_skeleton n) hBoundary hOverlap (fun f => a f.val) b hNear
    let F' : C(K.skeleton (n + 1), Y) := F.comp
      ⟨Homeomorph.setCongr (K.skeleton_succ n), (Homeomorph.setCongr (K.skeleton_succ n)).continuous⟩
    refine ⟨F', fun f hf hd x => ?_, fun f hf hd x => ?_⟩
    · have hle : f.active.card ≤ n := hd.trans_le (Nat.zero_le n)
      exact (hPrior ⟨x.val, K.carrier_subset_skeleton hf hle x.property⟩).trans (hVertex f hf hd x)
    · by_cases hle : f.active.card ≤ n
      · have hPrior' : F' ⟨x.val, K.carrier_subset_skeleton hf hd x.property⟩ =
            b ⟨x.val, K.carrier_subset_skeleton hf hle x.property⟩ :=
          hPrior ⟨x.val, K.carrier_subset_skeleton hf hle x.property⟩
        rw [hPrior']
        exact ⟨(hb f hf hle x).1.trans (min_le_left _ _),
          (hb f hf hle x).2.trans (add_le_add le_rfl (min_le_left _ _))⟩
      · exact hFaces ⟨f, hf, by omega⟩ x

/-- Continuous extension on a fixed finite grid complex. -/
theorem exists_continuous_extension_of_small_grid_steps
    {Y : Type*} [PseudoMetricSpace Y] (perimeter : Y → ℝ)
    (hExtend : ∀ (d : ℕ) {ε : ℝ}, 0 < ε →
      ∃ δ > 0, ∀ (a : Y) (b : C(sphere (0 : Fin (d + 1) → ℝ) 1, Y)),
        (∀ t, dist a (b t) ≤ δ) →
        ∃ p : C(closedBall (0 : Fin (d + 1) → ℝ) 1, Y),
          p ⟨0, mem_closedBall_self zero_le_one⟩ = a ∧
          (∀ t : sphere (0 : Fin (d + 1) → ℝ) 1, p ⟨t.val, sphere_subset_closedBall t.property⟩ = b t) ∧
          ∀ t, dist a (p t) ≤ ε ∧ perimeter (p t) ≤ perimeter a + ε)
    (n : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ a : UnitGridFace ι → Y,
      (∀ f ∈ K.faces, ∀ i ∈ f.active, ∀ upper : Bool,
        dist (a f) (a (f.fixCoordinate i upper)) ≤ δ) →
      ∃ F : C(K.skeleton n, Y),
        (∀ f (hf : f ∈ K.faces) (hDim : f.active.card = 0) (x : f.carrier),
          F ⟨x.val, K.carrier_subset_skeleton hf (hDim.trans_le (Nat.zero_le n)) x.property⟩ = a f) ∧
        ∀ f (hf : f ∈ K.faces) (hDim : f.active.card ≤ n) (x : f.carrier),
          dist (a f) (F ⟨x.val, K.carrier_subset_skeleton hf hDim x.property⟩) ≤ ε ∧
          perimeter (F ⟨x.val, K.carrier_subset_skeleton hf hDim x.property⟩) ≤ perimeter (a f) + ε := by
  obtain ⟨δ, hδ, hRealize⟩ :=
    exists_continuous_extension_of_small_grid_steps_uniform (ι := ι) perimeter hExtend n hε
  exact ⟨δ, hδ, hRealize K⟩

end UnitGridComplex

end MinMax
