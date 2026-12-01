import MinMax.VolumeSpectrum.CubicalCollarDiscretization

/-!
# Agreement of aligned cubical refinements

This file proves that relative cubical collar charts use one global parent map
on their outer boundaries.  It then isolates the aligned-cell intersection
and finite gluing facts needed to assemble a finite layer of such collars.
-/

namespace MinMax.CubicalRefinement

open Finset

/-- The global parent of an integer fine-grid coordinate. -/
noncomputable def parentCoordinate (M x : ℤ) : ℤ :=
  ⌊(x : ℝ) / (M : ℝ)⌋

/-- Translating an integer coordinate by an integral number of refinement
blocks does not change its global parent after translating back. -/
theorem floor_sub_mul_div_add (M x c : ℤ) (hM : 0 < M) :
    ⌊((x - M * c : ℤ) : ℝ) / (M : ℝ)⌋ + c = parentCoordinate M x := by
  have hM0 : (M : ℝ) ≠ 0 := by exact_mod_cast (ne_of_gt hM)
  have hrewrite :
      ((x - M * c : ℤ) : ℝ) / (M : ℝ) =
        (x : ℝ) / (M : ℝ) - (c : ℝ) := by
    push_cast
    field_simp
  rw [hrewrite, Int.floor_sub_intCast]
  simp [parentCoordinate]

/-- A relative lattice-face chart.  Coordinates outside `active` are fixed at
the indicated coarse integer coordinate. -/
structure FaceChart (ι : Type*) [DecidableEq ι] where
  active : Finset ι
  center : ι → ℤ

/-- A fine vertex belongs to the ambient affine plane of a face chart when
every inactive coordinate is the corresponding coarse coordinate multiplied
by the refinement factor. -/
def FaceChart.Contains { ι : Type* } [DecidableEq ι]
    (C : FaceChart ι) (M : ℤ) (x : ι → ℤ) : Prop :=
  ∀ i, i ∉ C.active → x i = M * C.center i

/-- The outer-boundary parent map written in a face's relative coordinates.
Inactive coordinates remain fixed. -/
noncomputable def FaceChart.parent { ι : Type* } [DecidableEq ι]
    (C : FaceChart ι) (M : ℤ) (x : ι → ℤ) : ι → ℤ :=
  fun i => if i ∈ C.active then
    ⌊((x i - M * C.center i : ℤ) : ℝ) / (M : ℝ)⌋ + C.center i
  else C.center i

theorem FaceChart.parent_eq_center_of_inactive { ι : Type* } [DecidableEq ι]
    (C : FaceChart ι) (M : ℤ) (x : ι → ℤ) {i : ι}
    (hi : i ∉ C.active) :
    C.parent M x i = C.center i := by
  simp [FaceChart.parent, hi]

/-- Every relative outer-boundary chart is the restriction of the same global
coordinatewise floor map. -/
theorem FaceChart.parent_eq_global { ι : Type* } [DecidableEq ι]
    (C : FaceChart ι) {M : ℤ} (hM : 0 < M) (x : ι → ℤ)
    (hx : C.Contains M x) :
    C.parent M x = fun i => parentCoordinate M (x i) := by
  funext i
  by_cases hi : i ∈ C.active
  · simp only [FaceChart.parent, hi, ite_true]
    exact floor_sub_mul_div_add M (x i) (C.center i) hM
  · rw [FaceChart.parent_eq_center_of_inactive C M x hi, hx i hi]
    simp [parentCoordinate, ne_of_gt hM]

/-- Two aligned face charts agree exactly at every common fine vertex, even
when different ambient coordinates are active in the two charts. -/
theorem FaceChart.parent_eq_parent { ι : Type* } [DecidableEq ι]
    (C D : FaceChart ι) {M : ℤ} (hM : 0 < M) (x : ι → ℤ)
    (hxC : C.Contains M x) (hxD : D.Contains M x) :
    C.parent M x = D.parent M x := by
  rw [C.parent_eq_global hM x hxC, D.parent_eq_global hM x hxD]

/-- `roundedProjection_outer`, transported from a centered collar chart back
to absolute aligned coordinates, is the global parent map. -/
theorem roundedProjection_outer_eq_parent {d : ℕ} {L M : ℤ}
    (hL : 0 < L) (hM : 0 < M) (x : MinMax.CubicalCollar.RadialVertex d)
    (hx : x.radius = M * L) (c z : MinMax.CubicalCollar.Vertex d)
    (hz : ∀ i, x i = z i - M * c i) (i : Fin (d + 1)) :
    MinMax.CubicalCollar.roundedProjection L x i + c i =
      parentCoordinate M (z i) := by
  rw [MinMax.CubicalCollar.roundedProjection_outer hL hM x hx i, hz i]
  exact floor_sub_mul_div_add M (z i) (c i) hM

/-- An axis-aligned lattice cell whose lower coordinates lie on a grid of
spacing `step`.  An active coordinate spans one grid interval; an inactive
coordinate is a point. -/
@[ext]
structure AlignedCell (ι : Type*) [DecidableEq ι] (step : ℤ) where
  active : Finset ι
  lower : ι → ℤ
  lower_aligned : ∀ i, step ∣ lower i

def AlignedCell.Contains { ι : Type* } [DecidableEq ι] {step : ℤ}
    (Q : AlignedCell ι step) (x : ι → ℤ) : Prop :=
  ∀ i, if i ∈ Q.active then
    Q.lower i ≤ x i ∧ x i ≤ Q.lower i + step
  else x i = Q.lower i

def AlignedCell.IsBoundary { ι : Type* } [DecidableEq ι] {step : ℤ}
    (Q : AlignedCell ι step) (x : ι → ℤ) : Prop :=
  Q.Contains x ∧
    ∃ i, i ∈ Q.active ∧
      (x i = Q.lower i ∨ x i = Q.lower i + step)

private theorem grid_indices_eq_of_intervals {step a b t : ℤ}
    (hstep : 0 < step)
    (ha : step * a < t ∧ t < step * a + step)
    (hb : step * b ≤ t ∧ t ≤ step * b + step) :
    a = b := by
  by_contra hab
  rcases lt_or_gt_of_ne hab with hab | hba
  · have hmul : step * a + step ≤ step * b := by
      calc
        step * a + step = step * (a + 1) := by ring
        _ ≤ step * b := (Int.mul_le_mul_left hstep).2 (by omega)
    omega
  · have hmul : step * b + step ≤ step * a := by
      calc
        step * b + step = step * (b + 1) := by ring
        _ ≤ step * a := (Int.mul_le_mul_left hstep).2 (by omega)
    omega

private theorem AlignedCell.strict_of_mem_not_boundary
    { ι : Type* } [DecidableEq ι] {step : ℤ}
    (Q : AlignedCell ι step) (x : ι → ℤ)
    (hx : Q.Contains x) (hxb : ¬ Q.IsBoundary x)
    {i : ι} (hi : i ∈ Q.active) :
    Q.lower i < x i ∧ x i < Q.lower i + step := by
  have hbounds : Q.lower i ≤ x i ∧ x i ≤ Q.lower i + step := by
    simpa [AlignedCell.Contains, hi] using hx i
  constructor
  · exact lt_of_le_of_ne hbounds.1 fun heq =>
      hxb ⟨hx, i, hi, Or.inl heq.symm⟩
  · exact lt_of_le_of_ne hbounds.2 fun heq =>
      hxb ⟨hx, i, hi, Or.inr heq⟩

/-- If a point lies in the relative interior of one aligned cell and in a
second cell of the same dimension, then the cells are equal. -/
theorem AlignedCell.eq_of_mem_of_not_boundary
    { ι : Type* } [DecidableEq ι] {step : ℤ} (hstep : 0 < step)
    {Q S : AlignedCell ι step} (hdim : Q.active.card = S.active.card)
    {x : ι → ℤ} (hxQ : Q.Contains x) (hxS : S.Contains x)
    (hxb : ¬ Q.IsBoundary x) :
    Q = S := by
  have hsubset : Q.active ⊆ S.active := by
    intro i hiQ
    by_contra hiS
    have hstrict := Q.strict_of_mem_not_boundary x hxQ hxb hiQ
    have hfix : x i = S.lower i := by
      simpa [AlignedCell.Contains, hiS] using hxS i
    obtain ⟨a, ha⟩ := Q.lower_aligned i
    obtain ⟨b, hb⟩ := S.lower_aligned i
    have hab : a = b := grid_indices_eq_of_intervals hstep
      (by simpa [ha] using hstrict)
      (by rw [hfix, hb]; constructor <;> nlinarith)
    have hlower : Q.lower i = S.lower i := by rw [ha, hb, hab]
    omega
  have hactive : Q.active = S.active :=
    Finset.eq_of_subset_of_card_le hsubset (by omega)
  apply AlignedCell.ext hactive
  funext i
  by_cases hiQ : i ∈ Q.active
  · have hiS : i ∈ S.active := by simpa [hactive] using hiQ
    have hstrict := Q.strict_of_mem_not_boundary x hxQ hxb hiQ
    have hbounds : S.lower i ≤ x i ∧ x i ≤ S.lower i + step := by
      simpa [AlignedCell.Contains, hiS] using hxS i
    obtain ⟨a, ha⟩ := Q.lower_aligned i
    obtain ⟨b, hb⟩ := S.lower_aligned i
    have hab : a = b := grid_indices_eq_of_intervals hstep
      (by simpa [ha] using hstrict)
      (by simpa [hb] using hbounds)
    rw [ha, hb, hab]
  · have hiS : i ∉ S.active := by simpa [hactive] using hiQ
    have hQ : x i = Q.lower i := by
      simpa [AlignedCell.Contains, hiQ] using hxQ i
    have hS : x i = S.lower i := by
      simpa [AlignedCell.Contains, hiS] using hxS i
    exact hQ.symm.trans hS

/-- Distinct aligned cells of the same dimension meet only in both relative
boundaries.  The step is arbitrary, so this applies equally to the coarse
grid and every positively scaled fine grid. -/
theorem AlignedCell.intersection_subset_boundaries
    { ι : Type* } [DecidableEq ι] {step : ℤ} (hstep : 0 < step)
    {Q S : AlignedCell ι step} (hdim : Q.active.card = S.active.card)
    (hne : Q ≠ S) {x : ι → ℤ} (hxQ : Q.Contains x) (hxS : S.Contains x) :
    Q.IsBoundary x ∧ S.IsBoundary x := by
  constructor
  · by_contra hxb
    exact hne (AlignedCell.eq_of_mem_of_not_boundary hstep hdim hxQ hxS hxb)
  · by_contra hxb
    exact hne (AlignedCell.eq_of_mem_of_not_boundary hstep hdim.symm hxS hxQ hxb).symm

/-- Pairwise boundary intersection for a finite layer of aligned cells of one
fixed dimension (in particular, of any dimension at least two). -/
theorem finiteLayer_intersection_subset_boundaries
    { κ ι : Type* } [Fintype κ] [DecidableEq ι]
    {step : ℤ} (hstep : 0 < step) (cells : κ → AlignedCell ι step)
    (hdim : ∀ a b, (cells a).active.card = (cells b).active.card)
    (hinj : Function.Injective cells) {a b : κ} (hab : a ≠ b)
    {x : ι → ℤ} (hxa : (cells a).Contains x) (hxb : (cells b).Contains x) :
    (cells a).IsBoundary x ∧ (cells b).IsBoundary x :=
  AlignedCell.intersection_subset_boundaries hstep (hdim a b)
    (fun h => hab (hinj h)) hxa hxb

/-- Coordinatewise global parent map on ambient lattice vertices. -/
noncomputable def parentVertex { ι : Type* } (M : ℤ) (x : ι → ℤ) : ι → ℤ :=
  fun i => parentCoordinate M (x i)

/-- Choose a local label on the union of a finite cell family and use an
arbitrary prescribed label off that union.  Agreement on overlaps makes the
choice invisible. -/
noncomputable def finiteGlue
    { κ ι Y : Type* } [Fintype κ] [DecidableEq ι] {step : ℤ}
    (cells : κ → AlignedCell ι step) (label : κ → (ι → ℤ) → Y)
    (outside : (ι → ℤ) → Y) (x : ι → ℤ) : Y := by
  classical
  exact if hx : ∃ a, (cells a).Contains x then label (Classical.choose hx) x else outside x

theorem finiteGlue_eq_local
    { κ ι Y : Type* } [Fintype κ] [DecidableEq ι] {step : ℤ}
    (cells : κ → AlignedCell ι step) (label : κ → (ι → ℤ) → Y)
    (outside : (ι → ℤ) → Y)
    (hagree : ∀ a b x, (cells a).Contains x → (cells b).Contains x →
      label a x = label b x)
    {a : κ} {x : ι → ℤ} (hx : (cells a).Contains x) :
    finiteGlue cells label outside x = label a x := by
  classical
  let hex : ∃ b, (cells b).Contains x := ⟨a, hx⟩
  unfold finiteGlue
  split
  · rename_i h
    exact hagree _ a x (Classical.choose_spec h) hx
  · rename_i h
    exact (h hex).elim

theorem finiteGlue_eq_outside
    { κ ι Y : Type* } [Fintype κ] [DecidableEq ι] {step : ℤ}
    (cells : κ → AlignedCell ι step) (label : κ → (ι → ℤ) → Y)
    (outside : (ι → ℤ) → Y) {x : ι → ℤ}
    (hx : ∀ a, ¬ (cells a).Contains x) :
    finiteGlue cells label outside x = outside x := by
  classical
  unfold finiteGlue
  split
  · rename_i h
    obtain ⟨a, ha⟩ := h
    exact (hx a ha).elim
  · rfl

/-- Boundary labels pulled back by the global parent map agree on every
overlap of an aligned equal-dimensional finite layer. -/
theorem local_eq_of_aligned_boundary_values
    { κ ι Y : Type* } [Fintype κ] [DecidableEq ι]
    {step M : ℤ} (hstep : 0 < step) (cells : κ → AlignedCell ι step)
    (hdim : ∀ a b, (cells a).active.card = (cells b).active.card)
    (hinj : Function.Injective cells) (label : κ → (ι → ℤ) → Y)
    (old : (ι → ℤ) → Y)
    (hboundary : ∀ a x, (cells a).IsBoundary x →
      label a x = old (parentVertex M x))
    (a b : κ) (x : ι → ℤ)
    (hxa : (cells a).Contains x) (hxb : (cells b).Contains x) :
    label a x = label b x := by
  by_cases hab : a = b
  · subst b
    rfl
  · obtain ⟨hba, hbb⟩ := finiteLayer_intersection_subset_boundaries
      hstep cells hdim hinj hab hxa hxb
    exact (hboundary a x hba).trans (hboundary b x hbb).symm

/-- Finite gluing of collar-labeled aligned faces.  The glued label uses the
existing label after the single global coordinatewise floor map on every cell
boundary, is arbitrary off the new layer, and every fine edge lying in a cell
inherits that cell's fineness estimate. -/
theorem exists_finite_gluing
    { κ ι Y : Type* } [Fintype κ] [DecidableEq ι] [PseudoMetricSpace Y]
    {step M : ℤ} (hstep : 0 < step) (_hM : 0 < M)
    (cells : κ → AlignedCell ι step)
    (hdim : ∀ a b, (cells a).active.card = (cells b).active.card)
    (hinj : Function.Injective cells) (label : κ → (ι → ℤ) → Y)
    (old outside : (ι → ℤ) → Y)
    (hboundary : ∀ a x, (cells a).IsBoundary x →
      label a x = old (parentVertex M x))
    (FineEdge : (ι → ℤ) → (ι → ℤ) → Prop) (ε : κ → ℝ)
    (hfine : ∀ a x y, (cells a).Contains x → (cells a).Contains y →
      FineEdge x y → dist (label a x) (label a y) ≤ ε a) :
    ∃ G : (ι → ℤ) → Y,
      (∀ a x, (cells a).Contains x → G x = label a x) ∧
      (∀ x, (∀ a, ¬ (cells a).Contains x) → G x = outside x) ∧
      (∀ a x, (cells a).IsBoundary x → G x = old (parentVertex M x)) ∧
      (∀ a x y, (cells a).Contains x → (cells a).Contains y →
        FineEdge x y → dist (G x) (G y) ≤ ε a) := by
  let G := finiteGlue cells label outside
  have hagree : ∀ a b x, (cells a).Contains x → (cells b).Contains x →
      label a x = label b x :=
    local_eq_of_aligned_boundary_values hstep cells hdim hinj label old hboundary
  refine ⟨G, ?_, ?_, ?_, ?_⟩
  · intro a x hx
    exact finiteGlue_eq_local cells label outside hagree hx
  · intro x hx
    exact finiteGlue_eq_outside cells label outside hx
  · intro a x hx
    change finiteGlue cells label outside x = old (parentVertex M x)
    exact (finiteGlue_eq_local cells label outside hagree hx.1).trans
      (hboundary a x hx)
  · intro a x y hx hy hxy
    change dist (finiteGlue cells label outside x)
      (finiteGlue cells label outside y) ≤ ε a
    rw [finiteGlue_eq_local cells label outside hagree hx,
      finiteGlue_eq_local cells label outside hagree hy]
    exact hfine a x y hx hy hxy

end MinMax.CubicalRefinement
