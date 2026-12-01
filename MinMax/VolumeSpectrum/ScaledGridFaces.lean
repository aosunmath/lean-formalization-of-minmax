import MinMax.VolumeSpectrum.UnitGridFaces
import MinMax.VolumeSpectrum.CubicalCellRefinement
import MinMax.VolumeSpectrum.CubicalRefinementAgreement

/-! # Integer vertices of subdivided grid faces -/

namespace MinMax.UnitGridFace

open Set CubicalCollar CubicalRefinement

variable {ι : Type*} [DecidableEq ι] (f : UnitGridFace ι)

/-- Integer vertices of a face stretched by the even factor `2 * L`. -/
def scaledVertices (L : ℤ) : Set (ι → ℤ) :=
  {x | ∀ i, 2 * L * f.lower i ≤ x i ∧
    x i ≤ 2 * L * f.lower i + (if i ∈ f.active then 2 * L else 0)}

/-- Integer vertices lying on the intrinsic boundary of a stretched face. -/
def scaledBoundary (L : ℤ) : Set (ι → ℤ) :=
  {x ∈ f.scaledVertices L | ∃ i ∈ f.active,
    x i = 2 * L * f.lower i ∨ x i = 2 * L * f.lower i + 2 * L}

/-- The center of the stretched face in the ambient lattice. -/
def scaledCenter (L : ℤ) (i : ι) : ℤ :=
  2 * L * f.lower i + if i ∈ f.active then L else 0

theorem scaledCenter_mul (M L : ℤ) (i : ι) :
    f.scaledCenter (M * L) i = M * f.scaledCenter L i := by
  by_cases h : i ∈ f.active <;> simp [scaledCenter, h] <;> ring

theorem coordinate_eq_of_inactive_scaled {L : ℤ} {x : ι → ℤ}
    (hx : x ∈ f.scaledVertices L) {i : ι} (hi : i ∉ f.active) :
    x i = f.scaledCenter L i := by
  have h := hx i
  rw [ite_eq_right hi, add_zero] at h
  simpa [scaledCenter, hi] using le_antisymm h.2 h.1

/-- Read centered coordinates using an enumeration of the active axes. -/
def readScaled {d : ℕ} (L : ℤ) (e : Fin (d + 1) ≃ f.active) (x : ι → ℤ) : Vertex d :=
  fun j => x (e j).val - f.scaledCenter L (e j).val

/-- Place centered coordinates back in the ambient stretched face. -/
def writeScaled {d : ℕ} (L : ℤ) (e : Fin (d + 1) ≃ f.active) (z : Vertex d) : ι → ℤ :=
  fun i => f.scaledCenter L i + if h : i ∈ f.active then z (e.symm ⟨i, h⟩) else 0

theorem readScaled_writeScaled {d : ℕ} (L : ℤ) (e : Fin (d + 1) ≃ f.active) (z : Vertex d) :
    f.readScaled L e (f.writeScaled L e z) = z := by
  funext j
  simp [readScaled, writeScaled, (e j).property]

theorem writeScaled_readScaled {d : ℕ} {L : ℤ} (e : Fin (d + 1) ≃ f.active)
    {x : ι → ℤ} (hx : x ∈ f.scaledVertices L) : f.writeScaled L e (f.readScaled L e x) = x := by
  funext i
  by_cases h : i ∈ f.active
  · simp [writeScaled, readScaled, h]
  · simp [writeScaled, h, f.coordinate_eq_of_inactive_scaled hx h]

theorem readScaled_mem_cube {d : ℕ} {L : ℤ} (e : Fin (d + 1) ≃ f.active)
    {x : ι → ℤ} (hx : x ∈ f.scaledVertices L) : InCube L (f.readScaled L e x) := by
  intro j
  let i := e j
  have hi := hx i.val
  rw [ite_eq_left i.property] at hi
  change |x i.val - f.scaledCenter L i.val| ≤ L
  rw [scaledCenter, ite_eq_left i.property, abs_le]
  omega

theorem writeScaled_mem_scaledVertices {d : ℕ} {L : ℤ} (e : Fin (d + 1) ≃ f.active)
    {z : Vertex d} (hz : InCube L z) : f.writeScaled L e z ∈ f.scaledVertices L := by
  intro i
  by_cases hi : i ∈ f.active
  · have hh := abs_le.mp (hz (e.symm ⟨i, hi⟩))
    simp only [writeScaled, scaledCenter, ite_eq_left hi, dite_eq_left hi]
    omega
  · simp [writeScaled, scaledCenter, hi]

theorem readScaled_mem_boundary {d : ℕ} {L : ℤ} (hL : 0 ≤ L)
    (e : Fin (d + 1) ≃ f.active) {x : ι → ℤ} (hx : x ∈ f.scaledBoundary L) :
    OnBoundary L (f.readScaled L e x) := by
  refine ⟨f.readScaled_mem_cube e hx.1, ?_⟩
  obtain ⟨i, hi, hLeft | hRight⟩ := hx.2
  · refine ⟨e.symm ⟨i, hi⟩, (abs_eq hL).mpr (Or.inr ?_)⟩
    simp only [readScaled, Equiv.apply_symm_apply, scaledCenter, ite_eq_left hi, hLeft]
    omega
  · refine ⟨e.symm ⟨i, hi⟩, (abs_eq hL).mpr (Or.inl ?_)⟩
    simp only [readScaled, Equiv.apply_symm_apply, scaledCenter, ite_eq_left hi, hRight]
    omega

theorem writeScaled_mem_scaledBoundary {d : ℕ} {L : ℤ} (hL : 0 ≤ L)
    (e : Fin (d + 1) ≃ f.active) {z : Vertex d} (hz : OnBoundary L z) :
    f.writeScaled L e z ∈ f.scaledBoundary L := by
  refine ⟨f.writeScaled_mem_scaledVertices e hz.1, ?_⟩
  obtain ⟨j, hj⟩ := hz.2
  refine ⟨(e j).val, (e j).property, ?_⟩
  have he := (abs_eq hL).mp hj
  have heq : e.symm ⟨(e j).val, (e j).property⟩ = j := e.symm_apply_apply j
  simp only [writeScaled, scaledCenter, ite_eq_left (e j).property, dite_eq_left (e j).property,
    heq]
  omega

/-- Returning from centered refinement gives the same parent map on all
faces of the ambient lattice complex. -/
theorem writeScaled_parent_readScaled {d : ℕ} (L : ℤ) {M : ℤ} (hM : 0 < M)
    (e : Fin (d + 1) ≃ f.active) {x : ι → ℤ} (hx : x ∈ f.scaledVertices (M * L)) :
    f.writeScaled L e (fun j => parentCoordinate M (f.readScaled (M * L) e x j)) =
      fun i => parentCoordinate M (x i) := by
  funext i
  by_cases hi : i ∈ f.active
  · simp only [writeScaled, readScaled, dite_eq_left hi, Equiv.apply_symm_apply, f.scaledCenter_mul]
    rw [add_comm]
    exact floor_sub_mul_div_add M (x i) (f.scaledCenter L i) hM
  · rw [f.coordinate_eq_of_inactive_scaled hx hi, f.scaledCenter_mul]
    simp [writeScaled, parentCoordinate, hi, ne_of_gt hM]

/-- An integer vertex in the original real parameter coordinates. -/
noncomputable def scaleDown (L : ℤ) (x : ι → ℤ) : ι → ℝ :=
  fun i => (x i : ℝ) / (2 * (L : ℝ))

theorem mem_scaledVertices_iff_scaleDown {L : ℤ} (hL : 0 < L) {x : ι → ℤ} :
    x ∈ f.scaledVertices L ↔ scaleDown L x ∈ f.carrier := by
  have hR : 0 < 2 * (L : ℝ) := by exact_mod_cast (show 0 < 2 * L by omega)
  change (∀ i, _) ↔ (∀ i, _)
  refine forall_congr' fun i => ?_
  change _ ↔ (f.lower i : ℝ) ≤ (x i : ℝ) / (2 * (L : ℝ)) ∧
    (x i : ℝ) / (2 * (L : ℝ)) ≤ (f.lower i : ℝ) + (if i ∈ f.active then 1 else 0)
  rw [le_div_iff₀ hR, div_le_iff₀ hR,
    show (f.lower i : ℝ) * (2 * L) = ((2 * L * f.lower i : ℤ) : ℝ) by push_cast; ring]
  by_cases h : i ∈ f.active
  · rw [ite_eq_left h, ite_eq_left h, show ((f.lower i : ℝ) + 1) * (2 * L) =
      ((2 * L * f.lower i + 2 * L : ℤ) : ℝ) by push_cast; ring]
    exact and_congr Int.cast_le.symm Int.cast_le.symm
  · rw [ite_eq_right h, ite_eq_right h, add_zero, add_zero]
    have he : (f.lower i : ℝ) * (2 * L) = ((2 * L * f.lower i : ℤ) : ℝ) := by push_cast; ring
    rw [he]
    exact and_congr Int.cast_le.symm Int.cast_le.symm

omit [DecidableEq ι] in
private theorem scaleDown_eq_coordinate_iff {L : ℤ} (hL : 0 < L) (x : ι → ℤ) (i : ι) (c : ℤ) :
    scaleDown L x i = (c : ℝ) ↔ x i = 2 * L * c := by
  have hR : 0 < 2 * (L : ℝ) := by exact_mod_cast (show 0 < 2 * L by omega)
  rw [scaleDown, div_eq_iff hR.ne',
    show (c : ℝ) * (2 * L) = ((2 * L * c : ℤ) : ℝ) by push_cast; ring]
  norm_cast

theorem mem_scaledBoundary_iff_scaleDown {L : ℤ} (hL : 0 < L) {x : ι → ℤ} :
    x ∈ f.scaledBoundary L ↔ scaleDown L x ∈ f.boundary := by
  refine and_congr (f.mem_scaledVertices_iff_scaleDown hL) (exists_congr fun i => ?_)
  refine and_congr_right fun _ => or_congr (scaleDown_eq_coordinate_iff hL x i (f.lower i)).symm ?_
  have h := (scaleDown_eq_coordinate_iff hL x i (f.lower i + 1)).symm
  rw [mul_add, mul_one, Int.cast_add, Int.cast_one] at h
  exact h

theorem mem_scaledVertices_fixCoordinate_iff {L : ℤ} (hL : 0 < L) {i : ι} (hi : i ∈ f.active)
    (upper : Bool) {x : ι → ℤ} :
    x ∈ (f.fixCoordinate i upper).scaledVertices L ↔ x ∈ f.scaledVertices L ∧
      x i = 2 * L * f.lower i + (if upper then 2 * L else 0) := by
  rw [(f.fixCoordinate i upper).mem_scaledVertices_iff_scaleDown hL,
    f.mem_carrier_fixCoordinate_iff hi, ← f.mem_scaledVertices_iff_scaleDown hL]
  refine and_congr_right fun _ => ?_
  cases upper
  · simpa using scaleDown_eq_coordinate_iff hL x i (f.lower i)
  · simpa [mul_add] using scaleDown_eq_coordinate_iff hL x i (f.lower i + 1)

theorem scaledBoundary_eq_iUnion_fixCoordinate {L : ℤ} (hL : 0 < L) :
    f.scaledBoundary L = ⋃ i ∈ f.active, ⋃ upper : Bool, (f.fixCoordinate i upper).scaledVertices L := by
  ext x
  simp only [scaledBoundary, mem_ofPred_eq, mem_iUnion]
  constructor
  · rintro ⟨hx, i, hi, hl | hu⟩
    · exact ⟨i, hi, false, (f.mem_scaledVertices_fixCoordinate_iff hL hi false).mpr ⟨hx, by simpa using hl⟩⟩
    · exact ⟨i, hi, true, (f.mem_scaledVertices_fixCoordinate_iff hL hi true).mpr ⟨hx, by simpa using hu⟩⟩
  · rintro ⟨i, hi, upper, hx⟩
    obtain ⟨hp, hEnd⟩ := (f.mem_scaledVertices_fixCoordinate_iff hL hi upper).mp hx
    refine ⟨hp, i, hi, ?_⟩
    cases upper
    · exact Or.inl (by simpa using hEnd)
    · exact Or.inr (by simpa using hEnd)

theorem inter_scaledVertices_subset_scaledBoundary_of_card_le {L : ℤ} (hL : 0 < L)
    {g : UnitGridFace ι} (hne : f ≠ g) (hDim : g.active.card ≤ f.active.card) :
    f.scaledVertices L ∩ g.scaledVertices L ⊆ f.scaledBoundary L :=
  fun _ ⟨hf, hg⟩ => (f.mem_scaledBoundary_iff_scaleDown hL).mpr
    (f.inter_carrier_subset_boundary_of_card_le hne hDim
      ⟨(f.mem_scaledVertices_iff_scaleDown hL).mp hf, (g.mem_scaledVertices_iff_scaleDown hL).mp hg⟩)

/-- Axis adjacency in an ambient integer lattice. -/
def latticeAdjacent (x y : ι → ℤ) : Prop :=
  ∃ i, (∀ j, j ≠ i → x j = y j) ∧ |x i - y i| ≤ 1

theorem readScaled_close_of_latticeAdjacent {d : ℕ} (L : ℤ) (e : Fin (d + 1) ≃ f.active)
    {x y : ι → ℤ} (h : latticeAdjacent x y) : CoordinatewiseClose (f.readScaled L e x) (f.readScaled L e y) := by
  obtain ⟨i, he, hi⟩ := h
  intro j
  change |(x (e j).val - f.scaledCenter L (e j).val) - (y (e j).val - f.scaledCenter L (e j).val)| ≤ 1
  rw [show (x (e j).val - f.scaledCenter L (e j).val) - (y (e j).val - f.scaledCenter L (e j).val) =
    x (e j).val - y (e j).val by ring]
  by_cases hj : (e j).val = i
  · rwa [hj]
  · simp [he _ hj]

theorem latticeAdjacent_writeScaled {d : ℕ} (L : ℤ) (e : Fin (d + 1) ≃ f.active)
    {z w : Vertex d} (h : AxisAdjacent z w) : latticeAdjacent (f.writeScaled L e z) (f.writeScaled L e w) := by
  obtain ⟨j, he, hj⟩ := h
  refine ⟨(e j).val, fun i hi => ?_, ?_⟩
  · by_cases hActive : i ∈ f.active
    · have hne : e.symm ⟨i, hActive⟩ ≠ j := fun hEq =>
        hi (by simpa using congrArg (fun t => (e t).val) hEq)
      simp [writeScaled, hActive, he _ hne]
    · simp [writeScaled, hActive]
  · have hEq : e.symm ⟨(e j).val, (e j).property⟩ = j := e.symm_apply_apply j
    simp only [writeScaled, dite_eq_left (e j).property, hEq]
    simpa only [add_sub_add_left_eq_sub] using hj

private theorem parentCoordinate_mul (M : ℤ) (hM : 0 < M) (x : ℤ) :
    parentCoordinate M (M * x) = x := by
  simp [parentCoordinate, ne_of_gt hM]

private theorem parentCoordinate_monotone (M : ℤ) (hM : 0 < M) :
    Monotone (parentCoordinate M) :=
  fun x y hxy => Int.floor_mono
    (div_le_div_of_nonneg_right (by exact_mod_cast hxy) (by exact_mod_cast hM.le))

theorem parent_mem_scaledVertices {L M : ℤ} (hM : 0 < M) {x : ι → ℤ}
    (hx : x ∈ f.scaledVertices (M * L)) :
    (fun i => parentCoordinate M (x i)) ∈ f.scaledVertices L := by
  intro i
  have h := hx i
  have hLow : 2 * (M * L) * f.lower i = M * (2 * L * f.lower i) := by ring
  have hHigh : 2 * (M * L) * f.lower i + (if i ∈ f.active then 2 * (M * L) else 0) =
      M * (2 * L * f.lower i + (if i ∈ f.active then 2 * L else 0)) := by
    by_cases hi : i ∈ f.active <;> simp [hi] <;> ring
  rw [hHigh, hLow] at h
  have h₁ := parentCoordinate_monotone M hM h.1
  have h₂ := parentCoordinate_monotone M hM h.2
  rw [parentCoordinate_mul M hM] at h₁ h₂
  exact ⟨h₁, h₂⟩

omit [DecidableEq ι] in
theorem parent_eq_of_mul {M : ℤ} (hM : 0 < M) (x : ι → ℤ) :
    (fun i => parentCoordinate M (M * x i)) = x :=
  funext (fun i => parentCoordinate_mul M hM (x i))

omit [DecidableEq ι] in
theorem latticeAdjacent_parent {M : ℤ} (hM : 0 < M) {x y : ι → ℤ} (hxy : latticeAdjacent x y) :
    latticeAdjacent (fun i => parentCoordinate M (x i)) (fun i => parentCoordinate M (y i)) := by
  obtain ⟨j, he, hj⟩ := hxy
  refine ⟨j, fun i hi => congrArg (parentCoordinate M) (he i hi), ?_⟩
  let a : ℝ := (x j : ℝ) / M
  let b : ℝ := (y j : ℝ) / M
  have hMR : 0 < (M : ℝ) := by exact_mod_cast hM
  have hM1 : 1 ≤ (M : ℝ) := by exact_mod_cast (show 1 ≤ M by omega)
  have hAbsInt : |(x j : ℝ) - (y j : ℝ)| ≤ 1 := by exact_mod_cast hj
  have hAbs : |a - b| ≤ 1 := by
    dsimp only [a, b]
    rw [← sub_div, abs_div, abs_of_pos hMR, div_le_iff₀ hMR, one_mul]
    exact hAbsInt.trans hM1
  have ha : a ≤ b + 1 := by have h := (abs_le.mp hAbs).2; linarith
  have hb : b ≤ a + 1 := by have h := (abs_le.mp hAbs).1; linarith
  have hf₁ : ⌊a⌋ ≤ ⌊b⌋ + 1 := by simpa using Int.floor_mono ha
  have hf₂ : ⌊b⌋ ≤ ⌊a⌋ + 1 := by simpa using Int.floor_mono hb
  change |⌊a⌋ - ⌊b⌋| ≤ 1
  rw [abs_le]
  constructor <;> omega

/-- An axis edge lying between two boundary vertices of a stretched face
is contained in a common coordinate face. -/
theorem exists_fixCoordinate_of_scaledBoundary_latticeAdjacent {L : ℤ} (hL : 0 < L)
    {x y : ι → ℤ} (hx : x ∈ f.scaledBoundary L) (hy : y ∈ f.scaledBoundary L)
    (hxy : latticeAdjacent x y) :
    ∃ i ∈ f.active, ∃ upper : Bool, x ∈ (f.fixCoordinate i upper).scaledVertices L ∧
      y ∈ (f.fixCoordinate i upper).scaledVertices L := by
  obtain ⟨i, he, hd⟩ := hxy
  obtain ⟨p, hp, hxp⟩ := hx.2
  obtain ⟨q, hq, hyq⟩ := hy.2
  have hShared : ∃ t ∈ f.active, x t = y t ∧
      (x t = 2 * L * f.lower t ∨ x t = 2 * L * f.lower t + 2 * L) := by
    by_cases hpi : p = i
    · subst p
      by_cases hqi : q = i
      · subst q
        refine ⟨i, hp, ?_, hxp⟩
        have hd' := abs_le.mp hd
        rcases hxp with (h | h) <;> rcases hyq with (h' | h') <;> omega
      · exact ⟨q, hq, he q hqi, (he q hqi).symm ▸ hyq⟩
    · exact ⟨p, hp, he p hpi, hxp⟩
  obtain ⟨t, ht, hEq, hLow | hHigh⟩ := hShared
  · refine ⟨t, ht, false, (f.mem_scaledVertices_fixCoordinate_iff hL ht false).mpr ⟨hx.1, by simpa using hLow⟩, ?_⟩
    exact (f.mem_scaledVertices_fixCoordinate_iff hL ht false).mpr ⟨hy.1, by simpa using hEq.symm.trans hLow⟩
  · refine ⟨t, ht, true, (f.mem_scaledVertices_fixCoordinate_iff hL ht true).mpr ⟨hx.1, by simpa using hHigh⟩, ?_⟩
    exact (f.mem_scaledVertices_fixCoordinate_iff hL ht true).mpr ⟨hy.1, by simpa using hEq.symm.trans hHigh⟩

end MinMax.UnitGridFace
