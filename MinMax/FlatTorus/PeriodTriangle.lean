import MinMax.FlatTorus.SphereRotationQuotient

/-!
# Two triangles for the period torus

The diagonal of the unit period square divides it into two triangles.
In barycentric coordinates a third turn cyclically permutes the
coordinates on each triangle, with opposite directions on the two sheets.
-/

namespace MinMax.FlatTorus

open Function Set Topology

private instance : Fact (0 < (1 : ℝ)) := ⟨one_pos⟩

/-- The closed triangle in barycentric coordinates. -/
abbrev PeriodTriangle := {p : Fin 3 → ℝ // (∀ i, 0 ≤ p i) ∧ p 0 + p 1 + p 2 = 1}

namespace PeriodTriangle

theorem nonneg (p : PeriodTriangle) (i : Fin 3) : 0 ≤ p.val i := p.property.1 i

theorem sum_eq_one (p : PeriodTriangle) : p.val 0 + p.val 1 + p.val 2 = 1 := p.property.2

/-- Barycentric coordinates lie in the closed unit interval. -/
theorem coord_mem_Icc (p : PeriodTriangle) (i : Fin 3) : p.val i ∈ Icc (0 : ℝ) 1 := by
  refine ⟨nonneg p i, ?_⟩
  fin_cases i
  · change p.val 0 ≤ 1
    linarith only [sum_eq_one p, nonneg p 1, nonneg p 2]
  · change p.val 1 ≤ 1
    linarith only [sum_eq_one p, nonneg p 0, nonneg p 2]
  · change p.val 2 ≤ 1
    linarith only [sum_eq_one p, nonneg p 0, nonneg p 1, nonneg p 2]

instance : CompactSpace PeriodTriangle := by
  apply isCompact_iff_compactSpace.mp
  refine (isCompact_Icc (a := (0 : Fin 3 → ℝ)) (b := 1)).of_isClosed_subset ?_ ?_
  · have h : {p : Fin 3 → ℝ | (∀ i, 0 ≤ p i) ∧ p 0 + p 1 + p 2 = 1} =
        (⋂ i : Fin 3, {p | 0 ≤ p i}) ∩ {p | p 0 + p 1 + p 2 = 1} := by
      ext p
      simp
    change IsClosed {p : Fin 3 → ℝ | (∀ i, 0 ≤ p i) ∧ p 0 + p 1 + p 2 = 1}
    rw [h]
    exact (isClosed_iInter fun i : Fin 3 => isClosed_le continuous_const (continuous_apply i)).inter
      (isClosed_eq (((continuous_apply 0).add (continuous_apply 1)).add (continuous_apply 2)) continuous_const)
  · intro p hp
    exact ⟨fun i => nonneg ⟨p, hp⟩ i, fun i => (coord_mem_Icc ⟨p, hp⟩ i).2⟩

/-- Build a barycentric point from its three nonnegative coordinates. -/
def ofCoords (a b c : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (h : a + b + c = 1) : PeriodTriangle :=
  ⟨![a, b, c], fun i => by fin_cases i <;> assumption, h⟩

/-- The cyclic permutation of the barycentric coordinates. -/
def rotate (p : PeriodTriangle) : PeriodTriangle :=
  ofCoords (p.val 2) (p.val 0) (p.val 1) (p.nonneg 2) (p.nonneg 0) (p.nonneg 1)
    (by linarith only [p.sum_eq_one])

@[simp] theorem rotate_zero (p : PeriodTriangle) : (rotate p).val 0 = p.val 2 := rfl
@[simp] theorem rotate_one (p : PeriodTriangle) : (rotate p).val 1 = p.val 0 := rfl
@[simp] theorem rotate_two (p : PeriodTriangle) : (rotate p).val 2 = p.val 1 := rfl

@[simp] theorem rotate_thrice (p : PeriodTriangle) : rotate (rotate (rotate p)) = p := by
  apply Subtype.ext
  funext i
  fin_cases i <;> rfl

/-- The reflection exchanging the first and third barycentric coordinates. -/
def reflect (p : PeriodTriangle) : PeriodTriangle :=
  ofCoords (p.val 2) (p.val 1) (p.val 0) (p.nonneg 2) (p.nonneg 1) (p.nonneg 0)
    (by linarith only [p.sum_eq_one])

@[simp] theorem reflect_zero (p : PeriodTriangle) : (reflect p).val 0 = p.val 2 := rfl
@[simp] theorem reflect_one (p : PeriodTriangle) : (reflect p).val 1 = p.val 1 := rfl
@[simp] theorem reflect_two (p : PeriodTriangle) : (reflect p).val 2 = p.val 0 := rfl

/-- A boundary point has a vanishing barycentric coordinate. -/
def OnBoundary (p : PeriodTriangle) : Prop := ∃ i : Fin 3, p.val i = 0

theorem onBoundary_iff (p : PeriodTriangle) :
    p.OnBoundary ↔ p.val 0 = 0 ∨ p.val 1 = 0 ∨ p.val 2 = 0 := by
  constructor
  · rintro ⟨i, hi⟩
    fin_cases i
    · exact Or.inl hi
    · exact Or.inr (Or.inl hi)
    · exact Or.inr (Or.inr hi)
  · rintro (h | h | h)
    · exact ⟨0, h⟩
    · exact ⟨1, h⟩
    · exact ⟨2, h⟩

private theorem ext_coords {p q : PeriodTriangle}
    (h₀ : p.val 0 = q.val 0) (h₁ : p.val 1 = q.val 1) (h₂ : p.val 2 = q.val 2) : p = q := by
  apply Subtype.ext
  funext i
  fin_cases i <;> assumption

end PeriodTriangle

open PeriodTriangle

/-- The third turn in the period coordinates of a triangular lattice. -/
def thirdTurnCirclePair (p : UnitAddCircle × UnitAddCircle) : UnitAddCircle × UnitAddCircle :=
  (-p.2, p.1 - p.2)

@[simp] theorem thirdTurnCirclePair_thrice (p : UnitAddCircle × UnitAddCircle) :
    thirdTurnCirclePair (thirdTurnCirclePair (thirdTurnCirclePair p)) = p := by
  apply Prod.ext <;> simp only [thirdTurnCirclePair, neg_sub] <;> abel

/-- The equivalence of period points under cyclic third turns. -/
def PeriodThirdTurnRel (p q : UnitAddCircle × UnitAddCircle) : Prop :=
  p = q ∨ p = thirdTurnCirclePair q ∨ p = thirdTurnCirclePair (thirdTurnCirclePair q)

namespace PeriodThirdTurnRel

theorem refl (p : UnitAddCircle × UnitAddCircle) : PeriodThirdTurnRel p p := Or.inl rfl

theorem symm {p q : UnitAddCircle × UnitAddCircle} (h : PeriodThirdTurnRel p q) :
    PeriodThirdTurnRel q p := by
  rcases h with rfl | rfl | rfl <;> simp [PeriodThirdTurnRel]

theorem trans {p q r : UnitAddCircle × UnitAddCircle} (hp : PeriodThirdTurnRel p q)
    (hq : PeriodThirdTurnRel q r) : PeriodThirdTurnRel p r := by
  rcases hp with rfl | rfl | rfl <;> rcases hq with rfl | rfl | rfl <;> simp [PeriodThirdTurnRel]

end PeriodThirdTurnRel

/-- Parameterize the two halves of the closed period square. -/
private def periodTriangleSquareCoordinates (p : PeriodTriangle × Bool) : ℝ × ℝ :=
  if p.2 then (p.1.val 2, 1 - p.1.val 0) else (1 - p.1.val 0, p.1.val 2)

def periodTriangleToCirclePair (p : PeriodTriangle × Bool) : UnitAddCircle × UnitAddCircle :=
  ((periodTriangleSquareCoordinates p).1, (periodTriangleSquareCoordinates p).2)

theorem continuous_periodTriangleToCirclePair : Continuous periodTriangleToCirclePair := by
  apply continuous_prod_of_discrete_right.mpr
  intro σ
  have h (i : Fin 3) : Continuous (fun p : PeriodTriangle => p.val i) :=
    (continuous_apply i).comp continuous_subtype_val
  have h₂ := AddCircle.continuous_mk' (p := (1 : ℝ)) |>.comp (h 2)
  have h₀ := AddCircle.continuous_mk' (p := (1 : ℝ)) |>.comp (continuous_const (y := (1 : ℝ)) |>.sub (h 0))
  cases σ
  · exact h₀.prodMk h₂
  · exact h₂.prodMk h₀

theorem periodTriangleToCirclePair_surjective : Surjective periodTriangleToCirclePair := by
  rintro ⟨s, t⟩
  let x := AddCircle.equivIco (1 : ℝ) 0 s
  let y := AddCircle.equivIco (1 : ℝ) 0 t
  have hx : (x.val : UnitAddCircle) = s := AddCircle.coe_equivIco
  have hy : (y.val : UnitAddCircle) = t := AddCircle.coe_equivIco
  have hx₀ : 0 ≤ x.val := x.property.1
  have hy₀ : 0 ≤ y.val := y.property.1
  have hx₁ : x.val ≤ 1 := by linarith [x.property.2]
  have hy₁ : y.val ≤ 1 := by linarith [y.property.2]
  rcases le_total y.val x.val with h | h
  · let p := ofCoords (1 - x.val) (x.val - y.val) y.val (sub_nonneg.mpr hx₁) (sub_nonneg.mpr h)
      hy₀ (by ring)
    refine ⟨(p, false), Prod.ext ?_ hy⟩
    change ((1 - (1 - x.val) : ℝ) : UnitAddCircle) = s
    rw [sub_sub_cancel, hx]
  · let p := ofCoords (1 - y.val) (y.val - x.val) x.val (sub_nonneg.mpr hy₁) (sub_nonneg.mpr h)
      hx₀ (by ring)
    refine ⟨(p, true), Prod.ext hx ?_⟩
    change ((1 - (1 - y.val) : ℝ) : UnitAddCircle) = t
    rw [sub_sub_cancel, hy]

private theorem coe_one_sub_unitCircle (r : ℝ) :
    ((1 - r : ℝ) : UnitAddCircle) = -(r : UnitAddCircle) := by
  rw [AddCircle.coe_sub, AddCircle.coe_period, zero_sub]

/-- On the first triangle a third turn cyclically permutes the coordinates. -/
theorem periodTriangleToCirclePair_rotate_false (p : PeriodTriangle) :
    periodTriangleToCirclePair (p.rotate, false) = thirdTurnCirclePair (periodTriangleToCirclePair (p, false)) := by
  apply Prod.ext
  · exact coe_one_sub_unitCircle (p.val 2)
  · change (p.val 1 : UnitAddCircle) = ((1 - p.val 0 : ℝ) : UnitAddCircle) - (p.val 2 : UnitAddCircle)
    have h : p.val 1 = 1 - p.val 0 - p.val 2 := by linarith only [p.sum_eq_one]
    nth_rw 1 [h]
    rw [AddCircle.coe_sub]

/-- On the second triangle the third turn acts by the inverse permutation. -/
theorem periodTriangleToCirclePair_rotate_true (p : PeriodTriangle) :
    periodTriangleToCirclePair (p.rotate.rotate, true) = thirdTurnCirclePair (periodTriangleToCirclePair (p, true)) := by
  apply Prod.ext
  · change (p.val 0 : UnitAddCircle) = -((1 - p.val 0 : ℝ) : UnitAddCircle)
    rw [coe_one_sub_unitCircle, neg_neg]
  · change ((1 - p.val 1 : ℝ) : UnitAddCircle) =
      (p.val 2 : UnitAddCircle) - ((1 - p.val 0 : ℝ) : UnitAddCircle)
    have h : 1 - p.val 1 = p.val 2 - (1 - p.val 0) + 1 := by linarith only [p.sum_eq_one]
    rw [h, AddCircle.coe_add, AddCircle.coe_period, add_zero, AddCircle.coe_sub]

/-- Inversion of both period circles exchanges the two triangles
and reflects their first and third barycentric coordinates. -/
theorem periodTriangleToCirclePair_reflect (p : PeriodTriangle × Bool) :
    periodTriangleToCirclePair (p.1.reflect, !p.2) = -periodTriangleToCirclePair p := by
  rcases p with ⟨p, b⟩
  cases b
  · apply Prod.ext
    · change (p.val 0 : UnitAddCircle) = -((1 - p.val 0 : ℝ) : UnitAddCircle)
      rw [coe_one_sub_unitCircle, neg_neg]
    · exact coe_one_sub_unitCircle (p.val 2)
  · apply Prod.ext
    · exact coe_one_sub_unitCircle (p.val 2)
    · change (p.val 0 : UnitAddCircle) = -((1 - p.val 0 : ℝ) : UnitAddCircle)
      rw [coe_one_sub_unitCircle, neg_neg]

/-- The two triangles agree along their common diagonal in the period square. -/
theorem periodTriangleToCirclePair_diagonal (p : PeriodTriangle) (h : p.val 1 = 0) :
    periodTriangleToCirclePair (p, false) = periodTriangleToCirclePair (p, true) := by
  have he : 1 - p.val 0 = p.val 2 := by linarith only [p.sum_eq_one, h]
  change (((1 - p.val 0 : ℝ) : UnitAddCircle), (p.val 2 : UnitAddCircle)) =
    ((p.val 2 : UnitAddCircle), ((1 - p.val 0 : ℝ) : UnitAddCircle))
  rw [he]

private theorem closed_period_eq_cases {s t : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) (ht : t ∈ Icc (0 : ℝ) 1)
    (h : (s : UnitAddCircle) = (t : UnitAddCircle)) :
    s = t ∨ (s = 0 ∧ t = 1) ∨ (s = 1 ∧ t = 0) := by
  have hI (r : ℝ) (hr₀ : 0 ≤ r) (hr₁ : r < 1) : r ∈ Ico (0 : ℝ) (0 + 1) :=
    ⟨hr₀, by rwa [zero_add]⟩
  obtain hs₁ | hs₁ := hs.2.lt_or_eq
  · obtain ht₁ | ht₁ := ht.2.lt_or_eq
    · exact Or.inl ((AddCircle.coe_eq_coe_iff_of_mem_Ico (hI s hs.1 hs₁) (hI t ht.1 ht₁)).mp h)
    · have he : (s : UnitAddCircle) = ((0 : ℝ) : UnitAddCircle) := by
        simpa only [ht₁, AddCircle.coe_period, AddCircle.coe_zero] using h
      exact Or.inr (Or.inl
        ⟨(AddCircle.coe_eq_coe_iff_of_mem_Ico (hI s hs.1 hs₁) (hI 0 le_rfl zero_lt_one)).mp he, ht₁⟩)
  · obtain ht₁ | ht₁ := ht.2.lt_or_eq
    · have he : (t : UnitAddCircle) = ((0 : ℝ) : UnitAddCircle) := by
        simpa only [hs₁, AddCircle.coe_period, AddCircle.coe_zero] using h.symm
      exact Or.inr (Or.inr
        ⟨hs₁, (AddCircle.coe_eq_coe_iff_of_mem_Ico (hI t ht.1 ht₁) (hI 0 le_rfl zero_lt_one)).mp he⟩)
    · exact Or.inl (hs₁.trans ht₁.symm)

private theorem one_sub_coord_mem_Icc (p : PeriodTriangle) (i : Fin 3) :
    1 - p.val i ∈ Icc (0 : ℝ) 1 :=
  ⟨sub_nonneg.mpr (coord_mem_Icc p i).2, sub_le_self _ (nonneg p i)⟩

set_option maxHeartbeats 5000000 in
/-- Coincident period points differ by a cyclic barycentric permutation.
Representatives from opposite triangles can coincide only on their boundary. -/
theorem periodTriangleToCirclePair_eq_imp {p q : PeriodTriangle × Bool}
    (h : periodTriangleToCirclePair p = periodTriangleToCirclePair q) :
    (p.1 = q.1 ∨ p.1 = q.1.rotate ∨ p.1 = q.1.rotate.rotate) ∧ (p.2 = q.2 ∨ p.1.OnBoundary) := by
  rcases p with ⟨p, b⟩
  rcases q with ⟨q, d⟩
  have hp := sum_eq_one p
  have hq := sum_eq_one q
  have hp₀ := nonneg p 0
  have hp₁ := nonneg p 1
  have hp₂ := nonneg p 2
  have hq₀ := nonneg q 0
  have hq₁ := nonneg q 1
  have hq₂ := nonneg q 2
  have hx := congrArg Prod.fst h
  have hy := congrArg Prod.snd h
  have hBounds (z : PeriodTriangle) (j : Bool) :
      (periodTriangleSquareCoordinates (z, j)).1 ∈ Icc (0 : ℝ) 1 ∧
        (periodTriangleSquareCoordinates (z, j)).2 ∈ Icc (0 : ℝ) 1 := by
    cases j
    · exact ⟨one_sub_coord_mem_Icc z 0, coord_mem_Icc z 2⟩
    · exact ⟨coord_mem_Icc z 2, one_sub_coord_mem_Icc z 0⟩
  have h₁ := closed_period_eq_cases (hBounds p b).1 (hBounds q d).1 hx
  have h₂ := closed_period_eq_cases (hBounds p b).2 (hBounds q d).2 hy
  cases b <;> cases d <;>
    simp only [periodTriangleSquareCoordinates, Bool.false_eq_true, ↓reduceIte] at h₁ h₂ <;>
    rcases h₁ with h₁ | ⟨h₁, h₃⟩ | ⟨h₁, h₃⟩ <;>
    rcases h₂ with h₂ | ⟨h₂, h₄⟩ | ⟨h₂, h₄⟩ <;>
    try (exfalso; linarith)
  all_goals
    constructor
    · change p = q ∨ p = q.rotate ∨ p = q.rotate.rotate
      first
      | left; apply ext_coords <;> linarith
      | right; left; apply ext_coords <;> simp only [rotate_zero, rotate_one, rotate_two] <;> linarith
      | right; right; apply ext_coords <;> simp only [rotate_zero, rotate_one, rotate_two] <;> linarith
    · first
      | exact Or.inl rfl
      | right; change p.OnBoundary; rw [onBoundary_iff]; left; linarith
      | right; change p.OnBoundary; rw [onBoundary_iff]; right; left; linarith
      | right; change p.OnBoundary; rw [onBoundary_iff]; right; right; linarith

private theorem periodTriangle_rotate_rel (p : PeriodTriangle) (b : Bool) :
    PeriodThirdTurnRel (periodTriangleToCirclePair (p.rotate, b)) (periodTriangleToCirclePair (p, b)) := by
  cases b
  · exact Or.inr (Or.inl (periodTriangleToCirclePair_rotate_false p))
  · have h := periodTriangleToCirclePair_rotate_true p.rotate.rotate
    simp only [rotate_thrice] at h
    exact Or.inr (Or.inr (h.trans (congrArg thirdTurnCirclePair (periodTriangleToCirclePair_rotate_true p))))

private theorem periodTriangle_boundary_rel (p : PeriodTriangle) (h : p.OnBoundary) (b d : Bool) :
    PeriodThirdTurnRel (periodTriangleToCirclePair (p, b)) (periodTriangleToCirclePair (p, d)) := by
  have hDiagonal (q : PeriodTriangle) (hq : q.val 1 = 0) :
      PeriodThirdTurnRel (periodTriangleToCirclePair (q, b)) (periodTriangleToCirclePair (q, d)) := by
    apply Or.inl
    cases b <;> cases d
    · rfl
    · exact periodTriangleToCirclePair_diagonal q hq
    · exact (periodTriangleToCirclePair_diagonal q hq).symm
    · rfl
  rcases (onBoundary_iff p).mp h with h | h | h
  · exact (periodTriangle_rotate_rel p b).symm.trans
      ((hDiagonal p.rotate h).trans (periodTriangle_rotate_rel p d))
  · exact hDiagonal p h
  · have hB := (periodTriangle_rotate_rel p.rotate b).trans (periodTriangle_rotate_rel p b)
    have hD := (periodTriangle_rotate_rel p.rotate d).trans (periodTriangle_rotate_rel p d)
    exact hB.symm.trans ((hDiagonal p.rotate.rotate h).trans hD)

/-- Barycentric rotation and boundary gluing identify only third-turn orbits. -/
theorem periodTriangleToCirclePair_rel {p q : PeriodTriangle × Bool}
    (h : p.1 = q.1 ∨ p.1 = q.1.rotate ∨ p.1 = q.1.rotate.rotate) (hb : p.2 = q.2 ∨ p.1.OnBoundary) :
    PeriodThirdTurnRel (periodTriangleToCirclePair p) (periodTriangleToCirclePair q) := by
  have hs : PeriodThirdTurnRel (periodTriangleToCirclePair p) (periodTriangleToCirclePair (p.1, q.2)) := by
    rcases hb with he | he
    · exact Or.inl (congrArg periodTriangleToCirclePair (Prod.ext rfl he))
    · exact periodTriangle_boundary_rel p.1 he p.2 q.2
  apply hs.trans
  rcases h with he | he | he
  · exact Or.inl (congrArg periodTriangleToCirclePair (Prod.ext he rfl))
  · rw [he]
    exact periodTriangle_rotate_rel q.1 q.2
  · rw [he]
    exact (periodTriangle_rotate_rel q.1.rotate q.2).trans (periodTriangle_rotate_rel q.1 q.2)

end MinMax.FlatTorus
