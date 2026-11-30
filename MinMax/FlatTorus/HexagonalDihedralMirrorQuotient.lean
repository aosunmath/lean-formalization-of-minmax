import MinMax.FlatTorus.SixthTurnQuotient
import MinMax.FlatTorus.TwistedCylinder

/-!
# The hexagonal dihedral mirror quotient

The six orientation-preserving maps of the triangular period torus first
fold to a sphere.  Coordinate interchange descends to complex conjugation
of the sphere longitude, whose quotient is a closed disk.  The resulting
fibers are exactly the twelve normal forms `r^i N^j S^k`.
-/

namespace MinMax.FlatTorus

open Complex Function Metric Set Topology
open scoped ComplexConjugate

private instance : Fact (0 < (1 : ℝ)) := ⟨one_pos⟩

/-- The radial square commutes with complex conjugation. -/
theorem complexRadialSquare_conj (z : ℂ) :
    complexRadialSquare (conj z) = conj (complexRadialSquare z) := by
  simp [complexRadialSquare, map_pow]

/-- The checked quotient map by the third turn and simultaneous inversion. -/
noncomputable def hexagonalRotationFold
    (p : UnitAddCircle × UnitAddCircle) : LatitudeSphere :=
  latitudeFold (thirdTurnCirclePairFold p)

theorem continuous_hexagonalRotationFold : Continuous hexagonalRotationFold :=
  continuous_latitudeFold.comp thirdTurnCirclePairFold.continuous

theorem hexagonalRotationFold_surjective : Surjective hexagonalRotationFold :=
  latitudeFold_surjective.comp thirdTurnCirclePairFold_surjective

theorem hexagonalRotationFold_eq_iff (p q : UnitAddCircle × UnitAddCircle) :
    hexagonalRotationFold p = hexagonalRotationFold q ↔
      PeriodThirdTurnRel p q ∨ PeriodThirdTurnRel p (-q) :=
  sixthTurnCirclePairFold_eq_iff p q

/-- Coordinate interchange becomes longitude conjugation after the
sixth-turn fold. -/
theorem hexagonalRotationFold_swap (p : UnitAddCircle × UnitAddCircle) :
    (hexagonalRotationFold (p.2, p.1)).val =
      ((hexagonalRotationFold p).val.1, conj (hexagonalRotationFold p).val.2) := by
  change
    ((thirdTurnCirclePairFold (p.2, p.1)).val.1,
      complexRadialSquare (thirdTurnCirclePairFold (p.2, p.1)).val.2) =
      ((thirdTurnCirclePairFold p).val.1,
        conj (complexRadialSquare (thirdTurnCirclePairFold p).val.2))
  rw [show (thirdTurnCirclePairFold (p.2, p.1)).val =
      ((thirdTurnCirclePairFold p).val.1, conj (thirdTurnCirclePairFold p).val.2) from
    thirdTurnCirclePairFold_swap p]
  exact Prod.ext rfl (complexRadialSquare_conj _)

/-- Forget the absolute imaginary longitude coordinate of a latitude sphere.
The sphere equation makes the remaining latitude and real longitude a point
of the closed unit disk. -/
noncomputable def latitudeMirrorDiskFold (p : LatitudeSphere) : closedBall (0 : ℂ) 1 :=
  ⟨⟨p.val.1, p.val.2.re⟩, by
    rw [mem_closedBall, dist_zero_right]
    apply (sq_le_sq₀ (norm_nonneg _) zero_le_one).mp
    rw [Complex.sq_norm, Complex.normSq_apply, one_pow]
    have hp := p.property
    rw [Complex.sq_norm, Complex.normSq_apply] at hp
    nlinarith [sq_nonneg p.val.2.im]⟩

theorem continuous_latitudeMirrorDiskFold : Continuous latitudeMirrorDiskFold := by
  apply Continuous.subtype_mk
  have hLat : Continuous (fun p : LatitudeSphere => p.val.1) :=
    continuous_fst.comp continuous_subtype_val
  have hRe : Continuous (fun p : LatitudeSphere => p.val.2.re) :=
    Complex.continuous_re.comp (continuous_snd.comp continuous_subtype_val)
  have h := (Complex.continuous_ofReal.comp hLat).add
    ((Complex.continuous_ofReal.comp hRe).mul_const Complex.I)
  convert h using 1
  funext p
  apply Complex.ext <;> simp [Complex.add_re, Complex.add_im,
    Complex.mul_re, Complex.mul_im]

theorem latitudeMirrorDiskFold_surjective : Surjective latitudeMirrorDiskFold := by
  intro w
  have hw : ‖w.val‖ ≤ 1 := by
    simpa only [mem_closedBall, dist_zero_right] using w.property
  have hwSq : ‖w.val‖ ^ 2 ≤ 1 := by
    simpa only [one_pow] using (sq_le_sq₀ (norm_nonneg w.val) zero_le_one).mpr hw
  let h := Real.sqrt (1 - ‖w.val‖ ^ 2)
  have hSq : h ^ 2 = 1 - ‖w.val‖ ^ 2 :=
    Real.sq_sqrt (sub_nonneg.mpr hwSq)
  let p : LatitudeSphere := ⟨(w.val.re, ⟨w.val.im, h⟩), by
    rw [Complex.sq_norm, Complex.normSq_apply]
    have hn : ‖w.val‖ ^ 2 = w.val.re ^ 2 + w.val.im ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]
      ring
    change w.val.re ^ 2 + (w.val.im * w.val.im + h * h) = 1
    rw [show h * h = h ^ 2 by ring, hSq, hn]
    ring⟩
  exact ⟨p, Subtype.ext (Complex.ext rfl rfl)⟩

/-- Two sphere points have the same disk coordinates exactly when they are
equal or complex conjugate in the longitude. -/
theorem latitudeMirrorDiskFold_eq_iff (p q : LatitudeSphere) :
    latitudeMirrorDiskFold p = latitudeMirrorDiskFold q ↔
      p.val = q.val ∨ p.val = (q.val.1, conj q.val.2) := by
  rw [Subtype.ext_iff, Complex.ext_iff]
  change p.val.1 = q.val.1 ∧ p.val.2.re = q.val.2.re ↔ _
  constructor
  · rintro ⟨hLat, hRe⟩
    have hp := p.property
    have hq := q.property
    rw [Complex.sq_norm, Complex.normSq_apply] at hp hq
    have hImSq : p.val.2.im ^ 2 = q.val.2.im ^ 2 := by
      rw [hLat, hRe] at hp
      nlinarith
    rcases (sq_eq_sq_iff_eq_or_eq_neg.mp hImSq) with hIm | hIm
    · exact Or.inl (Prod.ext hLat (Complex.ext hRe hIm))
    · exact Or.inr (Prod.ext hLat (Complex.ext hRe (by simpa using hIm)))
  · rintro (h | h)
    · exact ⟨congrArg Prod.fst h, congrArg (fun z : ℝ × ℂ => z.2.re) h⟩
    · exact ⟨by simpa using congrArg (fun z : ℝ × ℂ => z.1) h, by
        have := congrArg (fun z : ℝ × ℂ => z.2.re) h
        simpa using this⟩

/-- The six orientation-preserving normal forms. -/
def HexagonalRotationRel (p q : UnitAddCircle × UnitAddCircle) : Prop :=
  PeriodThirdTurnRel p q ∨ PeriodThirdTurnRel p (-q)

/-- Coordinate interchange on the period torus. -/
def hexagonalSwap (p : UnitAddCircle × UnitAddCircle) : UnitAddCircle × UnitAddCircle :=
  (p.2, p.1)

/-- Equivalence under the twelve normal forms `r^i N^j S^k`. -/
def HexagonalDihedralRel (p q : UnitAddCircle × UnitAddCircle) : Prop :=
  HexagonalRotationRel p q ∨ HexagonalRotationRel p (hexagonalSwap q)

/-- The explicit fold from the period torus to the hexagonal mirror disk. -/
noncomputable def hexagonalDihedralFold
    (p : UnitAddCircle × UnitAddCircle) : closedBall (0 : ℂ) 1 :=
  latitudeMirrorDiskFold (hexagonalRotationFold p)

theorem continuous_hexagonalDihedralFold : Continuous hexagonalDihedralFold :=
  continuous_latitudeMirrorDiskFold.comp continuous_hexagonalRotationFold

theorem hexagonalDihedralFold_surjective : Surjective hexagonalDihedralFold :=
  latitudeMirrorDiskFold_surjective.comp hexagonalRotationFold_surjective

/-- Exact fibers of the disk fold are the twelve rotation/reflection normal
forms. -/
theorem hexagonalDihedralFold_eq_iff (p q : UnitAddCircle × UnitAddCircle) :
    hexagonalDihedralFold p = hexagonalDihedralFold q ↔ HexagonalDihedralRel p q := by
  change latitudeMirrorDiskFold (hexagonalRotationFold p) =
      latitudeMirrorDiskFold (hexagonalRotationFold q) ↔ _
  rw [latitudeMirrorDiskFold_eq_iff]
  constructor
  · rintro (h | h)
    · exact Or.inl ((hexagonalRotationFold_eq_iff p q).mp (Subtype.ext h))
    · right
      apply (hexagonalRotationFold_eq_iff p (hexagonalSwap q)).mp
      apply Subtype.ext
      exact h.trans (hexagonalRotationFold_swap q).symm
  · rintro (h | h)
    · exact Or.inl (congrArg Subtype.val ((hexagonalRotationFold_eq_iff p q).mpr h))
    · right
      have he := congrArg Subtype.val
        ((hexagonalRotationFold_eq_iff p (hexagonalSwap q)).mpr h)
      exact he.trans (hexagonalRotationFold_swap q)

/-- The setoid of the twelve hexagonal dihedral normal forms. -/
def hexagonalDihedralSetoid : Setoid (UnitAddCircle × UnitAddCircle) where
  r := HexagonalDihedralRel
  iseqv := ⟨
    fun p => (hexagonalDihedralFold_eq_iff p p).mp rfl,
    fun {p q} h => (hexagonalDihedralFold_eq_iff q p).mp
      ((hexagonalDihedralFold_eq_iff p q).mpr h).symm,
    fun {p q r} hpq hqr => (hexagonalDihedralFold_eq_iff p r).mp
      (((hexagonalDihedralFold_eq_iff p q).mpr hpq).trans
        ((hexagonalDihedralFold_eq_iff q r).mpr hqr))⟩

/-- The exact quotient by the twelve normal forms is a closed disk. -/
noncomputable def hexagonalDihedralQuotientHomeomorphDisk :
    Quotient hexagonalDihedralSetoid ≃ₜ closedBall (0 : ℂ) 1 :=
  quotientHomeomorphOfFibers hexagonalDihedralSetoid hexagonalDihedralFold
    continuous_hexagonalDihedralFold hexagonalDihedralFold_surjective
    hexagonalDihedralFold_eq_iff

/-- The disk boundary is detected by vanishing imaginary longitude on the
latitude sphere. -/
theorem norm_latitudeMirrorDiskFold_eq_one_iff (p : LatitudeSphere) :
    ‖(latitudeMirrorDiskFold p : ℂ)‖ = 1 ↔ p.val.2.im = 0 := by
  change ‖(⟨p.val.1, p.val.2.re⟩ : ℂ)‖ = 1 ↔ p.val.2.im = 0
  constructor
  · intro h
    have hSq := congrArg (fun x : ℝ => x ^ 2) h
    rw [Complex.sq_norm, Complex.normSq_apply, one_pow] at hSq
    have hp := p.property
    rw [Complex.sq_norm, Complex.normSq_apply] at hp
    nlinarith
  · intro h
    apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
    rw [Complex.sq_norm, Complex.normSq_apply, one_pow]
    have hp := p.property
    rw [Complex.sq_norm, Complex.normSq_apply, h] at hp
    norm_num at hp ⊢
    nlinarith

private theorem hexagonalRotationFold_eq_swap_iff
    (p : UnitAddCircle × UnitAddCircle) :
    hexagonalRotationFold p = hexagonalRotationFold (hexagonalSwap p) ↔
      (hexagonalRotationFold p).val.2.im = 0 := by
  constructor
  · intro h
    have hv := congrArg Subtype.val h
    have hc := hv.trans (hexagonalRotationFold_swap p)
    have hi := congrArg (fun z : ℝ × ℂ => z.2.im) hc
    simp only [Complex.conj_im] at hi
    linarith
  · intro h
    apply Subtype.ext
    have hFixed : (hexagonalRotationFold p).val =
        ((hexagonalRotationFold p).val.1, conj (hexagonalRotationFold p).val.2) := by
      refine Prod.ext (by rfl) ?_
      apply Complex.ext <;> simp [h]
    exact hFixed.trans (hexagonalRotationFold_swap p).symm

/-- A torus point maps to the boundary circle exactly when some reversing
normal form fixes it. -/
theorem norm_hexagonalDihedralFold_eq_one_iff
    (p : UnitAddCircle × UnitAddCircle) :
    ‖(hexagonalDihedralFold p : ℂ)‖ = 1 ↔
      HexagonalRotationRel p (hexagonalSwap p) := by
  change ‖(latitudeMirrorDiskFold (hexagonalRotationFold p) : ℂ)‖ = 1 ↔ _
  unfold HexagonalRotationRel
  rw [norm_latitudeMirrorDiskFold_eq_one_iff, ← hexagonalRotationFold_eq_iff]
  exact (hexagonalRotationFold_eq_swap_iff p).symm

/-- An index for the twelve normal forms `r^i N^j S^k`. -/
abbrev HexagonalDihedralIndex := Fin 3 × Bool × Bool

/-- The three powers of a third turn in period coordinates. -/
def thirdTurnNormalForm (i : Fin 3)
    (p : UnitAddCircle × UnitAddCircle) : UnitAddCircle × UnitAddCircle :=
  if i = 0 then p else if i = 1 then thirdTurnCirclePair p
  else thirdTurnCirclePair (thirdTurnCirclePair p)

/-- Evaluation of one of the twelve hexagonal dihedral normal forms. -/
def hexagonalDihedralMap (g : HexagonalDihedralIndex)
    (p : UnitAddCircle × UnitAddCircle) : UnitAddCircle × UnitAddCircle :=
  thirdTurnNormalForm g.1
    (if g.2.1 then -(if g.2.2 then hexagonalSwap p else p)
      else if g.2.2 then hexagonalSwap p else p)

private theorem periodThirdTurnRel_iff_exists_normalForm
    (p q : UnitAddCircle × UnitAddCircle) :
    PeriodThirdTurnRel p q ↔ ∃ i : Fin 3, thirdTurnNormalForm i q = p := by
  constructor
  · rintro (rfl | rfl | rfl)
    · exact ⟨0, by simp [thirdTurnNormalForm]⟩
    · exact ⟨1, by simp [thirdTurnNormalForm]⟩
    · exact ⟨2, by simp [thirdTurnNormalForm]⟩
  · rintro ⟨i, h⟩
    fin_cases i
    · exact Or.inl (by simpa [thirdTurnNormalForm] using h.symm)
    · exact Or.inr (Or.inl (by simpa [thirdTurnNormalForm] using h.symm))
    · exact Or.inr (Or.inr (by simpa [thirdTurnNormalForm] using h.symm))

/-- The explicit relation is exactly existence of one of the twelve normal
forms carrying the second point to the first. -/
theorem hexagonalDihedralRel_iff_exists_normalForm
    (p q : UnitAddCircle × UnitAddCircle) :
    HexagonalDihedralRel p q ↔
      ∃ g : HexagonalDihedralIndex, hexagonalDihedralMap g q = p := by
  constructor
  · rintro ((h | h) | (h | h))
    · obtain ⟨i, hi⟩ := (periodThirdTurnRel_iff_exists_normalForm p q).mp h
      exact ⟨(i, false, false), by simpa [hexagonalDihedralMap] using hi⟩
    · obtain ⟨i, hi⟩ := (periodThirdTurnRel_iff_exists_normalForm p (-q)).mp h
      exact ⟨(i, true, false), by simpa [hexagonalDihedralMap] using hi⟩
    · obtain ⟨i, hi⟩ :=
        (periodThirdTurnRel_iff_exists_normalForm p (hexagonalSwap q)).mp h
      exact ⟨(i, false, true), by simpa [hexagonalDihedralMap] using hi⟩
    · obtain ⟨i, hi⟩ :=
        (periodThirdTurnRel_iff_exists_normalForm p (-hexagonalSwap q)).mp h
      exact ⟨(i, true, true), by simpa [hexagonalDihedralMap] using hi⟩
  · rintro ⟨⟨i, j, k⟩, h⟩
    cases j <;> cases k
    · exact Or.inl (Or.inl ((periodThirdTurnRel_iff_exists_normalForm p q).mpr
        ⟨i, by simpa [hexagonalDihedralMap] using h⟩))
    · exact Or.inr (Or.inl
        ((periodThirdTurnRel_iff_exists_normalForm p (hexagonalSwap q)).mpr
          ⟨i, by simpa [hexagonalDihedralMap] using h⟩))
    · exact Or.inl (Or.inr ((periodThirdTurnRel_iff_exists_normalForm p (-q)).mpr
        ⟨i, by simpa [hexagonalDihedralMap] using h⟩))
    · exact Or.inr (Or.inr
        ((periodThirdTurnRel_iff_exists_normalForm p (-hexagonalSwap q)).mpr
          ⟨i, by simpa [hexagonalDihedralMap] using h⟩))

/-- The origin, the order-three corner representative, and the order-two
corner representative. -/
def hexagonalZeroCorner : UnitAddCircle × UnitAddCircle := (0, 0)

noncomputable def hexagonalThirdPoint : UnitAddCircle :=
  ((1 / 3 : ℝ) : UnitAddCircle)

noncomputable def hexagonalTwoThirdPoint : UnitAddCircle :=
  ((2 / 3 : ℝ) : UnitAddCircle)

noncomputable def hexagonalOrderThreeCorner : UnitAddCircle × UnitAddCircle :=
  (hexagonalTwoThirdPoint, hexagonalThirdPoint)

noncomputable def hexagonalOrderThreeOther : UnitAddCircle × UnitAddCircle :=
  (hexagonalThirdPoint, hexagonalTwoThirdPoint)

noncomputable def hexagonalHalfPoint : UnitAddCircle :=
  ((1 / 2 : ℝ) : UnitAddCircle)

noncomputable def hexagonalOrderTwoCorner : UnitAddCircle × UnitAddCircle :=
  (hexagonalHalfPoint, hexagonalHalfPoint)

noncomputable def hexagonalOrderTwoFirst : UnitAddCircle × UnitAddCircle :=
  (hexagonalHalfPoint, 0)

noncomputable def hexagonalOrderTwoSecond : UnitAddCircle × UnitAddCircle :=
  (0, hexagonalHalfPoint)

@[simp] private theorem neg_hexagonalThirdPoint :
    -hexagonalThirdPoint = hexagonalTwoThirdPoint := by
  change -(((1 / 3 : ℝ) : UnitAddCircle)) = ((2 / 3 : ℝ) : UnitAddCircle)
  rw [← AddCircle.coe_neg]
  have h := (AddCircle.coe_add_period (1 : ℝ) (-1 / 3 : ℝ)).symm
  norm_num at h ⊢
  exact h

@[simp] private theorem neg_hexagonalTwoThirdPoint :
    -hexagonalTwoThirdPoint = hexagonalThirdPoint := by
  change -(((2 / 3 : ℝ) : UnitAddCircle)) = ((1 / 3 : ℝ) : UnitAddCircle)
  rw [← AddCircle.coe_neg]
  have h := (AddCircle.coe_add_period (1 : ℝ) (-2 / 3 : ℝ)).symm
  norm_num at h ⊢
  exact h

@[simp] private theorem neg_hexagonalHalfPoint :
    -hexagonalHalfPoint = hexagonalHalfPoint := by
  exact neg_eq_iff_add_eq_zero.mpr unitAddCircle_half_add_half

@[simp] private theorem thirdTurn_orderThreeCorner :
    thirdTurnCirclePair hexagonalOrderThreeCorner = hexagonalOrderThreeCorner := by
  apply Prod.ext
  · exact neg_hexagonalThirdPoint
  · change hexagonalTwoThirdPoint - hexagonalThirdPoint = hexagonalThirdPoint
    change ((2 / 3 : ℝ) : UnitAddCircle) - ((1 / 3 : ℝ) : UnitAddCircle) =
      ((1 / 3 : ℝ) : UnitAddCircle)
    rw [← AddCircle.coe_sub]
    congr 1
    norm_num

@[simp] private theorem swap_orderThreeCorner :
    hexagonalSwap hexagonalOrderThreeCorner = -hexagonalOrderThreeCorner := by
  apply Prod.ext <;> simp [hexagonalSwap, hexagonalOrderThreeCorner]

@[simp] private theorem neg_orderThreeCorner :
    -hexagonalOrderThreeCorner = hexagonalOrderThreeOther := by
  apply Prod.ext <;>
    simp [hexagonalOrderThreeCorner, hexagonalOrderThreeOther]

@[simp] private theorem neg_orderThreeOther :
    -hexagonalOrderThreeOther = hexagonalOrderThreeCorner := by
  apply Prod.ext <;>
    simp [hexagonalOrderThreeCorner, hexagonalOrderThreeOther]

@[simp] private theorem thirdTurn_orderThreeOther :
    thirdTurnCirclePair hexagonalOrderThreeOther = hexagonalOrderThreeOther := by
  apply Prod.ext
  · exact neg_hexagonalTwoThirdPoint
  · change hexagonalThirdPoint - hexagonalTwoThirdPoint = hexagonalTwoThirdPoint
    change ((1 / 3 : ℝ) : UnitAddCircle) - ((2 / 3 : ℝ) : UnitAddCircle) =
      ((2 / 3 : ℝ) : UnitAddCircle)
    rw [← AddCircle.coe_sub]
    calc
      (((1 / 3 : ℝ) - 2 / 3 : ℝ) : UnitAddCircle) =
          ((-1 / 3 : ℝ) : UnitAddCircle) := by congr 1; norm_num
      _ = ((2 / 3 : ℝ) : UnitAddCircle) := by
        have h := (AddCircle.coe_add_period (1 : ℝ) (-1 / 3 : ℝ)).symm
        norm_num at h
        calc
          ((-1 / 3 : ℝ) : UnitAddCircle) =
              ((-(1 / 3) : ℝ) : UnitAddCircle) := by congr 1; ring
          _ = ((2 / 3 : ℝ) : UnitAddCircle) :=
            (AddCircle.coe_neg (1 : ℝ) (x := (1 / 3 : ℝ))).trans h

@[simp] private theorem thirdTurn_orderTwoCorner :
    thirdTurnCirclePair hexagonalOrderTwoCorner = hexagonalOrderTwoFirst := by
  apply Prod.ext <;>
    simp [thirdTurnCirclePair, hexagonalOrderTwoCorner, hexagonalOrderTwoFirst]

@[simp] private theorem thirdTurn_orderTwoFirst :
    thirdTurnCirclePair hexagonalOrderTwoFirst = hexagonalOrderTwoSecond := by
  apply Prod.ext <;>
    simp [thirdTurnCirclePair, hexagonalOrderTwoFirst, hexagonalOrderTwoSecond]

@[simp] private theorem thirdTurn_orderTwoSecond :
    thirdTurnCirclePair hexagonalOrderTwoSecond = hexagonalOrderTwoCorner := by
  apply Prod.ext <;>
    simp [thirdTurnCirclePair, hexagonalOrderTwoSecond, hexagonalOrderTwoCorner]

@[simp] private theorem swap_orderTwoCorner :
    hexagonalSwap hexagonalOrderTwoCorner = hexagonalOrderTwoCorner := by
  rfl

@[simp] private theorem neg_orderTwoCorner :
    -hexagonalOrderTwoCorner = hexagonalOrderTwoCorner := by
  apply Prod.ext <;> simp [hexagonalOrderTwoCorner]

@[simp] private theorem neg_orderTwoFirst :
    -hexagonalOrderTwoFirst = hexagonalOrderTwoFirst := by
  apply Prod.ext <;> simp [hexagonalOrderTwoFirst]

@[simp] private theorem neg_orderTwoSecond :
    -hexagonalOrderTwoSecond = hexagonalOrderTwoSecond := by
  apply Prod.ext <;> simp [hexagonalOrderTwoSecond]

private theorem hexagonalThirdPoint_ne_zero : hexagonalThirdPoint ≠ 0 := by
  intro h
  have hn : ‖hexagonalThirdPoint‖ = 1 / 3 := by
    change ‖((1 / 3 : ℝ) : UnitAddCircle)‖ = 1 / 3
    rw [(AddCircle.norm_coe_eq_abs_iff _ one_ne_zero).mpr (by norm_num),
      abs_of_nonneg (by norm_num)]
  have hz := congrArg norm h
  rw [hn, norm_zero] at hz
  norm_num at hz

private theorem hexagonalTwoThirdPoint_ne_zero : hexagonalTwoThirdPoint ≠ 0 := by
  intro h
  apply hexagonalThirdPoint_ne_zero
  rw [← neg_hexagonalTwoThirdPoint, h, neg_zero]

private theorem hexagonalHalfPoint_ne_zero : hexagonalHalfPoint ≠ 0 := by
  intro h
  have hn : ‖hexagonalHalfPoint‖ = 1 / 2 := by
    simpa [hexagonalHalfPoint] using AddCircle.norm_half_period_eq (p := (1 : ℝ))
  have hz := congrArg norm h
  rw [hn, norm_zero] at hz
  norm_num at hz

private theorem hexagonalThirdPoint_ne_half :
    hexagonalThirdPoint ≠ hexagonalHalfPoint := by
  intro h
  have hIthird : (1 / 3 : ℝ) ∈ Ico (0 : ℝ) (0 + 1) := by norm_num
  have hIhalf : (1 / 2 : ℝ) ∈ Ico (0 : ℝ) (0 + 1) := by norm_num
  have he := (AddCircle.coe_eq_coe_iff_of_mem_Ico hIthird hIhalf).mp h
  norm_num at he

private theorem hexagonalThirdPoint_ne_twoThird :
    hexagonalThirdPoint ≠ hexagonalTwoThirdPoint := by
  intro h
  have hIthird : (1 / 3 : ℝ) ∈ Ico (0 : ℝ) (0 + 1) := by norm_num
  have hItwo : (2 / 3 : ℝ) ∈ Ico (0 : ℝ) (0 + 1) := by norm_num
  have he := (AddCircle.coe_eq_coe_iff_of_mem_Ico hIthird hItwo).mp h
  norm_num at he

private theorem hexagonalOrderThreeOther_ne_corner :
    hexagonalOrderThreeOther ≠ hexagonalOrderThreeCorner := by
  intro h
  exact hexagonalThirdPoint_ne_twoThird
    (by simpa [hexagonalOrderThreeOther, hexagonalOrderThreeCorner] using
      congrArg Prod.fst h)

private theorem hexagonalOrderTwoFirst_ne_corner :
    hexagonalOrderTwoFirst ≠ hexagonalOrderTwoCorner := by
  intro h
  exact hexagonalHalfPoint_ne_zero
    (by simpa [hexagonalOrderTwoFirst, hexagonalOrderTwoCorner] using
      congrArg Prod.snd h.symm)

private theorem hexagonalOrderTwoSecond_ne_corner :
    hexagonalOrderTwoSecond ≠ hexagonalOrderTwoCorner := by
  intro h
  exact hexagonalHalfPoint_ne_zero
    (by simpa [hexagonalOrderTwoSecond, hexagonalOrderTwoCorner] using
      congrArg Prod.fst h.symm)

/-- The order-six corner is the singleton origin orbit. -/
theorem hexagonal_orbitRel_zeroCorner_iff (p : UnitAddCircle × UnitAddCircle) :
    HexagonalDihedralRel p hexagonalZeroCorner ↔ p = hexagonalZeroCorner := by
  simp [HexagonalDihedralRel, HexagonalRotationRel, PeriodThirdTurnRel,
    hexagonalSwap, hexagonalZeroCorner, thirdTurnCirclePair]

/-- The order-three corner orbit consists of the two nonzero third-period
points fixed by the third turn. -/
theorem hexagonal_orbitRel_orderThreeCorner_iff
    (p : UnitAddCircle × UnitAddCircle) :
    HexagonalDihedralRel p hexagonalOrderThreeCorner ↔
      p = hexagonalOrderThreeCorner ∨ p = hexagonalOrderThreeOther := by
  simp [HexagonalDihedralRel, HexagonalRotationRel, PeriodThirdTurnRel]
  tauto

/-- The order-two corner orbit is the set of three nonzero two-torsion
points. -/
theorem hexagonal_orbitRel_orderTwoCorner_iff
    (p : UnitAddCircle × UnitAddCircle) :
    HexagonalDihedralRel p hexagonalOrderTwoCorner ↔
      p = hexagonalOrderTwoCorner ∨ p = hexagonalOrderTwoFirst ∨
        p = hexagonalOrderTwoSecond := by
  simp [HexagonalDihedralRel, HexagonalRotationRel, PeriodThirdTurnRel]

/-- The three mirror-corner representatives lie in distinct dihedral orbits. -/
theorem hexagonal_corner_orbits_pairwise_distinct :
    ¬ HexagonalDihedralRel hexagonalZeroCorner hexagonalOrderThreeCorner ∧
    ¬ HexagonalDihedralRel hexagonalZeroCorner hexagonalOrderTwoCorner ∧
    ¬ HexagonalDihedralRel hexagonalOrderThreeCorner hexagonalOrderTwoCorner := by
  constructor
  · rw [hexagonal_orbitRel_orderThreeCorner_iff]
    rintro (h | h)
    · exact hexagonalThirdPoint_ne_zero
        (by simpa [hexagonalZeroCorner, hexagonalOrderThreeCorner] using
          congrArg Prod.snd h.symm)
    · exact hexagonalThirdPoint_ne_zero
        (by simpa [hexagonalZeroCorner, hexagonalOrderThreeOther] using
          congrArg Prod.fst h.symm)
  constructor
  · rw [hexagonal_orbitRel_orderTwoCorner_iff]
    rintro (h | h | h)
    · exact hexagonalHalfPoint_ne_zero
        (by simpa [hexagonalZeroCorner, hexagonalOrderTwoCorner] using
          congrArg Prod.fst h.symm)
    · exact hexagonalHalfPoint_ne_zero
        (by simpa [hexagonalZeroCorner, hexagonalOrderTwoFirst] using
          congrArg Prod.fst h.symm)
    · exact hexagonalHalfPoint_ne_zero
        (by simpa [hexagonalZeroCorner, hexagonalOrderTwoSecond] using
          congrArg Prod.snd h.symm)
  · rw [hexagonal_orbitRel_orderTwoCorner_iff]
    rintro (h | h | h)
    · exact hexagonalThirdPoint_ne_half
        (by simpa [hexagonalOrderThreeCorner, hexagonalOrderTwoCorner] using
          congrArg Prod.snd h)
    · exact hexagonalThirdPoint_ne_zero
        (by simpa [hexagonalOrderThreeCorner, hexagonalOrderTwoFirst] using
          congrArg Prod.snd h)
    · exact hexagonalTwoThirdPoint_ne_zero
        (by simpa [hexagonalOrderThreeCorner, hexagonalOrderTwoSecond] using
          congrArg Prod.fst h)

/-- The finite set of normal forms fixing a point. -/
noncomputable def hexagonalStabilizerIndices
    (p : UnitAddCircle × UnitAddCircle) : Finset HexagonalDihedralIndex :=
  Finset.univ.filter fun g => hexagonalDihedralMap g p = p

@[simp] private theorem hexagonalDihedralMap_zeroCorner
    (g : HexagonalDihedralIndex) :
    hexagonalDihedralMap g hexagonalZeroCorner = hexagonalZeroCorner := by
  rcases g with ⟨i, j, k⟩
  fin_cases i <;> cases j <;> cases k <;>
    simp [hexagonalDihedralMap, thirdTurnNormalForm, hexagonalZeroCorner,
      hexagonalSwap, thirdTurnCirclePair]

private theorem hexagonalDihedralMap_orderThree_eq_iff
    (g : HexagonalDihedralIndex) :
    hexagonalDihedralMap g hexagonalOrderThreeCorner = hexagonalOrderThreeCorner ↔
      g.2.1 = g.2.2 := by
  rcases g with ⟨i, j, k⟩
  fin_cases i <;> cases j <;> cases k <;>
    simp [hexagonalDihedralMap, thirdTurnNormalForm,
      hexagonalOrderThreeOther_ne_corner]

private theorem hexagonalDihedralMap_orderTwo_eq_iff
    (g : HexagonalDihedralIndex) :
    hexagonalDihedralMap g hexagonalOrderTwoCorner = hexagonalOrderTwoCorner ↔
      g.1 = 0 := by
  rcases g with ⟨i, j, k⟩
  fin_cases i <;> cases j <;> cases k <;>
    simp [hexagonalDihedralMap, thirdTurnNormalForm,
      hexagonalOrderTwoFirst_ne_corner, hexagonalOrderTwoSecond_ne_corner]

/-- All twelve normal forms fix the order-six corner. -/
theorem card_hexagonalStabilizerIndices_zeroCorner :
    (hexagonalStabilizerIndices hexagonalZeroCorner).card = 12 := by
  classical
  have h : hexagonalStabilizerIndices hexagonalZeroCorner = Finset.univ := by
    ext g
    simp [hexagonalStabilizerIndices]
  rw [h]
  decide

/-- Six normal forms fix the order-three mirror corner. -/
theorem card_hexagonalStabilizerIndices_orderThreeCorner :
    (hexagonalStabilizerIndices hexagonalOrderThreeCorner).card = 6 := by
  classical
  have h : hexagonalStabilizerIndices hexagonalOrderThreeCorner =
      Finset.univ.filter fun g : HexagonalDihedralIndex => g.2.1 = g.2.2 := by
    ext g
    simp [hexagonalStabilizerIndices, hexagonalDihedralMap_orderThree_eq_iff]
  rw [h]
  decide

/-- Four normal forms fix the order-two mirror corner. -/
theorem card_hexagonalStabilizerIndices_orderTwoCorner :
    (hexagonalStabilizerIndices hexagonalOrderTwoCorner).card = 4 := by
  classical
  have h : hexagonalStabilizerIndices hexagonalOrderTwoCorner =
      Finset.univ.filter fun g : HexagonalDihedralIndex => g.1 = 0 := by
    ext g
    simp [hexagonalStabilizerIndices, hexagonalDihedralMap_orderTwo_eq_iff]
  rw [h]
  decide

/-- All three corner representatives lie on the mirror circle. -/
theorem hexagonal_corner_representatives_on_boundary :
    ‖(hexagonalDihedralFold hexagonalZeroCorner : ℂ)‖ = 1 ∧
      ‖(hexagonalDihedralFold hexagonalOrderThreeCorner : ℂ)‖ = 1 ∧
      ‖(hexagonalDihedralFold hexagonalOrderTwoCorner : ℂ)‖ = 1 := by
  simp only [norm_hexagonalDihedralFold_eq_one_iff]
  refine ⟨?_, ?_, ?_⟩
  · exact Or.inl (Or.inl rfl)
  · rw [swap_orderThreeCorner]
    exact Or.inr (Or.inl (neg_neg _).symm)
  · rw [swap_orderTwoCorner]
    exact Or.inl (Or.inl rfl)

end MinMax.FlatTorus
