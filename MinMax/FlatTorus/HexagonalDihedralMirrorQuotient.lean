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

end MinMax.FlatTorus
