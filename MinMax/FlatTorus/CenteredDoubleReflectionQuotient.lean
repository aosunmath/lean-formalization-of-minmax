import MinMax.FlatTorus.RectangularDoubleReflectionQuotient
import MinMax.FlatTorus.SphereRotationQuotient

/-!
# The centered double-reflection quotient

The diagonal half-period quotient of the product of two period-one circles
carries the two coordinate reflections.  After folding the reflections, the
remaining diagonal translation is the central half-turn of a square.  This
module identifies that quotient with a closed disk and verifies its `2*22`
singular strata.
-/

namespace MinMax.FlatTorus

open Complex Filter Function Metric Set Topology

noncomputable section

private instance : Fact (0 < (1 : ℝ)) := ⟨one_pos⟩

/-- The square obtained by independently folding the two circle coordinates. -/
abbrev CenteredMirrorSquare := RectangularMirrorInterval × RectangularMirrorInterval

/-- The residual diagonal half-period translation on the folded square. -/
def centeredSquareHalfTurn (p : CenteredMirrorSquare) : CenteredMirrorSquare :=
  (reverseHalfInterval p.1, reverseHalfInterval p.2)

theorem involutive_centeredSquareHalfTurn : Involutive centeredSquareHalfTurn := fun p =>
  Prod.ext (involutive_reverseHalfInterval p.1) (involutive_reverseHalfInterval p.2)

/-- Center the half-unit square at the origin and rescale it to `[-1,1]²`. -/
def centeredSquareComplex (p : CenteredMirrorSquare) : ℂ :=
  (4 * p.1.val - 1 : ℝ) + (4 * p.2.val - 1 : ℝ) * Complex.I

@[simp] theorem centeredSquareComplex_re (p : CenteredMirrorSquare) :
    (centeredSquareComplex p).re = 4 * p.1.val - 1 := by
  simp [centeredSquareComplex, Complex.add_re, Complex.mul_re]

@[simp] theorem centeredSquareComplex_im (p : CenteredMirrorSquare) :
    (centeredSquareComplex p).im = 4 * p.2.val - 1 := by
  simp [centeredSquareComplex, Complex.add_im, Complex.mul_im]

theorem continuous_centeredSquareComplex : Continuous centeredSquareComplex := by
  exact (Complex.continuous_ofReal.comp
      ((continuous_subtype_val.comp continuous_fst).const_mul 4 |>.sub continuous_const)).add
    ((Complex.continuous_ofReal.comp
      ((continuous_subtype_val.comp continuous_snd).const_mul 4 |>.sub continuous_const)).mul_const Complex.I)

theorem centeredSquareComplex_injective : Injective centeredSquareComplex := by
  rintro ⟨s, t⟩ ⟨u, v⟩ h
  apply Prod.ext <;> apply Subtype.ext
  · have := congrArg Complex.re h
    simp only [centeredSquareComplex_re] at this
    linarith
  · have := congrArg Complex.im h
    simp only [centeredSquareComplex_im] at this
    linarith

/-- The Minkowski gauge of the centered square. -/
def centeredSquareGauge (z : ℂ) : ℝ := max |z.re| |z.im|

theorem centeredSquareGauge_nonneg (z : ℂ) : 0 ≤ centeredSquareGauge z :=
  (abs_nonneg z.re).trans (le_max_left _ _)

@[simp] theorem centeredSquareGauge_zero : centeredSquareGauge 0 = 0 := by
  simp [centeredSquareGauge]

theorem centeredSquareGauge_pos {z : ℂ} (hz : z ≠ 0) : 0 < centeredSquareGauge z := by
  change 0 < max |z.re| |z.im|
  rw [lt_max_iff]
  by_contra! h
  apply hz
  apply Complex.ext
  · simpa using abs_eq_zero.mp (le_antisymm h.1 (abs_nonneg _))
  · simpa using abs_eq_zero.mp (le_antisymm h.2 (abs_nonneg _))

theorem continuous_centeredSquareGauge : Continuous centeredSquareGauge :=
  Complex.continuous_re.abs.max Complex.continuous_im.abs

theorem centeredSquareGauge_smul (r : ℝ) (hr : 0 ≤ r) (z : ℂ) :
    centeredSquareGauge (r • z) = r * centeredSquareGauge z := by
  simp only [centeredSquareGauge, Complex.smul_re, Complex.smul_im, smul_eq_mul,
    abs_mul, abs_of_nonneg hr]
  rcases le_total |z.re| |z.im| with h | h
  · rw [max_eq_right h, max_eq_right (mul_le_mul_of_nonneg_left h hr)]
  · rw [max_eq_left h, max_eq_left (mul_le_mul_of_nonneg_left h hr)]

theorem centeredSquareGauge_center_le_one (p : CenteredMirrorSquare) :
    centeredSquareGauge (centeredSquareComplex p) ≤ 1 := by
  rw [centeredSquareGauge, centeredSquareComplex_re, centeredSquareComplex_im, max_le_iff]
  constructor <;> rw [abs_le] <;> constructor <;> linarith [p.1.property.1, p.1.property.2,
    p.2.property.1, p.2.property.2]

theorem exists_centeredSquareComplex_eq (z : ℂ) (hz : centeredSquareGauge z ≤ 1) :
    ∃ p : CenteredMirrorSquare, centeredSquareComplex p = z := by
  have hre : |z.re| ≤ 1 := (le_max_left _ _).trans hz
  have him : |z.im| ≤ 1 := (le_max_right _ _).trans hz
  let s : RectangularMirrorInterval := ⟨(z.re + 1) / 4, by
    constructor <;> have := (abs_le.mp hre) <;> linarith⟩
  let t : RectangularMirrorInterval := ⟨(z.im + 1) / 4, by
    constructor <;> have := (abs_le.mp him) <;> linarith⟩
  refine ⟨(s, t), ?_⟩
  apply Complex.ext <;> simp [s, t] <;> ring

theorem centeredSquareComplex_halfTurn (p : CenteredMirrorSquare) :
    centeredSquareComplex (centeredSquareHalfTurn p) = -centeredSquareComplex p := by
  apply Complex.ext <;> simp [centeredSquareHalfTurn, reverseHalfInterval]
  all_goals ring

/-- Radial normalization of the centered square to the Euclidean unit disk. -/
def centeredSquareRadialNormalize (z : ℂ) : ℂ :=
  (centeredSquareGauge z / ‖z‖) • z

theorem norm_centeredSquareRadialNormalize (z : ℂ) :
    ‖centeredSquareRadialNormalize z‖ = centeredSquareGauge z := by
  by_cases hz : z = 0
  · simp [hz, centeredSquareRadialNormalize]
  · rw [centeredSquareRadialNormalize, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg (div_nonneg (centeredSquareGauge_nonneg z) (norm_nonneg z)),
      div_mul_cancel₀ _ (norm_ne_zero_iff.mpr hz)]

theorem continuous_centeredSquareRadialNormalize : Continuous centeredSquareRadialNormalize := by
  apply continuous_iff_continuousAt.mpr
  intro z
  by_cases hz : z = 0
  · subst z
    have h : centeredSquareRadialNormalize 0 = 0 := by simp [centeredSquareRadialNormalize]
    change Tendsto centeredSquareRadialNormalize (𝓝 0) (𝓝 (centeredSquareRadialNormalize 0))
    rw [h, tendsto_zero_iff_norm_tendsto_zero]
    simpa only [norm_centeredSquareRadialNormalize, centeredSquareGauge_zero] using
      (continuous_centeredSquareGauge.continuousAt (x := (0 : ℂ))).tendsto
  · exact ((continuous_centeredSquareGauge.continuousAt (x := z)).div continuous_norm.continuousAt
      (norm_ne_zero_iff.mpr hz)).smul continuous_id.continuousAt

theorem centeredSquareRadialNormalize_injective : Injective centeredSquareRadialNormalize := by
  have hInv (z : ℂ) :
      (‖centeredSquareRadialNormalize z‖ /
        centeredSquareGauge (centeredSquareRadialNormalize z)) •
          centeredSquareRadialNormalize z = z := by
    by_cases hz : z = 0
    · simp [hz, centeredSquareRadialNormalize]
    · let r := centeredSquareGauge z / ‖z‖
      have hr : 0 < r := div_pos (centeredSquareGauge_pos hz) (norm_pos_iff.mpr hz)
      change (‖r • z‖ / centeredSquareGauge (r • z)) • (r • z) = z
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos hr, centeredSquareGauge_smul r hr.le,
        mul_div_mul_left _ _ hr.ne', smul_smul, div_mul_div_comm,
        mul_comm ‖z‖ (centeredSquareGauge z),
        div_self (mul_ne_zero (centeredSquareGauge_pos hz).ne' (norm_ne_zero_iff.mpr hz)), one_smul]
  exact (show LeftInverse
    (fun z => (‖z‖ / centeredSquareGauge z) • z) centeredSquareRadialNormalize from hInv).injective

theorem centeredSquareGauge_neg (z : ℂ) : centeredSquareGauge (-z) = centeredSquareGauge z := by
  simp [centeredSquareGauge]

theorem centeredSquareRadialNormalize_neg (z : ℂ) :
    centeredSquareRadialNormalize (-z) = -centeredSquareRadialNormalize z := by
  simp [centeredSquareRadialNormalize, centeredSquareGauge_neg, Complex.real_smul]

theorem exists_centeredSquareRadialNormalize_eq (w : ℂ) (hw : ‖w‖ ≤ 1) :
    ∃ p : CenteredMirrorSquare,
      centeredSquareRadialNormalize (centeredSquareComplex p) = w := by
  let r := ‖w‖ / centeredSquareGauge w
  have hr : 0 ≤ r := div_nonneg (norm_nonneg _) (centeredSquareGauge_nonneg _)
  have hG : centeredSquareGauge (r • w) = ‖w‖ := by
    rw [centeredSquareGauge_smul r hr]
    by_cases h : w = 0
    · simp [r, h]
    · exact div_mul_cancel₀ _ (centeredSquareGauge_pos h).ne'
  obtain ⟨p, hp⟩ := exists_centeredSquareComplex_eq (r • w) (hG.trans_le hw)
  refine ⟨p, ?_⟩
  rw [hp]
  by_cases hn : w = 0
  · simp [hn, centeredSquareRadialNormalize]
  · have hr₀ : 0 < r := div_pos (norm_pos_iff.mpr hn) (centeredSquareGauge_pos hn)
    rw [centeredSquareRadialNormalize, hG, norm_smul, Real.norm_eq_abs, abs_of_pos hr₀,
      smul_smul, div_mul_eq_mul_div, mul_comm ‖w‖ r,
      div_self (mul_ne_zero hr₀.ne' (norm_ne_zero_iff.mpr hn)), one_smul]

/-- The centered square folded to a disk, with precisely central half-turn fibers. -/
def centeredSquareDiskFold (p : CenteredMirrorSquare) : closedBall (0 : ℂ) 1 :=
  ⟨complexRadialSquare (centeredSquareRadialNormalize (centeredSquareComplex p)), by
    rw [mem_closedBall, dist_zero_right, norm_complexRadialSquare,
      norm_centeredSquareRadialNormalize]
    exact centeredSquareGauge_center_le_one p⟩

theorem continuous_centeredSquareDiskFold : Continuous centeredSquareDiskFold :=
  (continuous_complexRadialSquare.comp
    (continuous_centeredSquareRadialNormalize.comp continuous_centeredSquareComplex)).subtype_mk _

theorem centeredSquareDiskFold_surjective : Surjective centeredSquareDiskFold := by
  intro z
  obtain ⟨w, hw⟩ := complexRadialSquare_surjective z.val
  have hn : ‖w‖ ≤ 1 := by
    rw [← norm_complexRadialSquare w, hw]
    simpa only [mem_closedBall, dist_zero_right] using z.property
  obtain ⟨p, hp⟩ := exists_centeredSquareRadialNormalize_eq w hn
  exact ⟨p, Subtype.ext (by simp only [centeredSquareDiskFold, hp, hw])⟩

theorem centeredSquareDiskFold_eq_iff (p q : CenteredMirrorSquare) :
    centeredSquareDiskFold p = centeredSquareDiskFold q ↔
      p = q ∨ p = centeredSquareHalfTurn q := by
  rw [Subtype.ext_iff]
  change complexRadialSquare (centeredSquareRadialNormalize (centeredSquareComplex p)) =
      complexRadialSquare (centeredSquareRadialNormalize (centeredSquareComplex q)) ↔ _
  rw [complexRadialSquare_eq_iff]
  constructor
  · rintro (h | h)
    · exact Or.inl (centeredSquareComplex_injective
        (centeredSquareRadialNormalize_injective h))
    · right
      apply centeredSquareComplex_injective
      apply centeredSquareRadialNormalize_injective
      rw [centeredSquareComplex_halfTurn, centeredSquareRadialNormalize_neg, h]
  · rintro (rfl | rfl)
    · exact Or.inl rfl
    · rw [centeredSquareComplex_halfTurn, centeredSquareRadialNormalize_neg]
      exact Or.inr rfl

/-- The quotient of the mirror square by its central half-turn is a closed disk. -/
noncomputable def centeredSquareOrbitHomeomorphDisk :
    Quotient (involutionOrbitSetoid centeredSquareHalfTurn involutive_centeredSquareHalfTurn) ≃ₜ
      closedBall (0 : ℂ) 1 :=
  involutionOrbitHomeomorph centeredSquareHalfTurn involutive_centeredSquareHalfTurn
    centeredSquareDiskFold continuous_centeredSquareDiskFold
    centeredSquareDiskFold_surjective centeredSquareDiskFold_eq_iff

/-- The diagonal half-period in the product of period-one circles. -/
abbrev centeredDiagonalHalfPeriod : UnitAddCircle × UnitAddCircle :=
  (((1 / 2 : ℝ) : UnitAddCircle), ((1 / 2 : ℝ) : UnitAddCircle))

private theorem neg_centeredHalfPeriod :
    -((1 / 2 : ℝ) : UnitAddCircle) = ((1 / 2 : ℝ) : UnitAddCircle) :=
  neg_eq_iff_add_eq_zero.mpr unitAddCircle_half_add_half

/-- The deck involution whose quotient is the centered rectangular torus. -/
def centeredDiagonalShift (p : UnitAddCircle × UnitAddCircle) :
    UnitAddCircle × UnitAddCircle := p + centeredDiagonalHalfPeriod

theorem involutive_centeredDiagonalShift : Involutive centeredDiagonalShift := fun p => by
  apply Prod.ext
  · change (p.1 + ((1 / 2 : ℝ) : UnitAddCircle)) + ((1 / 2 : ℝ) : UnitAddCircle) = p.1
    rw [add_assoc, unitAddCircle_half_add_half, add_zero]
  · change (p.2 + ((1 / 2 : ℝ) : UnitAddCircle)) + ((1 / 2 : ℝ) : UnitAddCircle) = p.2
    rw [add_assoc, unitAddCircle_half_add_half, add_zero]

/-- The explicit centered rectangular torus model. -/
abbrev CenteredCirclePair :=
  Quotient (involutionOrbitSetoid centeredDiagonalShift involutive_centeredDiagonalShift)

/-- Coordinate sign changes before passing to the centered torus. -/
def centeredReflectionMap (g : RectangularReflectionGroup)
    (p : UnitAddCircle × UnitAddCircle) : UnitAddCircle × UnitAddCircle :=
  (if g.first then -p.1 else p.1, if g.second then -p.2 else p.2)

@[simp] theorem centeredReflectionMap_one (p : UnitAddCircle × UnitAddCircle) :
    centeredReflectionMap 1 p = p := by
  simp [centeredReflectionMap]

theorem centeredReflectionMap_mul (g h : RectangularReflectionGroup)
    (p : UnitAddCircle × UnitAddCircle) :
    centeredReflectionMap (g * h) p = centeredReflectionMap g (centeredReflectionMap h p) := by
  rcases g with ⟨g₁, g₂⟩
  rcases h with ⟨h₁, h₂⟩
  change centeredReflectionMap ⟨g₁ != h₁, g₂ != h₂⟩ p =
    centeredReflectionMap ⟨g₁, g₂⟩ (centeredReflectionMap ⟨h₁, h₂⟩ p)
  cases g₁ <;> cases g₂ <;> cases h₁ <;> cases h₂ <;>
    simp [centeredReflectionMap]

theorem centeredReflectionMap_shift (g : RectangularReflectionGroup)
    (p : UnitAddCircle × UnitAddCircle) :
    centeredReflectionMap g (centeredDiagonalShift p) =
      centeredDiagonalShift (centeredReflectionMap g p) := by
  rcases g with ⟨g₁, g₂⟩
  rcases p with ⟨x, y⟩
  cases g₁ <;> cases g₂ <;>
    apply Prod.ext <;>
      simp [centeredReflectionMap, centeredDiagonalShift, centeredDiagonalHalfPeriod,
        add_comm]
  all_goals simpa [div_eq_mul_inv] using neg_centeredHalfPeriod

theorem centeredReflectionMap_eq_smul (g : RectangularReflectionGroup)
    (p : UnitAddCircle × UnitAddCircle) : centeredReflectionMap g p = g • p := by
  rcases g with ⟨g₁, g₂⟩
  cases g₁ <;> cases g₂ <;> rfl

private def centeredReflectionOnQuotient (g : RectangularReflectionGroup) :
    CenteredCirclePair → CenteredCirclePair :=
  Quotient.map (centeredReflectionMap g) (by
    intro p q h
    rcases h with h | h
    · exact Or.inl (congrArg (centeredReflectionMap g) h)
    · exact Or.inr ((congrArg (centeredReflectionMap g) h).trans
        (centeredReflectionMap_shift g q)))

/-- The effective four-element coordinate-reflection action on the centered torus. -/
@[reducible] def centeredReflectionMulAction :
    MulAction RectangularReflectionGroup CenteredCirclePair where
  smul := centeredReflectionOnQuotient
  one_smul x := by
    induction x using Quotient.inductionOn with
    | h p => exact congrArg Quotient.mk'' (centeredReflectionMap_one p)
  mul_smul g h x := by
    induction x using Quotient.inductionOn with
    | h p => exact congrArg Quotient.mk'' (centeredReflectionMap_mul g h p)

attribute [instance] centeredReflectionMulAction

theorem rectangularDoubleReflectionFold_shift (p : UnitAddCircle × UnitAddCircle) :
    rectangularDoubleReflectionFold (centeredDiagonalShift p) =
      centeredSquareHalfTurn (rectangularDoubleReflectionFold p) := by
  apply Prod.ext <;> apply Subtype.ext
  · exact unitAddCircle_norm_add_half p.1
  · exact unitAddCircle_norm_add_half p.2

private def centeredCoverDiskFold (p : UnitAddCircle × UnitAddCircle) :
    closedBall (0 : ℂ) 1 := centeredSquareDiskFold (rectangularDoubleReflectionFold p)

private theorem continuous_centeredCoverDiskFold : Continuous centeredCoverDiskFold :=
  continuous_centeredSquareDiskFold.comp continuous_rectangularDoubleReflectionFold

private theorem centeredCoverDiskFold_shift (p : UnitAddCircle × UnitAddCircle) :
    centeredCoverDiskFold (centeredDiagonalShift p) = centeredCoverDiskFold p := by
  apply (centeredSquareDiskFold_eq_iff _ _).mpr
  exact Or.inr (rectangularDoubleReflectionFold_shift p)

/-- The disk-valued fold on the centered torus. -/
def centeredDoubleReflectionFold : CenteredCirclePair → closedBall (0 : ℂ) 1 :=
  Quotient.lift centeredCoverDiskFold fun p q h => by
    rcases h with rfl | h
    · rfl
    · rw [h, centeredCoverDiskFold_shift]

theorem continuous_centeredDoubleReflectionFold : Continuous centeredDoubleReflectionFold :=
  continuous_quot_lift _ continuous_centeredCoverDiskFold

theorem centeredDoubleReflectionFold_surjective : Surjective centeredDoubleReflectionFold := by
  intro z
  obtain ⟨s, hs⟩ := centeredSquareDiskFold_surjective z
  obtain ⟨p, hp⟩ := rectangularDoubleReflectionFold_surjective s
  exact ⟨Quotient.mk'' p, by
    change centeredSquareDiskFold (rectangularDoubleReflectionFold p) = z
    rw [hp, hs]⟩

theorem centeredDoubleReflectionFold_smul (g : RectangularReflectionGroup)
    (x : CenteredCirclePair) :
    centeredDoubleReflectionFold (g • x) = centeredDoubleReflectionFold x := by
  induction x using Quotient.inductionOn with
  | h p =>
      change centeredCoverDiskFold (centeredReflectionMap g p) = centeredCoverDiskFold p
      apply congrArg centeredSquareDiskFold
      apply (rectangularDoubleReflectionFold_eq_iff _ _).mpr
      rw [MulAction.orbitRel_apply, MulAction.mem_orbit_iff]
      refine ⟨g, ?_⟩
      rw [← centeredReflectionMap_eq_smul]

theorem centeredDoubleReflectionFold_eq_iff (x y : CenteredCirclePair) :
    centeredDoubleReflectionFold x = centeredDoubleReflectionFold y ↔
      MulAction.orbitRel RectangularReflectionGroup CenteredCirclePair x y := by
  induction x, y using Quotient.inductionOn₂ with
  | h p q =>
      constructor
      · intro h
        have hs := (centeredSquareDiskFold_eq_iff
          (rectangularDoubleReflectionFold p) (rectangularDoubleReflectionFold q)).mp h
        rw [MulAction.orbitRel_apply, MulAction.mem_orbit_iff]
        rcases hs with hs | hs
        · obtain ⟨g, hg⟩ := (show MulAction.orbitRel RectangularReflectionGroup
              (UnitAddCircle × UnitAddCircle) p q from
            (rectangularDoubleReflectionFold_eq_iff p q).mp hs)
          refine ⟨g, ?_⟩
          change Quotient.mk'' (centeredReflectionMap g q) = Quotient.mk'' p
          rw [centeredReflectionMap_eq_smul]
          exact congrArg Quotient.mk'' hg
        · have hFold : rectangularDoubleReflectionFold p =
              rectangularDoubleReflectionFold (centeredDiagonalShift q) := by
            rw [rectangularDoubleReflectionFold_shift, hs]
          obtain ⟨g, hg⟩ := (show MulAction.orbitRel RectangularReflectionGroup
                (UnitAddCircle × UnitAddCircle) p (centeredDiagonalShift q) from
              (rectangularDoubleReflectionFold_eq_iff p (centeredDiagonalShift q)).mp hFold)
          refine ⟨g, ?_⟩
          change Quotient.mk'' (centeredReflectionMap g q) = Quotient.mk'' p
          apply Quotient.sound
          right
          calc
            centeredReflectionMap g q = centeredDiagonalShift
                (centeredDiagonalShift (centeredReflectionMap g q)) :=
              (involutive_centeredDiagonalShift _).symm
            _ = centeredDiagonalShift (centeredReflectionMap g (centeredDiagonalShift q)) := by
              rw [centeredReflectionMap_shift]
            _ = centeredDiagonalShift (g • centeredDiagonalShift q) := by
              rw [centeredReflectionMap_eq_smul]
            _ = centeredDiagonalShift p := congrArg centeredDiagonalShift hg
      · intro h
        rw [MulAction.orbitRel_apply, MulAction.mem_orbit_iff] at h
        obtain ⟨g, hg⟩ := h
        rw [← hg, centeredDoubleReflectionFold_smul]

/-- The norm pair on the centered torus, valued in the central half-turn quotient of the square. -/
def centeredDoubleReflectionSquareFold : CenteredCirclePair →
    Quotient (involutionOrbitSetoid centeredSquareHalfTurn involutive_centeredSquareHalfTurn) :=
  Quotient.lift (fun p => Quotient.mk'' (rectangularDoubleReflectionFold p)) fun p q h => by
    rcases h with rfl | h
    · rfl
    · rw [h, rectangularDoubleReflectionFold_shift]
      exact Quotient.sound (Or.inr rfl)

theorem continuous_centeredDoubleReflectionSquareFold :
    Continuous centeredDoubleReflectionSquareFold :=
  continuous_quot_lift _ (continuous_quot_mk.comp continuous_rectangularDoubleReflectionFold)

theorem centeredDoubleReflectionSquareFold_surjective :
    Surjective centeredDoubleReflectionSquareFold := by
  intro z
  induction z using Quotient.inductionOn with
  | h s =>
      obtain ⟨p, hp⟩ := rectangularDoubleReflectionFold_surjective s
      exact ⟨Quotient.mk'' p, by
        change Quotient.mk'' (rectangularDoubleReflectionFold p) = Quotient.mk'' s
        rw [hp]⟩

theorem centeredSquareOrbitHomeomorphDisk_squareFold (x : CenteredCirclePair) :
    centeredSquareOrbitHomeomorphDisk (centeredDoubleReflectionSquareFold x) =
      centeredDoubleReflectionFold x := by
  induction x using Quotient.inductionOn with
  | h p => rfl

theorem centeredDoubleReflectionSquareFold_eq_iff (x y : CenteredCirclePair) :
    centeredDoubleReflectionSquareFold x = centeredDoubleReflectionSquareFold y ↔
      MulAction.orbitRel RectangularReflectionGroup CenteredCirclePair x y := by
  rw [← centeredDoubleReflectionFold_eq_iff]
  constructor
  · intro h
    rw [← centeredSquareOrbitHomeomorphDisk_squareFold,
      ← centeredSquareOrbitHomeomorphDisk_squareFold, h]
  · intro h
    apply centeredSquareOrbitHomeomorphDisk.injective
    rw [centeredSquareOrbitHomeomorphDisk_squareFold,
      centeredSquareOrbitHomeomorphDisk_squareFold, h]

/-- The centered quotient first reduces to the central half-turn quotient of the mirror square. -/
noncomputable def centeredDoubleReflectionQuotientHomeomorphSquareOrbit :
    MulAction.orbitRel.Quotient RectangularReflectionGroup CenteredCirclePair ≃ₜ
      Quotient (involutionOrbitSetoid centeredSquareHalfTurn involutive_centeredSquareHalfTurn) := by
  let : T2Space
      (Quotient (involutionOrbitSetoid centeredSquareHalfTurn involutive_centeredSquareHalfTurn)) :=
    t2Space_involutionOrbitQuotient involutive_centeredSquareHalfTurn
      (((continuous_const.sub continuous_subtype_val).subtype_mk _).comp continuous_fst |>.prodMk
        (((continuous_const.sub continuous_subtype_val).subtype_mk _).comp continuous_snd))
  exact quotientHomeomorphOfFibers
    (MulAction.orbitRel RectangularReflectionGroup CenteredCirclePair)
    centeredDoubleReflectionSquareFold continuous_centeredDoubleReflectionSquareFold
    centeredDoubleReflectionSquareFold_surjective centeredDoubleReflectionSquareFold_eq_iff

/-- The centered double-reflection quotient is a closed disk. -/
noncomputable def centeredDoubleReflectionQuotientHomeomorphDisk :
    MulAction.orbitRel.Quotient RectangularReflectionGroup CenteredCirclePair ≃ₜ
      closedBall (0 : ℂ) 1 :=
  centeredDoubleReflectionQuotientHomeomorphSquareOrbit.trans
    centeredSquareOrbitHomeomorphDisk

private theorem centeredHalfPeriod_ne_zero :
    ((1 / 2 : ℝ) : UnitAddCircle) ≠ 0 := by
  intro h
  have hn := congrArg norm h
  rw [show ‖((1 / 2 : ℝ) : UnitAddCircle)‖ = 1 / 2 by
    simpa only [abs_one] using AddCircle.norm_half_period_eq (p := (1 : ℝ)), norm_zero] at hn
  norm_num at hn

private theorem unitAddCircle_ne_add_half (z : UnitAddCircle) :
    z ≠ z + ((1 / 2 : ℝ) : UnitAddCircle) := by
  intro h
  apply centeredHalfPeriod_ne_zero
  exact add_left_cancel ((add_zero z).trans h).symm

theorem centered_mem_stabilizer_iff (g : RectangularReflectionGroup)
    (p : UnitAddCircle × UnitAddCircle) :
    g ∈ MulAction.stabilizer RectangularReflectionGroup (Quotient.mk'' p : CenteredCirclePair) ↔
      centeredReflectionMap g p = p ∨
        centeredReflectionMap g p = centeredDiagonalShift p := by
  rw [MulAction.mem_stabilizer_iff]
  change Quotient.mk'' (centeredReflectionMap g p) = Quotient.mk'' p ↔ _
  exact Quotient.eq''

/-- The first descended reflection fixes exactly the vertical mirror preimages. -/
theorem centered_firstReflection_mem_stabilizer_iff
    (p : UnitAddCircle × UnitAddCircle) :
    firstReflection ∈ MulAction.stabilizer RectangularReflectionGroup
        (Quotient.mk'' p : CenteredCirclePair) ↔
      ‖p.1‖ = 0 ∨ ‖p.1‖ = 1 / 2 := by
  rw [centered_mem_stabilizer_iff]
  change ((-p.1, p.2) = p ∨
    (-p.1, p.2) = (p.1 + ((1 / 2 : ℝ) : UnitAddCircle),
      p.2 + ((1 / 2 : ℝ) : UnitAddCircle))) ↔ _
  constructor
  · rintro (h | h)
    · exact (unitAddCircle_norm_isEndpoint_iff p.1).mpr (congrArg Prod.fst h).symm
    · exact (unitAddCircle_ne_add_half p.2 (congrArg Prod.snd h)).elim
  · intro h
    exact Or.inl (Prod.ext ((unitAddCircle_norm_isEndpoint_iff p.1).mp h).symm rfl)

/-- The second descended reflection fixes exactly the horizontal mirror preimages. -/
theorem centered_secondReflection_mem_stabilizer_iff
    (p : UnitAddCircle × UnitAddCircle) :
    secondReflection ∈ MulAction.stabilizer RectangularReflectionGroup
        (Quotient.mk'' p : CenteredCirclePair) ↔
      ‖p.2‖ = 0 ∨ ‖p.2‖ = 1 / 2 := by
  rw [centered_mem_stabilizer_iff]
  change ((p.1, -p.2) = p ∨
    (p.1, -p.2) = (p.1 + ((1 / 2 : ℝ) : UnitAddCircle),
      p.2 + ((1 / 2 : ℝ) : UnitAddCircle))) ↔ _
  constructor
  · rintro (h | h)
    · exact (unitAddCircle_norm_isEndpoint_iff p.2).mpr (congrArg Prod.snd h).symm
    · exact (unitAddCircle_ne_add_half p.1 (congrArg Prod.fst h)).elim
  · intro h
    exact Or.inl (Prod.ext rfl ((unitAddCircle_norm_isEndpoint_iff p.2).mp h).symm)

private theorem unitAddCircle_quarter_norm :
    ‖((1 / 4 : ℝ) : UnitAddCircle)‖ = 1 / 4 := by
  rw [(AddCircle.norm_coe_eq_abs_iff _ one_ne_zero).mpr (by norm_num), abs_of_nonneg (by norm_num)]

private theorem unitAddCircle_quarter_add_quarter :
    ((1 / 4 : ℝ) : UnitAddCircle) + ((1 / 4 : ℝ) : UnitAddCircle) =
      ((1 / 2 : ℝ) : UnitAddCircle) := by
  rw [← AddCircle.coe_add]
  norm_num

private theorem centeredHalfPeriod_add_quarter :
    ((1 / 2 : ℝ) : UnitAddCircle) + ((1 / 4 : ℝ) : UnitAddCircle) =
      -((1 / 4 : ℝ) : UnitAddCircle) := by
  apply eq_neg_iff_add_eq_zero.mpr
  rw [add_assoc, unitAddCircle_quarter_add_quarter, unitAddCircle_half_add_half]

private theorem unitAddCircle_eq_neg_add_centeredHalf_iff (z : UnitAddCircle) :
    z = -z + ((1 / 2 : ℝ) : UnitAddCircle) ↔
      z = ((1 / 4 : ℝ) : UnitAddCircle) ∨
      z = -((1 / 4 : ℝ) : UnitAddCircle) := by
  let q : UnitAddCircle := ((1 / 4 : ℝ) : UnitAddCircle)
  constructor
  · intro h
    have hz : z + z = ((1 / 2 : ℝ) : UnitAddCircle) := by
      calc
        z + z = (-z + ((1 / 2 : ℝ) : UnitAddCircle)) + z := congrArg (· + z) h
        _ = ((1 / 2 : ℝ) : UnitAddCircle) := by abel
    have hu : (z - q) + (z - q) = 0 := by
      calc
        (z - q) + (z - q) = (z + z) - (q + q) := by abel
        _ = ((1 / 2 : ℝ) : UnitAddCircle) - ((1 / 2 : ℝ) : UnitAddCircle) := by
          rw [hz, unitAddCircle_quarter_add_quarter]
        _ = 0 := sub_self _
    have hneg : z - q = -(z - q) := eq_neg_iff_add_eq_zero.mpr hu
    rcases (unitAddCircle_eq_neg_iff (z - q)).mp hneg with hzero | hhalf
    · exact Or.inl (sub_eq_zero.mp hzero)
    · right
      have hzq : z = ((1 / 2 : ℝ) : UnitAddCircle) + q := (sub_eq_iff_eq_add).mp hhalf
      exact hzq.trans centeredHalfPeriod_add_quarter
  · rintro (rfl | rfl)
    · rw [← unitAddCircle_quarter_add_quarter]
      abel
    · rw [neg_neg, add_comm, centeredHalfPeriod_add_quarter]

private theorem unitAddCircle_neg_eq_add_centeredHalf_iff (z : UnitAddCircle) :
    -z = z + ((1 / 2 : ℝ) : UnitAddCircle) ↔
      z = ((1 / 4 : ℝ) : UnitAddCircle) ∨
      z = -((1 / 4 : ℝ) : UnitAddCircle) := by
  rw [← unitAddCircle_eq_neg_add_centeredHalf_iff]
  constructor
  · intro h
    have hn := congrArg Neg.neg h
    simpa only [neg_neg, neg_add_rev, neg_centeredHalfPeriod, add_comm] using hn
  · intro h
    have hn := congrArg Neg.neg h
    simpa only [neg_neg, neg_add_rev, neg_centeredHalfPeriod, add_comm] using hn

/-- A lift of the unique interior cone orbit. -/
def IsCenteredConeLift (p : UnitAddCircle × UnitAddCircle) : Prop :=
  (p.1 = ((1 / 4 : ℝ) : UnitAddCircle) ∨
    p.1 = -((1 / 4 : ℝ) : UnitAddCircle)) ∧
  (p.2 = ((1 / 4 : ℝ) : UnitAddCircle) ∨
    p.2 = -((1 / 4 : ℝ) : UnitAddCircle))

theorem isCenteredConeLift_norm (p : UnitAddCircle × UnitAddCircle)
    (hp : IsCenteredConeLift p) : ‖p.1‖ = 1 / 4 ∧ ‖p.2‖ = 1 / 4 := by
  constructor
  · rcases hp.1 with h | h <;> rw [h]
    · exact unitAddCircle_quarter_norm
    · rw [norm_neg, unitAddCircle_quarter_norm]
  · rcases hp.2 with h | h <;> rw [h]
    · exact unitAddCircle_quarter_norm
    · rw [norm_neg, unitAddCircle_quarter_norm]

/-- The product reflection fixes the rectangular corners and the central cone lifts. -/
theorem centered_doubleReflection_mem_stabilizer_iff
    (p : UnitAddCircle × UnitAddCircle) :
    doubleReflectionHalfTurn ∈ MulAction.stabilizer RectangularReflectionGroup
        (Quotient.mk'' p : CenteredCirclePair) ↔
      IsRectangularCorner p ∨ IsCenteredConeLift p := by
  rw [centered_mem_stabilizer_iff]
  change ((-p.1, -p.2) = p ∨
    (-p.1, -p.2) = (p.1 + ((1 / 2 : ℝ) : UnitAddCircle),
      p.2 + ((1 / 2 : ℝ) : UnitAddCircle))) ↔ _
  constructor
  · rintro (h | h)
    · left
      exact ⟨(unitAddCircle_norm_isEndpoint_iff p.1).mpr (congrArg Prod.fst h).symm,
        (unitAddCircle_norm_isEndpoint_iff p.2).mpr (congrArg Prod.snd h).symm⟩
    · right
      exact ⟨(unitAddCircle_neg_eq_add_centeredHalf_iff p.1).mp (congrArg Prod.fst h),
        (unitAddCircle_neg_eq_add_centeredHalf_iff p.2).mp (congrArg Prod.snd h)⟩
  · rintro (h | h)
    · left
      exact Prod.ext ((unitAddCircle_norm_isEndpoint_iff p.1).mp h.1).symm
        ((unitAddCircle_norm_isEndpoint_iff p.2).mp h.2).symm
    · right
      exact Prod.ext ((unitAddCircle_neg_eq_add_centeredHalf_iff p.1).mpr h.1)
        ((unitAddCircle_neg_eq_add_centeredHalf_iff p.2).mpr h.2)

/-- A centered corner still has the full four-element stabilizer. -/
theorem centered_stabilizer_eq_top_of_corner {p : UnitAddCircle × UnitAddCircle}
    (hp : IsRectangularCorner p) :
    MulAction.stabilizer RectangularReflectionGroup (Quotient.mk'' p : CenteredCirclePair) = ⊤ := by
  apply top_unique
  intro g _
  rw [centered_mem_stabilizer_iff]
  left
  rw [centeredReflectionMap_eq_smul]
  exact MulAction.mem_stabilizer_iff.mp (by
    rw [rectangular_stabilizer_eq_top_of_corner hp]
    trivial)

/-- At a central cone lift, the stabilizer is exactly the order-two rotation subgroup. -/
theorem centered_stabilizer_eq_rotation_of_cone {p : UnitAddCircle × UnitAddCircle}
    (hp : IsCenteredConeLift p) :
    MulAction.stabilizer RectangularReflectionGroup (Quotient.mk'' p : CenteredCirclePair) =
      rectangularRotationSubgroup := by
  ext g
  rcases g with ⟨g₁, g₂⟩
  cases g₁ <;> cases g₂
  · change (1 : RectangularReflectionGroup) ∈
        MulAction.stabilizer RectangularReflectionGroup
          (Quotient.mk'' p : CenteredCirclePair) ↔ _
    simp [rectangularRotationSubgroup]
  · change secondReflection ∈ MulAction.stabilizer RectangularReflectionGroup
        (Quotient.mk'' p : CenteredCirclePair) ↔ _
    rw [centered_secondReflection_mem_stabilizer_iff]
    have hn := (isCenteredConeLift_norm p hp).2
    simp [rectangularRotationSubgroup, hn]
  · change firstReflection ∈ MulAction.stabilizer RectangularReflectionGroup
        (Quotient.mk'' p : CenteredCirclePair) ↔ _
    rw [centered_firstReflection_mem_stabilizer_iff]
    have hn := (isCenteredConeLift_norm p hp).1
    simp [rectangularRotationSubgroup, hn]
  · change doubleReflectionHalfTurn ∈ MulAction.stabilizer RectangularReflectionGroup
        (Quotient.mk'' p : CenteredCirclePair) ↔ _
    rw [centered_doubleReflection_mem_stabilizer_iff]
    simp [rectangularRotationSubgroup, hp]

/-- The subgroup generated by the first coordinate reflection. -/
def centeredFirstMirrorSubgroup : Subgroup RectangularReflectionGroup where
  carrier := {g | g.second = false}
  one_mem' := rfl
  mul_mem' := by
    rintro ⟨a₁, a₂⟩ ⟨b₁, b₂⟩ ha hb
    change (a₂ != b₂) = false
    change a₂ = false at ha
    change b₂ = false at hb
    simp [ha, hb]
  inv_mem' := by
    rintro ⟨a₁, a₂⟩ ha
    exact ha

/-- The subgroup generated by the second coordinate reflection. -/
def centeredSecondMirrorSubgroup : Subgroup RectangularReflectionGroup where
  carrier := {g | g.first = false}
  one_mem' := rfl
  mul_mem' := by
    rintro ⟨a₁, a₂⟩ ⟨b₁, b₂⟩ ha hb
    change (a₁ != b₁) = false
    change a₁ = false at ha
    change b₁ = false at hb
    simp [ha, hb]
  inv_mem' := by
    rintro ⟨a₁, a₂⟩ ha
    exact ha

private def centeredFirstMirrorSubgroupEquivBool : centeredFirstMirrorSubgroup ≃ Bool where
  toFun g := g.val.first
  invFun b := ⟨⟨b, false⟩, rfl⟩
  left_inv g := by
    rcases g with ⟨⟨a, b⟩, hb⟩
    apply Subtype.ext
    change (⟨a, false⟩ : RectangularReflectionGroup) = ⟨a, b⟩
    change b = false at hb
    rw [hb]
  right_inv _ := rfl

private def centeredSecondMirrorSubgroupEquivBool : centeredSecondMirrorSubgroup ≃ Bool where
  toFun g := g.val.second
  invFun b := ⟨⟨false, b⟩, rfl⟩
  left_inv g := by
    rcases g with ⟨⟨a, b⟩, ha⟩
    apply Subtype.ext
    change (⟨false, b⟩ : RectangularReflectionGroup) = ⟨a, b⟩
    change a = false at ha
    rw [ha]
  right_inv _ := rfl

theorem natCard_centeredFirstMirrorSubgroup : Nat.card centeredFirstMirrorSubgroup = 2 := by
  rw [Nat.card_congr centeredFirstMirrorSubgroupEquivBool]
  simp

theorem natCard_centeredSecondMirrorSubgroup : Nat.card centeredSecondMirrorSubgroup = 2 := by
  rw [Nat.card_congr centeredSecondMirrorSubgroupEquivBool]
  simp

/-- A noncorner point on a vertical mirror has exactly its order-two reflection stabilizer. -/
theorem centered_stabilizer_eq_first_mirror {p : UnitAddCircle × UnitAddCircle}
    (h₁ : ‖p.1‖ = 0 ∨ ‖p.1‖ = 1 / 2)
    (h₂₀ : ‖p.2‖ ≠ 0) (h₂h : ‖p.2‖ ≠ 1 / 2) :
    MulAction.stabilizer RectangularReflectionGroup (Quotient.mk'' p : CenteredCirclePair) =
      centeredFirstMirrorSubgroup := by
  have hNotCorner : ¬ IsRectangularCorner p := fun h => (h.2.elim h₂₀ h₂h)
  have hNotCone : ¬ IsCenteredConeLift p := by
    intro h
    have hn := (isCenteredConeLift_norm p h).1
    rcases h₁ with h₁ | h₁ <;> rw [h₁] at hn <;> norm_num at hn
  ext g
  rcases g with ⟨g₁, g₂⟩
  cases g₁ <;> cases g₂
  · change (1 : RectangularReflectionGroup) ∈
        MulAction.stabilizer RectangularReflectionGroup
          (Quotient.mk'' p : CenteredCirclePair) ↔ _
    simp [centeredFirstMirrorSubgroup]
  · change secondReflection ∈ MulAction.stabilizer RectangularReflectionGroup
        (Quotient.mk'' p : CenteredCirclePair) ↔ _
    rw [centered_secondReflection_mem_stabilizer_iff]
    change (‖p.2‖ = 0 ∨ ‖p.2‖ = 1 / 2) ↔ (true = false)
    constructor
    · rintro (h | h)
      · exact (h₂₀ h).elim
      · exact (h₂h h).elim
    · intro h
      exact Bool.noConfusion h
  · change firstReflection ∈ MulAction.stabilizer RectangularReflectionGroup
        (Quotient.mk'' p : CenteredCirclePair) ↔ _
    rw [centered_firstReflection_mem_stabilizer_iff]
    change (‖p.1‖ = 0 ∨ ‖p.1‖ = 1 / 2) ↔ (false = false)
    exact ⟨fun _ => rfl, fun _ => h₁⟩
  · change doubleReflectionHalfTurn ∈ MulAction.stabilizer RectangularReflectionGroup
        (Quotient.mk'' p : CenteredCirclePair) ↔ _
    rw [centered_doubleReflection_mem_stabilizer_iff]
    simp [centeredFirstMirrorSubgroup, hNotCorner, hNotCone]

/-- A noncorner point on a horizontal mirror has exactly its order-two reflection stabilizer. -/
theorem centered_stabilizer_eq_second_mirror {p : UnitAddCircle × UnitAddCircle}
    (h₂ : ‖p.2‖ = 0 ∨ ‖p.2‖ = 1 / 2)
    (h₁₀ : ‖p.1‖ ≠ 0) (h₁h : ‖p.1‖ ≠ 1 / 2) :
    MulAction.stabilizer RectangularReflectionGroup (Quotient.mk'' p : CenteredCirclePair) =
      centeredSecondMirrorSubgroup := by
  have hNotCorner : ¬ IsRectangularCorner p := fun h => (h.1.elim h₁₀ h₁h)
  have hNotCone : ¬ IsCenteredConeLift p := by
    intro h
    have hn := (isCenteredConeLift_norm p h).2
    rcases h₂ with h₂ | h₂ <;> rw [h₂] at hn <;> norm_num at hn
  ext g
  rcases g with ⟨g₁, g₂⟩
  cases g₁ <;> cases g₂
  · change (1 : RectangularReflectionGroup) ∈
        MulAction.stabilizer RectangularReflectionGroup
          (Quotient.mk'' p : CenteredCirclePair) ↔ _
    simp [centeredSecondMirrorSubgroup]
  · change secondReflection ∈ MulAction.stabilizer RectangularReflectionGroup
        (Quotient.mk'' p : CenteredCirclePair) ↔ _
    rw [centered_secondReflection_mem_stabilizer_iff]
    change (‖p.2‖ = 0 ∨ ‖p.2‖ = 1 / 2) ↔ (false = false)
    exact ⟨fun _ => rfl, fun _ => h₂⟩
  · change firstReflection ∈ MulAction.stabilizer RectangularReflectionGroup
        (Quotient.mk'' p : CenteredCirclePair) ↔ _
    rw [centered_firstReflection_mem_stabilizer_iff]
    change (‖p.1‖ = 0 ∨ ‖p.1‖ = 1 / 2) ↔ (true = false)
    constructor
    · rintro (h | h)
      · exact (h₁₀ h).elim
      · exact (h₁h h).elim
    · intro h
      exact Bool.noConfusion h
  · change doubleReflectionHalfTurn ∈ MulAction.stabilizer RectangularReflectionGroup
        (Quotient.mk'' p : CenteredCirclePair) ↔ _
    rw [centered_doubleReflection_mem_stabilizer_iff]
    simp [centeredSecondMirrorSubgroup, hNotCorner, hNotCone]

/-- At either centered corner, the order-two rotation subgroup lies in the full stabilizer. -/
theorem centeredRotationSubgroup_le_stabilizer_of_corner
    {p : UnitAddCircle × UnitAddCircle} (hp : IsRectangularCorner p) :
    rectangularRotationSubgroup ≤
      MulAction.stabilizer RectangularReflectionGroup (Quotient.mk'' p : CenteredCirclePair) := by
  rw [centered_stabilizer_eq_top_of_corner hp]
  exact le_top

/-- Away from mirrors, corners, and the central cone, the centered stabilizer is trivial. -/
theorem centered_stabilizer_eq_bot_of_off_singular (p : UnitAddCircle × UnitAddCircle)
    (h₁₀ : ‖p.1‖ ≠ 0) (h₁h : ‖p.1‖ ≠ 1 / 2)
    (h₂₀ : ‖p.2‖ ≠ 0) (h₂h : ‖p.2‖ ≠ 1 / 2)
    (hCone : ¬ IsCenteredConeLift p) :
    MulAction.stabilizer RectangularReflectionGroup (Quotient.mk'' p : CenteredCirclePair) = ⊥ := by
  apply le_antisymm
  · intro g hg
    rcases g with ⟨g₁, g₂⟩
    cases g₁ <;> cases g₂
    · rfl
    · change secondReflection ∈ MulAction.stabilizer RectangularReflectionGroup
          (Quotient.mk'' p : CenteredCirclePair) at hg
      rcases (centered_secondReflection_mem_stabilizer_iff p).mp hg with h | h
      · exact (h₂₀ h).elim
      · exact (h₂h h).elim
    · change firstReflection ∈ MulAction.stabilizer RectangularReflectionGroup
          (Quotient.mk'' p : CenteredCirclePair) at hg
      rcases (centered_firstReflection_mem_stabilizer_iff p).mp hg with h | h
      · exact (h₁₀ h).elim
      · exact (h₁h h).elim
    · change doubleReflectionHalfTurn ∈ MulAction.stabilizer RectangularReflectionGroup
          (Quotient.mk'' p : CenteredCirclePair) at hg
      rcases (centered_doubleReflection_mem_stabilizer_iff p).mp hg with hc | hc
      · exact (hc.1.elim h₁₀ h₁h).elim
      · exact (hCone hc).elim
  · exact bot_le

/-- The two opposite-corner pairs remain distinct in the central half-turn quotient. -/
theorem centeredCornerOrbits_ne :
    (Quotient.mk''
      ((⟨0, by norm_num⟩, ⟨0, by norm_num⟩) : CenteredMirrorSquare) :
        Quotient (involutionOrbitSetoid centeredSquareHalfTurn involutive_centeredSquareHalfTurn)) ≠
    Quotient.mk'' ((⟨0, by norm_num⟩, ⟨1 / 2, by norm_num⟩) : CenteredMirrorSquare) := by
  intro h
  rcases Quotient.exact h with h | h
  · have he := congrArg (fun p : CenteredMirrorSquare => p.2.val) h
    norm_num at he
  · have he := congrArg (fun p : CenteredMirrorSquare => p.1.val) h
    norm_num [centeredSquareHalfTurn, reverseHalfInterval] at he

/-- The two centered-torus classes represented by the two opposite-corner pairs. -/
def centeredCornerClassA : CenteredCirclePair :=
  Quotient.mk'' ((0, 0) : UnitAddCircle × UnitAddCircle)

def centeredCornerClassB : CenteredCirclePair :=
  Quotient.mk'' ((0, ((1 / 2 : ℝ) : UnitAddCircle)) :
    UnitAddCircle × UnitAddCircle)

/-- Every rectangular corner represents one of the two centered corner classes. -/
theorem centeredCorner_classification {p : UnitAddCircle × UnitAddCircle}
    (hp : IsRectangularCorner p) :
    (Quotient.mk'' p : CenteredCirclePair) = centeredCornerClassA ∨
      (Quotient.mk'' p : CenteredCirclePair) = centeredCornerClassB := by
  rcases (isRectangularCorner_iff_four_points p).mp hp with h | h | h | h
  · exact Or.inl (congrArg Quotient.mk'' h)
  · exact Or.inr (congrArg Quotient.mk'' h)
  · right
    rw [h]
    apply Quotient.sound
    right
    apply Prod.ext
    · change ((1 / 2 : ℝ) : UnitAddCircle) =
        0 + ((1 / 2 : ℝ) : UnitAddCircle)
      rw [zero_add]
    · change 0 = ((1 / 2 : ℝ) : UnitAddCircle) + ((1 / 2 : ℝ) : UnitAddCircle)
      rw [unitAddCircle_half_add_half]
  · left
    rw [h]
    apply Quotient.sound
    right
    apply Prod.ext <;>
      change ((1 / 2 : ℝ) : UnitAddCircle) =
        0 + ((1 / 2 : ℝ) : UnitAddCircle) <;> rw [zero_add]

/-- The two exhaustive centered corner classes are distinct. -/
theorem centeredCornerClassA_ne_centeredCornerClassB :
    centeredCornerClassA ≠ centeredCornerClassB := by
  intro h
  change Quotient.mk'' ((0, 0) : UnitAddCircle × UnitAddCircle) =
    Quotient.mk'' ((0, ((1 / 2 : ℝ) : UnitAddCircle)) :
      UnitAddCircle × UnitAddCircle) at h
  rcases Quotient.exact h with h | h
  · apply centeredHalfPeriod_ne_zero
    exact (congrArg Prod.snd h).symm
  · apply centeredHalfPeriod_ne_zero
    simpa [centeredDiagonalShift] using (congrArg Prod.fst h).symm

/-- All four quarter-period cone lifts form one orbit on the centered torus. -/
theorem centeredConeLifts_one_orbit {p q : UnitAddCircle × UnitAddCircle}
    (hp : IsCenteredConeLift p) (hq : IsCenteredConeLift q) :
    MulAction.orbitRel RectangularReflectionGroup CenteredCirclePair
      (Quotient.mk'' p) (Quotient.mk'' q) := by
  apply (centeredDoubleReflectionFold_eq_iff _ _).mp
  change centeredSquareDiskFold (rectangularDoubleReflectionFold p) =
    centeredSquareDiskFold (rectangularDoubleReflectionFold q)
  apply congrArg centeredSquareDiskFold
  apply Prod.ext <;> apply Subtype.ext
  · exact (isCenteredConeLift_norm p hp).1.trans (isCenteredConeLift_norm q hq).1.symm
  · exact (isCenteredConeLift_norm p hp).2.trans (isCenteredConeLift_norm q hq).2.symm

private theorem centeredSquareGauge_center_eq_one_iff (p : CenteredMirrorSquare) :
    centeredSquareGauge (centeredSquareComplex p) = 1 ↔
      p.1.val = 0 ∨ p.1.val = 1 / 2 ∨ p.2.val = 0 ∨ p.2.val = 1 / 2 := by
  have hCoord (t : RectangularMirrorInterval) :
      |4 * t.val - 1| = 1 ↔ t.val = 0 ∨ t.val = 1 / 2 := by
    have he (x : ℝ) : |x| = 1 ↔ x = -1 ∨ x = 1 := by
      rw [← abs_one (α := ℝ), abs_eq_abs, abs_one, or_comm]
    rw [he]
    constructor <;> rintro (h | h)
    · exact Or.inl (by linarith)
    · exact Or.inr (by linarith)
    · left; linarith
    · right; linarith
  have hre : |(centeredSquareComplex p).re| ≤ 1 :=
    (le_max_left _ _).trans (centeredSquareGauge_center_le_one p)
  have him : |(centeredSquareComplex p).im| ≤ 1 :=
    (le_max_right _ _).trans (centeredSquareGauge_center_le_one p)
  rw [centeredSquareGauge]
  have hMax : max |(centeredSquareComplex p).re| |(centeredSquareComplex p).im| = 1 ↔
      |(centeredSquareComplex p).re| = 1 ∨ |(centeredSquareComplex p).im| = 1 := by
    constructor
    · intro h
      rcases le_total |(centeredSquareComplex p).re| |(centeredSquareComplex p).im| with hle | hle
      · exact Or.inr ((max_eq_right hle).symm.trans h)
      · exact Or.inl ((max_eq_left hle).symm.trans h)
    · rintro (h | h)
      · exact (max_eq_left (h.symm ▸ him)).trans h
      · exact (max_eq_right (h.symm ▸ hre)).trans h
  rw [hMax, centeredSquareComplex_re, centeredSquareComplex_im, hCoord, hCoord]
  tauto

/-- The mirror locus is exactly the preimage of the boundary circle under the disk fold. -/
theorem norm_centeredDoubleReflectionFold_eq_one_iff
    (p : UnitAddCircle × UnitAddCircle) :
    ‖(centeredDoubleReflectionFold (Quotient.mk'' p)).val‖ = 1 ↔
      (‖p.1‖ = 0 ∨ ‖p.1‖ = 1 / 2) ∨
      (‖p.2‖ = 0 ∨ ‖p.2‖ = 1 / 2) := by
  change ‖(centeredSquareDiskFold (rectangularDoubleReflectionFold p)).val‖ = 1 ↔ _
  rw [show ‖(centeredSquareDiskFold (rectangularDoubleReflectionFold p)).val‖ =
      centeredSquareGauge (centeredSquareComplex (rectangularDoubleReflectionFold p)) by
    rw [centeredSquareDiskFold, norm_complexRadialSquare,
      norm_centeredSquareRadialNormalize],
    centeredSquareGauge_center_eq_one_iff]
  change (‖p.1‖ = 0 ∨ ‖p.1‖ = 1 / 2 ∨ ‖p.2‖ = 0 ∨ ‖p.2‖ = 1 / 2) ↔ _
  tauto

/-- The descended four-element reflection action is effective. -/
theorem centeredReflection_action_effective (g : RectangularReflectionGroup)
    (hg : ∀ x : CenteredCirclePair, g • x = x) : g = 1 := by
  let q : UnitAddCircle := ((1 / 8 : ℝ) : UnitAddCircle)
  let p : UnitAddCircle × UnitAddCircle := (q, q)
  have hq : ‖q‖ = 1 / 8 := by
    dsimp [q]
    rw [(AddCircle.norm_coe_eq_abs_iff _ one_ne_zero).mpr (by norm_num), abs_of_nonneg (by norm_num)]
  have hNotCone : ¬ IsCenteredConeLift p := by
    intro hc
    have hn := (isCenteredConeLift_norm p hc).1
    change ‖q‖ = 1 / 4 at hn
    rw [hq] at hn
    norm_num at hn
  have hStab := centered_stabilizer_eq_bot_of_off_singular p
    (by rw [hq]; norm_num) (by rw [hq]; norm_num)
    (by rw [hq]; norm_num) (by rw [hq]; norm_num) hNotCone
  have hm : g ∈ MulAction.stabilizer RectangularReflectionGroup
      (Quotient.mk'' p : CenteredCirclePair) := MulAction.mem_stabilizer_iff.mpr (hg _)
  rw [hStab] at hm
  simpa using hm

end

end MinMax.FlatTorus
