import MinMax.FlatTorus.TwistedCylinder

/-!
# A sphere made from two squares

The two graphs over a square meet along the boundary. Their union is
the unit sphere of a positively homogeneous function, so radial scaling
identifies it with the Euclidean sphere.
-/

namespace MinMax.FlatTorus

open Function Metric Set Topology

private instance : Fact (0 < (1 : ℝ)) := ⟨one_pos⟩

/-- The Euclidean three-dimensional space for the sphere model. -/
abbrev ThreeSpace := EuclideanSpace ℝ (Fin 3)

private noncomputable def squarePyramidGauge (p : ThreeSpace) : ℝ :=
  max |p 0| |p 1| + |p 2|

private theorem continuous_squarePyramidGauge : Continuous squarePyramidGauge :=
  (((PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) 0).abs).max
    ((PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) 1).abs)).add
    ((PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) 2).abs)

private theorem abs_coord_le_squarePyramidGauge (p : ThreeSpace) (i : Fin 3) : |p i| ≤ squarePyramidGauge p := by
  unfold squarePyramidGauge
  fin_cases i
  · exact (le_max_left _ _).trans (le_add_of_nonneg_right (abs_nonneg _))
  · exact (le_max_right _ _).trans (le_add_of_nonneg_right (abs_nonneg _))
  · exact le_add_of_nonneg_left ((abs_nonneg (p 0)).trans (le_max_left _ _))

private theorem squarePyramidGauge_pos {p : ThreeSpace} (hp : p ≠ 0) : 0 < squarePyramidGauge p := by
  by_contra! h
  apply hp
  ext i
  exact abs_eq_zero.mp (le_antisymm ((abs_coord_le_squarePyramidGauge p i).trans h) (abs_nonneg _))

private theorem squarePyramidGauge_smul {r : ℝ} (hr : 0 ≤ r) (p : ThreeSpace) :
    squarePyramidGauge (r • p) = r * squarePyramidGauge p := by
  unfold squarePyramidGauge
  simp only [PiLp.smul_apply, smul_eq_mul, abs_mul, abs_of_nonneg hr, mul_add]
  have he : max (r * |p 0|) (r * |p 1|) = r * max |p 0| |p 1| := by
    rcases le_total |p 0| |p 1| with h | h
    · rw [max_eq_right h, max_eq_right (mul_le_mul_of_nonneg_left h hr)]
    · rw [max_eq_left h, max_eq_left (mul_le_mul_of_nonneg_left h hr)]
  rw [he]

private abbrev SquarePyramidSphere := {p : ThreeSpace // squarePyramidGauge p = 1}

private theorem squarePyramidSphere_ne_zero (p : SquarePyramidSphere) : p.val ≠ 0 := by
  intro h
  have he := p.property
  rw [h] at he
  simp [squarePyramidGauge] at he

private theorem euclideanSphere_ne_zero (p : sphere (0 : ThreeSpace) 1) : p.val ≠ 0 :=
  norm_ne_zero_iff.mp (by rw [mem_sphere_zero_iff_norm.mp p.property]; exact one_ne_zero)

/-- Radial normalization identifies the boundary of the two square
pyramids with the Euclidean unit sphere. -/
private noncomputable def squarePyramidSphereHomeomorph : SquarePyramidSphere ≃ₜ sphere (0 : ThreeSpace) 1 := by
  let F (p : SquarePyramidSphere) : sphere (0 : ThreeSpace) 1 := ⟨‖p.val‖⁻¹ • p.val, by
    apply mem_sphere_zero_iff_norm.mpr
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr (squarePyramidSphere_ne_zero p))]⟩
  let G (p : sphere (0 : ThreeSpace) 1) : SquarePyramidSphere := ⟨(squarePyramidGauge p.val)⁻¹ • p.val, by
    have h := squarePyramidGauge_pos (euclideanSphere_ne_zero p)
    rw [squarePyramidGauge_smul (inv_nonneg.mpr h.le), inv_mul_cancel₀ h.ne']⟩
  refine { toFun := F, invFun := G, left_inv := ?_, right_inv := ?_, continuous_toFun := ?_, continuous_invFun := ?_ }
  · intro p
    apply Subtype.ext
    change (squarePyramidGauge (‖p.val‖⁻¹ • p.val))⁻¹ • (‖p.val‖⁻¹ • p.val) = p.val
    rw [squarePyramidGauge_smul (inv_nonneg.mpr (norm_nonneg _)), p.property, mul_one, inv_inv,
      smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.mpr (squarePyramidSphere_ne_zero p)), one_smul]
  · intro p
    apply Subtype.ext
    let a := squarePyramidGauge p.val
    have ha : 0 < a := squarePyramidGauge_pos (euclideanSphere_ne_zero p)
    change ‖a⁻¹ • p.val‖⁻¹ • (a⁻¹ • p.val) = p.val
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr ha.le),
      mem_sphere_zero_iff_norm.mp p.property, mul_one, inv_inv, smul_smul, mul_inv_cancel₀ ha.ne', one_smul]
  · exact (((continuous_subtype_val.norm).inv₀ fun p => norm_ne_zero_iff.mpr (squarePyramidSphere_ne_zero p)).smul
      continuous_subtype_val).subtype_mk _
  · exact ((((continuous_squarePyramidGauge.comp continuous_subtype_val).inv₀ fun p =>
      (squarePyramidGauge_pos (euclideanSphere_ne_zero p)).ne')).smul continuous_subtype_val).subtype_mk _

abbrev UnitSquare := Icc (-1 : ℝ) 1 × Icc (-1 : ℝ) 1

private noncomputable def squareHeight (p : UnitSquare) : ℝ := 1 - max |p.1.val| |p.2.val|

private theorem abs_squareCoord_le_one (p : Icc (-1 : ℝ) 1) : |p.val| ≤ 1 :=
  abs_le.mpr p.property

private theorem squareHeight_nonneg (p : UnitSquare) : 0 ≤ squareHeight p :=
  sub_nonneg.mpr (max_le (abs_squareCoord_le_one p.1) (abs_squareCoord_le_one p.2))

private theorem continuous_squareHeight : Continuous squareHeight :=
  continuous_const.sub (((continuous_subtype_val.comp continuous_fst).abs).max
    ((continuous_subtype_val.comp continuous_snd).abs))

/-- A square point is on its boundary exactly when one coordinate is an endpoint. -/
theorem squareHeight_eq_zero_iff (p : UnitSquare) : squareHeight p = 0 ↔
    (p.1.val = -1 ∨ p.1.val = 1) ∨ (p.2.val = -1 ∨ p.2.val = 1) := by
  have he (x : ℝ) : |x| = 1 ↔ x = -1 ∨ x = 1 := by
    rw [← abs_one (α := ℝ), abs_eq_abs, abs_one, or_comm]
  have hmax : max |p.1.val| |p.2.val| = 1 ↔ |p.1.val| = 1 ∨ |p.2.val| = 1 := by
    constructor
    · intro h
      rcases le_total |p.1.val| |p.2.val| with hle | hle
      · exact Or.inr ((max_eq_right hle).symm.trans h)
      · exact Or.inl ((max_eq_left hle).symm.trans h)
    · rintro (hx | hy)
      · exact (max_eq_left (hx.symm ▸ abs_squareCoord_le_one p.2)).trans hx
      · exact (max_eq_right (hy.symm ▸ abs_squareCoord_le_one p.1)).trans hy
  exact (sub_eq_zero.trans eq_comm).trans (hmax.trans (or_congr (he _) (he _)))

/-- Swap the sheets on the boundary of a double square. -/
noncomputable def doubleSquareBoundaryFlip (p : UnitSquare × Bool) : UnitSquare × Bool := by
  classical
  exact if squareHeight p.1 = 0 then (p.1, !p.2) else p

theorem involutive_doubleSquareBoundaryFlip : Involutive doubleSquareBoundaryFlip := by
  rintro ⟨p, b⟩
  by_cases h : squareHeight p = 0
  · simp [doubleSquareBoundaryFlip, h]
  · simp [doubleSquareBoundaryFlip, h]

private def squareSheetSign (b : Bool) : ℝ := if b then -1 else 1

private theorem abs_squareSheetSign (b : Bool) : |squareSheetSign b| = 1 := by
  cases b <;> norm_num [squareSheetSign]

private noncomputable def doubleSquareVector (p : UnitSquare × Bool) : ThreeSpace :=
  WithLp.toLp 2 ![p.1.1.val, p.1.2.val, squareSheetSign p.2 * squareHeight p.1]

private theorem continuous_doubleSquareVector : Continuous doubleSquareVector := by
  apply (PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℝ)).comp
  apply continuous_pi
  intro i
  have h : Continuous (fun p : UnitSquare × Bool => squareSheetSign p.2) :=
    (continuous_of_discreteTopology (f := squareSheetSign)).comp continuous_snd
  fin_cases i
  · exact continuous_subtype_val.comp (continuous_fst.comp continuous_fst)
  · exact continuous_subtype_val.comp (continuous_snd.comp continuous_fst)
  · exact h.mul (continuous_squareHeight.comp continuous_fst)

private theorem squarePyramidGauge_doubleSquareVector (p : UnitSquare × Bool) :
    squarePyramidGauge (doubleSquareVector p) = 1 := by
  change max |p.1.1.val| |p.1.2.val| + |squareSheetSign p.2 * squareHeight p.1| = 1
  rw [abs_mul, abs_squareSheetSign, one_mul, abs_of_nonneg (squareHeight_nonneg p.1)]
  dsimp [squareHeight]
  ring

private noncomputable def doubleSquareToPyramid (p : UnitSquare × Bool) : SquarePyramidSphere :=
  ⟨doubleSquareVector p, squarePyramidGauge_doubleSquareVector p⟩

private theorem doubleSquareToPyramid_surjective : Surjective doubleSquareToPyramid := by
  intro p
  have hm (i : Fin 3) : p.val i ∈ Icc (-1 : ℝ) 1 := by
    apply abs_le.mp
    exact (abs_coord_le_squarePyramidGauge p.val i).trans_eq p.property
  let x : Icc (-1 : ℝ) 1 := ⟨p.val 0, hm 0⟩
  let y : Icc (-1 : ℝ) 1 := ⟨p.val 1, hm 1⟩
  have hHeight : squareHeight (x, y) = |p.val 2| := by
    change 1 - max |p.val 0| |p.val 1| = |p.val 2|
    have hp := p.property
    change max |p.val 0| |p.val 1| + |p.val 2| = 1 at hp
    linarith
  rcases le_total 0 (p.val 2) with h | h
  · refine ⟨((x, y), false), ?_⟩
    apply Subtype.ext
    ext i
    fin_cases i
    · rfl
    · rfl
    · change squareSheetSign false * squareHeight (x, y) = p.val 2
      norm_num [squareSheetSign, hHeight, abs_of_nonneg h]
  · refine ⟨((x, y), true), ?_⟩
    apply Subtype.ext
    ext i
    fin_cases i
    · rfl
    · rfl
    · change squareSheetSign true * squareHeight (x, y) = p.val 2
      norm_num [squareSheetSign, hHeight, abs_of_nonpos h]

private theorem doubleSquareToPyramid_eq_iff (p q : UnitSquare × Bool) :
    doubleSquareToPyramid p = doubleSquareToPyramid q ↔ p = q ∨ p = doubleSquareBoundaryFlip q := by
  classical
  constructor
  · intro h
    have hx : p.1.1.val = q.1.1.val := congrArg (fun z : SquarePyramidSphere => z.val 0) h
    have hy : p.1.2.val = q.1.2.val := congrArg (fun z : SquarePyramidSphere => z.val 1) h
    have hz : squareSheetSign p.2 * squareHeight p.1 = squareSheetSign q.2 * squareHeight q.1 :=
      congrArg (fun z : SquarePyramidSphere => z.val 2) h
    have hP : p.1 = q.1 := Prod.ext (Subtype.ext hx) (Subtype.ext hy)
    rcases p with ⟨p, s⟩
    rcases q with ⟨q, t⟩
    change p = q at hP
    subst q
    by_cases he : s = t
    · exact Or.inl (Prod.ext rfl he)
    · have ht : s = !t := by cases s <;> cases t <;> simp_all
      have hh : squareHeight p = 0 := by
        cases t <;> simp [ht, squareSheetSign] at hz <;> linarith
      exact Or.inr (by simp only [doubleSquareBoundaryFlip, ite_eq_left hh, Prod.mk.injEq, true_and]; exact ht)
  · rintro (rfl | rfl)
    · rfl
    · by_cases h : squareHeight q.1 = 0
      · apply Subtype.ext
        rw [doubleSquareBoundaryFlip, ite_eq_left h]
        simp only [doubleSquareToPyramid, doubleSquareVector, h, mul_zero]
      · rw [doubleSquareBoundaryFlip, ite_eq_right h]

/-- Two squares glued along their full boundary give the Euclidean two-sphere. -/
noncomputable def doubleSquareQuotientHomeomorphSphere :
    Quotient (involutionOrbitSetoid doubleSquareBoundaryFlip involutive_doubleSquareBoundaryFlip) ≃ₜ
      sphere (0 : ThreeSpace) 1 :=
  (involutionOrbitHomeomorph doubleSquareBoundaryFlip involutive_doubleSquareBoundaryFlip doubleSquareToPyramid
    (continuous_doubleSquareVector.subtype_mk _) doubleSquareToPyramid_surjective doubleSquareToPyramid_eq_iff).trans
    squarePyramidSphereHomeomorph

private noncomputable def squareCircleCoordinate (r : Icc (-1 : ℝ) 1) : ℝ := (r.val + 1) / 4

private theorem squareCircleCoordinate_nonneg (r : Icc (-1 : ℝ) 1) : 0 ≤ squareCircleCoordinate r := by
  dsimp [squareCircleCoordinate]
  linarith [r.property.1]

private theorem squareCircleCoordinate_le_half (r : Icc (-1 : ℝ) 1) : squareCircleCoordinate r ≤ 1 / 2 := by
  dsimp [squareCircleCoordinate]
  linarith [r.property.2]

private noncomputable def squareCoordinateToCircle (r : Icc (-1 : ℝ) 1) : UnitAddCircle :=
  (squareCircleCoordinate r : UnitAddCircle)

private theorem continuous_squareCoordinateToCircle : Continuous squareCoordinateToCircle :=
  QuotientAddGroup.continuous_mk.comp ((continuous_subtype_val.add continuous_const).div_const _)

private theorem norm_squareCoordinateToCircle (r : Icc (-1 : ℝ) 1) :
    ‖squareCoordinateToCircle r‖ = squareCircleCoordinate r := by
  have h := abs_of_nonneg (squareCircleCoordinate_nonneg r)
  change ‖(squareCircleCoordinate r : UnitAddCircle)‖ = _
  rw [(AddCircle.norm_coe_eq_abs_iff _ one_ne_zero).mpr (by
      rw [abs_one, h]; exact squareCircleCoordinate_le_half r), h]

private theorem squareCoordinateToCircle_eq_neg_iff (r : Icc (-1 : ℝ) 1) :
    squareCoordinateToCircle r = -squareCoordinateToCircle r ↔ r.val = -1 ∨ r.val = 1 := by
  rw [eq_neg_iff_add_eq_zero]
  change (squareCircleCoordinate r : UnitAddCircle) + (squareCircleCoordinate r : UnitAddCircle) = 0 ↔ _
  rw [← AddCircle.coe_add, AddCircle.coe_eq_zero_iff]
  constructor
  · rintro ⟨n, hn⟩
    simp only [zsmul_eq_mul, mul_one] at hn
    have hLo : (0 : ℝ) ≤ (n : ℝ) := by rw [hn]; exact add_nonneg (squareCircleCoordinate_nonneg r) (squareCircleCoordinate_nonneg r)
    have hHi : (n : ℝ) ≤ 1 := by rw [hn]; linarith [squareCircleCoordinate_le_half r]
    have hn' : n = 0 ∨ n = 1 := by
      have hlo : (0 : ℤ) ≤ n := by exact_mod_cast hLo
      have hhi : n ≤ 1 := by exact_mod_cast hHi
      omega
    rcases hn' with rfl | rfl
    · left
      norm_num at hn
      dsimp [squareCircleCoordinate] at hn
      linarith
    · right
      norm_num at hn
      dsimp [squareCircleCoordinate] at hn
      linarith
  · rintro (h | h)
    · exact ⟨0, by simp [squareCircleCoordinate, h]⟩
    · exact ⟨1, by norm_num [squareCircleCoordinate, h]⟩

private noncomputable def circleSheet (b : Bool) (z : UnitAddCircle) : UnitAddCircle := if b then -z else z

private theorem circleSheet_not (b : Bool) (z : UnitAddCircle) : circleSheet (!b) z = -circleSheet b z := by
  cases b <;> simp [circleSheet]

private theorem norm_circleSheet (b : Bool) (z : UnitAddCircle) : ‖circleSheet b z‖ = ‖z‖ := by
  cases b <;> simp [circleSheet]

private noncomputable def doubleSquareCirclePair (p : UnitSquare × Bool) : UnitAddCircle × UnitAddCircle :=
  (squareCoordinateToCircle p.1.1, circleSheet p.2 (squareCoordinateToCircle p.1.2))

private theorem continuous_doubleSquareCirclePair : Continuous doubleSquareCirclePair := by
  apply continuous_prod_of_discrete_right.mpr
  intro b
  have h₁ := continuous_squareCoordinateToCircle.comp (continuous_fst : Continuous (Prod.fst : UnitSquare → _))
  have h₂ := continuous_squareCoordinateToCircle.comp (continuous_snd : Continuous (Prod.snd : UnitSquare → _))
  cases b
  · exact h₁.prodMk h₂
  · exact h₁.prodMk h₂.neg

private noncomputable def circleToSquareCoordinate (z : UnitAddCircle) : Icc (-1 : ℝ) 1 :=
  ⟨4 * ‖z‖ - 1, by
    have h := AddCircle.norm_le_half_period 1 (x := z) one_ne_zero
    rw [abs_one] at h
    exact ⟨by linarith [norm_nonneg z], by linarith⟩⟩

private theorem circleToSquareCoordinate_norm (z : UnitAddCircle) :
    ‖squareCoordinateToCircle (circleToSquareCoordinate z)‖ = ‖z‖ := by
  rw [norm_squareCoordinateToCircle]
  change (4 * ‖z‖ - 1 + 1) / 4 = ‖z‖
  ring

/-- The quotient of two period circles by simultaneous inversion. -/
abbrev CirclePairInversionQuotient :=
  Quotient (involutionOrbitSetoid (fun p : UnitAddCircle × UnitAddCircle => -p) neg_neg)

private noncomputable def doubleSquareToInversionQuotient (p : UnitSquare × Bool) : CirclePairInversionQuotient :=
  Quotient.mk'' (doubleSquareCirclePair p)

private theorem doubleSquareToInversionQuotient_surjective : Surjective doubleSquareToInversionQuotient := by
  intro z
  induction z using Quotient.inductionOn with
  | h p =>
    let x := circleToSquareCoordinate p.1
    let y := circleToSquareCoordinate p.2
    have h₁ := (unitAddCircle_norm_eq_iff p.1 (squareCoordinateToCircle x)).mp
      (circleToSquareCoordinate_norm p.1).symm
    have h₂ := (unitAddCircle_norm_eq_iff p.2 (squareCoordinateToCircle y)).mp
      (circleToSquareCoordinate_norm p.2).symm
    rcases h₁ with hx | hx <;> rcases h₂ with hy | hy
    · exact ⟨((x, y), false), Quotient.sound (Or.inl (Prod.ext hx.symm hy.symm))⟩
    · exact ⟨((x, y), true), Quotient.sound (Or.inl (Prod.ext hx.symm hy.symm))⟩
    · refine ⟨((x, y), true), Quotient.sound (Or.inr (Prod.ext ?_ ?_))⟩
      · change squareCoordinateToCircle x = -p.1
        rw [hx, neg_neg]
      · exact congrArg Neg.neg hy.symm
    · refine ⟨((x, y), false), Quotient.sound (Or.inr (Prod.ext ?_ ?_))⟩
      · change squareCoordinateToCircle x = -p.1
        rw [hx, neg_neg]
      · change squareCoordinateToCircle y = -p.2
        rw [hy, neg_neg]

set_option maxHeartbeats 1150000 in
private theorem doubleSquareToInversionQuotient_eq_iff (p q : UnitSquare × Bool) :
    doubleSquareToInversionQuotient p = doubleSquareToInversionQuotient q ↔ p = q ∨ p = doubleSquareBoundaryFlip q := by
  classical
  constructor
  · intro he
    have h : doubleSquareCirclePair p = doubleSquareCirclePair q ∨
        doubleSquareCirclePair p = -doubleSquareCirclePair q := Quotient.exact he
    have hA (r : UnitSquare × Bool) : ‖(doubleSquareCirclePair r).1‖ = squareCircleCoordinate r.1.1 :=
      norm_squareCoordinateToCircle r.1.1
    have hB (r : UnitSquare × Bool) : ‖(doubleSquareCirclePair r).2‖ = squareCircleCoordinate r.1.2 :=
      (norm_circleSheet r.2 (squareCoordinateToCircle r.1.2)).trans (norm_squareCoordinateToCircle r.1.2)
    have hx : squareCircleCoordinate p.1.1 = squareCircleCoordinate q.1.1 := by
      rw [← hA, ← hA]
      rcases h with h | h
      · rw [h]
      · rw [h]; exact norm_neg _
    have hy : squareCircleCoordinate p.1.2 = squareCircleCoordinate q.1.2 := by
      rw [← hB, ← hB]
      rcases h with h | h
      · rw [h]
      · rw [h]; exact norm_neg _
    have hSq : p.1 = q.1 := by
      apply Prod.ext <;> apply Subtype.ext
      · dsimp [squareCircleCoordinate] at hx
        linarith
      · dsimp [squareCircleCoordinate] at hy
        linarith
    rcases p with ⟨p, s⟩
    rcases q with ⟨q, t⟩
    change p = q at hSq
    subst q
    by_cases hSame : s = t
    · exact Or.inl (Prod.ext rfl hSame)
    · have hSheet : s = !t := by cases s <;> cases t <;> simp_all
      have hBoundary : squareHeight p = 0 := by
        apply (squareHeight_eq_zero_iff p).mpr
        rcases h with h | h
        · have h₂ : circleSheet s (squareCoordinateToCircle p.2) =
              circleSheet t (squareCoordinateToCircle p.2) := congrArg Prod.snd h
          rw [hSheet, circleSheet_not] at h₂
          have hFix : squareCoordinateToCircle p.2 = -squareCoordinateToCircle p.2 := by
            cases t
            · exact h₂.symm
            · simpa [circleSheet] using h₂
          exact Or.inr ((squareCoordinateToCircle_eq_neg_iff p.2).mp hFix)
        · have hFix : squareCoordinateToCircle p.1 = -squareCoordinateToCircle p.1 := congrArg Prod.fst h
          exact Or.inl ((squareCoordinateToCircle_eq_neg_iff p.1).mp hFix)
      exact Or.inr (by rw [doubleSquareBoundaryFlip, ite_eq_left hBoundary]; exact Prod.ext rfl hSheet)
  · rintro (rfl | rfl)
    · rfl
    · by_cases h : squareHeight q.1 = 0
      · rw [doubleSquareBoundaryFlip, ite_eq_left h]
        apply Quotient.sound
        rcases (squareHeight_eq_zero_iff q.1).mp h with h₁ | h₂
        · apply Or.inr
          exact Prod.ext ((squareCoordinateToCircle_eq_neg_iff q.1.1).mpr h₁) (circleSheet_not q.2 _)
        · apply Or.inl
          have hFix := (squareCoordinateToCircle_eq_neg_iff q.1.2).mpr h₂
          refine Prod.ext rfl ?_
          change circleSheet (!q.2) (squareCoordinateToCircle q.1.2) = circleSheet q.2 (squareCoordinateToCircle q.1.2)
          rw [circleSheet_not]
          cases q.2
          · simpa [circleSheet] using hFix.symm
          · simpa [circleSheet] using hFix
      · rw [doubleSquareBoundaryFlip, ite_eq_right h]

private noncomputable def doubleSquareQuotientHomeomorphInversion :
    Quotient (involutionOrbitSetoid doubleSquareBoundaryFlip involutive_doubleSquareBoundaryFlip) ≃ₜ
      CirclePairInversionQuotient := by
  letI : T2Space CirclePairInversionQuotient :=
    t2Space_involutionOrbitQuotient (f := fun p : UnitAddCircle × UnitAddCircle => -p) neg_neg continuous_neg
  exact involutionOrbitHomeomorph doubleSquareBoundaryFlip involutive_doubleSquareBoundaryFlip
    doubleSquareToInversionQuotient (continuous_quot_mk.comp continuous_doubleSquareCirclePair)
    doubleSquareToInversionQuotient_surjective doubleSquareToInversionQuotient_eq_iff

/-- Simultaneous inversion on a product of two circles gives the two-sphere. -/
noncomputable def circlePairInversionQuotientHomeomorphSphere : CirclePairInversionQuotient ≃ₜ sphere (0 : ThreeSpace) 1 :=
  doubleSquareQuotientHomeomorphInversion.symm.trans doubleSquareQuotientHomeomorphSphere

/-- The glide `(x,y) ↦ (x+1/2,-y+1/2)` on a pair of period-one circles. -/
noncomputable def doubleGlideCirclePair (p : UnitAddCircle × UnitAddCircle) :
    UnitAddCircle × UnitAddCircle :=
  (p.1 + ((1 / 2 : ℝ) : UnitAddCircle),
    -p.2 + ((1 / 2 : ℝ) : UnitAddCircle))

theorem doubleGlideCirclePair_neg (p : UnitAddCircle × UnitAddCircle) :
    doubleGlideCirclePair (-p) = -doubleGlideCirclePair p := by
  have hHalf : -((1 / 2 : ℝ) : UnitAddCircle) = ((1 / 2 : ℝ) : UnitAddCircle) :=
    neg_eq_iff_add_eq_zero.mpr unitAddCircle_half_add_half
  apply Prod.ext
  · change -p.1 + ((1 / 2 : ℝ) : UnitAddCircle) =
      -(p.1 + ((1 / 2 : ℝ) : UnitAddCircle))
    rw [neg_add, hHalf]
  · simp [doubleGlideCirclePair, add_comm]
    simpa [div_eq_mul_inv] using hHalf.symm

@[simp] theorem doubleGlideCirclePair_twice (p : UnitAddCircle × UnitAddCircle) :
    doubleGlideCirclePair (doubleGlideCirclePair p) = p := by
  have hHalf : -((1 / 2 : ℝ) : UnitAddCircle) = ((1 / 2 : ℝ) : UnitAddCircle) :=
    neg_eq_iff_add_eq_zero.mpr unitAddCircle_half_add_half
  apply Prod.ext
  · change (p.1 + ((1 / 2 : ℝ) : UnitAddCircle)) +
      ((1 / 2 : ℝ) : UnitAddCircle) = p.1
    rw [add_assoc, unitAddCircle_half_add_half, add_zero]
  · simp [doubleGlideCirclePair, add_assoc]

/-- A quarter turn in the two period coordinates. -/
def quarterTurnCirclePair (p : UnitAddCircle × UnitAddCircle) : UnitAddCircle × UnitAddCircle :=
  (-p.2, p.1)

theorem quarterTurnCirclePair_neg (p : UnitAddCircle × UnitAddCircle) :
    quarterTurnCirclePair (-p) = -quarterTurnCirclePair p := by
  simp [quarterTurnCirclePair]

@[simp] theorem quarterTurnCirclePair_twice (p : UnitAddCircle × UnitAddCircle) :
    quarterTurnCirclePair (quarterTurnCirclePair p) = -p := rfl

/-- The half-turn about the diagonal axis in the plane of the two squares. -/
def swapNegThird (p : ThreeSpace) : ThreeSpace := WithLp.toLp 2 ![p 1, p 0, -p 2]

@[simp] theorem norm_swapNegThird (p : ThreeSpace) : ‖swapNegThird p‖ = ‖p‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq]
  simp [Fin.sum_univ_three, swapNegThird, add_comm]

private theorem swapNegThird_smul (r : ℝ) (p : ThreeSpace) :
    swapNegThird (r • p) = r • swapNegThird p := by
  ext i
  fin_cases i <;> simp [swapNegThird, PiLp.smul_apply]

private theorem circlePairSphere_on_doubleSquare (p : UnitSquare × Bool) :
    (circlePairInversionQuotientHomeomorphSphere (doubleSquareToInversionQuotient p)).val =
      ‖doubleSquareVector p‖⁻¹ • doubleSquareVector p := by
  change (doubleSquareQuotientHomeomorphSphere (doubleSquareQuotientHomeomorphInversion.symm
    (doubleSquareQuotientHomeomorphInversion (Quotient.mk'' p)))).val = _
  rw [Homeomorph.symm_apply_apply]
  rfl

/-- The quarter turn on the torus induces a half-turn on its inversion quotient sphere. -/
theorem circlePairInversionQuotient_quarterTurn (p : UnitAddCircle × UnitAddCircle) :
    (circlePairInversionQuotientHomeomorphSphere (Quotient.mk'' (quarterTurnCirclePair p))).val =
      swapNegThird (circlePairInversionQuotientHomeomorphSphere (Quotient.mk'' p)).val := by
  obtain ⟨q, hq⟩ := doubleSquareToInversionQuotient_surjective (Quotient.mk'' p)
  let r : UnitSquare × Bool := ((q.1.2, q.1.1), !q.2)
  have hRel : doubleSquareCirclePair q = p ∨ doubleSquareCirclePair q = -p := Quotient.exact hq
  have hQ : (Quotient.mk'' (quarterTurnCirclePair (doubleSquareCirclePair q)) : CirclePairInversionQuotient) =
      Quotient.mk'' (quarterTurnCirclePair p) := by
    apply Quotient.sound
    rcases hRel with h | h
    · exact Or.inl (congrArg quarterTurnCirclePair h)
    · exact Or.inr ((congrArg quarterTurnCirclePair h).trans (quarterTurnCirclePair_neg p))
  have hR : doubleSquareToInversionQuotient r =
      (Quotient.mk'' (quarterTurnCirclePair (doubleSquareCirclePair q)) : CirclePairInversionQuotient) := by
    apply Quotient.sound
    cases h : q.2
    · exact Or.inr (by simp [r, doubleSquareCirclePair, quarterTurnCirclePair, circleSheet, h])
    · exact Or.inl (by simp [r, doubleSquareCirclePair, quarterTurnCirclePair, circleSheet, h])
  have hV : doubleSquareVector r = swapNegThird (doubleSquareVector q) := by
    have hHeight : squareHeight r.1 = squareHeight q.1 := by simp [r, squareHeight, max_comm]
    have hSign : squareSheetSign r.2 = -squareSheetSign q.2 := by
      cases h : q.2 <;> norm_num [r, squareSheetSign, h]
    ext i
    fin_cases i
    · rfl
    · rfl
    · change squareSheetSign r.2 * squareHeight r.1 = -(squareSheetSign q.2 * squareHeight q.1)
      rw [hHeight, hSign, neg_mul]
  rw [← hq, ← hQ, ← hR, circlePairSphere_on_doubleSquare, circlePairSphere_on_doubleSquare, hV,
    norm_swapNegThird, swapNegThird_smul]

/-- The rectangular double glide induces the antipodal map on the inversion
quotient sphere. -/
theorem circlePairInversionQuotient_doubleGlide (p : UnitAddCircle × UnitAddCircle) :
    (circlePairInversionQuotientHomeomorphSphere
      (Quotient.mk'' (doubleGlideCirclePair p))).val =
      -(circlePairInversionQuotientHomeomorphSphere (Quotient.mk'' p)).val := by
  obtain ⟨q, hq⟩ := doubleSquareToInversionQuotient_surjective (Quotient.mk'' p)
  let negSquareCoordinate (u : Icc (-1 : ℝ) 1) : Icc (-1 : ℝ) 1 :=
    ⟨-u.val, by constructor <;> linarith [u.property.1, u.property.2]⟩
  let r : UnitSquare × Bool :=
    ((negSquareCoordinate q.1.1, negSquareCoordinate q.1.2), !q.2)
  have hHalf : -((1 / 2 : ℝ) : UnitAddCircle) = ((1 / 2 : ℝ) : UnitAddCircle) :=
    neg_eq_iff_add_eq_zero.mpr unitAddCircle_half_add_half
  have hCoordinate (u : Icc (-1 : ℝ) 1) :
      squareCoordinateToCircle (negSquareCoordinate u) =
        -squareCoordinateToCircle u + ((1 / 2 : ℝ) : UnitAddCircle) := by
    change (((-u.val + 1) / 4 : ℝ) : UnitAddCircle) =
      -(((u.val + 1) / 4 : ℝ) : UnitAddCircle) + ((1 / 2 : ℝ) : UnitAddCircle)
    rw [← AddCircle.coe_neg, ← AddCircle.coe_add]
    congr 1
    ring
  have hRel : doubleSquareCirclePair q = p ∨ doubleSquareCirclePair q = -p :=
    Quotient.exact hq
  have hQ :
      (Quotient.mk'' (doubleGlideCirclePair (doubleSquareCirclePair q)) :
          CirclePairInversionQuotient) =
        Quotient.mk'' (doubleGlideCirclePair p) := by
    apply Quotient.sound
    rcases hRel with h | h
    · exact Or.inl (congrArg doubleGlideCirclePair h)
    · exact Or.inr ((congrArg doubleGlideCirclePair h).trans
        (doubleGlideCirclePair_neg p))
  have hR : doubleSquareToInversionQuotient r =
      (Quotient.mk'' (doubleGlideCirclePair (doubleSquareCirclePair q)) :
        CirclePairInversionQuotient) := by
    apply Quotient.sound
    apply Or.inr
    apply Prod.ext
    · change squareCoordinateToCircle (negSquareCoordinate q.1.1) =
        -(squareCoordinateToCircle q.1.1 + ((1 / 2 : ℝ) : UnitAddCircle))
      rw [hCoordinate, neg_add, hHalf]
    · cases h : q.2 <;>
        simp [r, doubleSquareCirclePair, doubleGlideCirclePair, circleSheet,
          h, hCoordinate, add_comm] ;
        simpa [div_eq_mul_inv] using hHalf.symm
  have hV : doubleSquareVector r = -doubleSquareVector q := by
    cases h : q.2 <;> ext i <;> fin_cases i <;>
      simp [r, negSquareCoordinate, doubleSquareVector, squareSheetSign,
        squareHeight, h]
  rw [← hq, ← hQ, ← hR, circlePairSphere_on_doubleSquare,
    circlePairSphere_on_doubleSquare, hV, norm_neg]
  exact smul_neg _ _

namespace AffineTorusAction

variable {G : Type*} [Group G] {basis : LatticeBasis} (A : AffineTorusAction G basis)

set_option maxHeartbeats 850000 in
/-- An affine inversion of a flat torus has a sphere as its orbit quotient. -/
theorem exists_affineInversionQuotientHomeomorphSphere (g : G) (hG : ∀ k : G, k = 1 ∨ k = g)
    (hL : ∀ p : Plane, A.linear g p = -p) :
    letI := A.torusMulAction
    Nonempty (TorusOrbit G basis ≃ₜ sphere (0 : ThreeSpace) 1) := by
  let _ := A.torusMulAction
  have hTorus (q : Torus basis) : A.linearTorus g q = -q := by
    obtain ⟨p, rfl⟩ := QuotientAddGroup.mk_surjective q
    change ((A.linear g p : Plane) : Torus basis) = -(p : Torus basis)
    rw [hL, QuotientAddGroup.mk_neg]
  obtain ⟨t, ht⟩ := QuotientAddGroup.mk_surjective (A.translation g)
  let x : Plane := (1 / 2 : ℝ) • t
  have hx : g • (x : Torus basis) = (x : Torus basis) := by
    change A.linearTorus g (x : Torus basis) + A.translation g = _
    rw [hTorus, ← ht, ← QuotientAddGroup.mk_neg, ← QuotientAddGroup.mk_add]
    apply congrArg (fun p : Plane => (p : Torus basis))
    dsimp [x]
    calc
      -((1 / 2 : ℝ) • t) + t = (-(1 / 2 : ℝ) + 1) • t := by rw [add_smul, neg_smul, one_smul]
      _ = (1 / 2 : ℝ) • t := by congr 1; norm_num
  let E := (latticeCoordinateHomeomorph basis).trans (Homeomorph.addLeft (x : Torus basis))
  have hEv (p : UnitAddCircle × UnitAddCircle) : E p = (x : Torus basis) + latticeCoordinates basis p := rfl
  have hAction (p : UnitAddCircle × UnitAddCircle) : E (-p) = g • E p := by
    rw [hEv, hEv, map_neg]
    change (x : Torus basis) + -latticeCoordinates basis p = A.linearTorus g ((x : Torus basis) +
      latticeCoordinates basis p) + A.translation g
    rw [map_add, show A.linearTorus g (x : Torus basis) + A.linearTorus g (latticeCoordinates basis p) +
       A.translation g = (A.linearTorus g (x : Torus basis) + A.translation g) +
          A.linearTorus g (latticeCoordinates basis p) by abel]
    change (x : Torus basis) + -latticeCoordinates basis p = g • (x : Torus basis) + _
    rw [hx, hTorus]
  have hOrb : CirclePairInversionQuotient ≃ₜ TorusOrbit G basis := by
    apply Homeomorph.Quotient.congr E
    intro p q
    change (p = q ∨ p = -q) ↔ MulAction.orbitRel G (Torus basis) (E p) (E q)
    rw [MulAction.orbitRel_apply, MulAction.mem_orbit_iff]
    constructor
    · rintro (rfl | rfl)
      · exact ⟨1, one_smul _ _⟩
      · exact ⟨g, (hAction q).symm⟩
    · rintro ⟨k, hk⟩
      rcases hG k with rfl | rfl
      · exact Or.inl (E.injective (by simpa only [one_smul] using hk.symm))
      · exact Or.inr (E.injective (hk.symm.trans (hAction q).symm))
  exact ⟨hOrb.symm.trans circlePairInversionQuotientHomeomorphSphere⟩

/-- An effective orientation-preserving linear part of a two-element
torus action is inversion, so the underlying quotient is a sphere. -/
theorem twoElementRotationQuotient_topology (g : G) (hG : ∀ k : G, k = 1 ∨ k = g)
    (hg : A.linear g ≠ 1) (hdet : 0 < LinearMap.det (A.linear g).toLinearMap) :
    letI := A.torusMulAction
    Nonempty (TorusOrbit G basis ≃ₜ sphere (0 : ThreeSpace) 1) := by
  have hgg : g * g = 1 := by
    rcases hG (g * g) with h | h
    · exact h
    · have he : g = 1 := mul_right_cancel (h.trans (one_mul g).symm)
      rw [he, one_mul]
  have hInj := injective_id_sub_of_isometry_det_pos (A.linear g) hg hdet
  apply A.exists_affineInversionQuotientHomeomorphSphere g hG
  intro p
  have hSq : A.linear g (A.linear g p) = p := by
    change (A.linear g * A.linear g) p = p
    rw [← map_mul, hgg, map_one]
    rfl
  let D : Plane →ₗ[ℝ] Plane := LinearMap.id - (A.linear g).toLinearMap
  have he : D (p + A.linear g p) = D 0 := by
    rw [map_zero]
    change (p + A.linear g p) - A.linear g (p + A.linear g p) = 0
    rw [map_add, hSq]
    abel
  have h0 := hInj he
  calc
    A.linear g p = (p + A.linear g p) - p := by abel
    _ = -p := by rw [h0, zero_sub]

end AffineTorusAction

end MinMax.FlatTorus
