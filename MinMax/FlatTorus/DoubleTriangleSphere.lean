import MinMax.FlatTorus.TriangleDisk

/-!
# The third-turn quotient of the period torus

Each triangle folds to a disk. The two disks are mapped to opposite
hemispheres and agree along the common diagonal after taking orbits.
-/

namespace MinMax.FlatTorus

open Function Metric Set Topology
open scoped ComplexConjugate

noncomputable section

private instance : Fact (0 < (1 : ℝ)) := ⟨one_pos⟩

private def hemisphereHeight (z : ℂ) : ℝ := Real.sqrt (1 - ‖z‖ ^ 2)

private theorem hemisphereHeight_sq {z : ℂ} (hz : ‖z‖ ≤ 1) :
    hemisphereHeight z ^ 2 = 1 - ‖z‖ ^ 2 :=
  Real.sq_sqrt (sub_nonneg.mpr (pow_le_pow_left₀ (norm_nonneg _) hz 2 |>.trans_eq (one_pow _)))

private def signedHeight (z : ℂ) (b : Bool) : ℝ :=
  if b then -hemisphereHeight z else hemisphereHeight z

private theorem signedHeight_sq (z : ℂ) (b : Bool) : signedHeight z b ^ 2 = hemisphereHeight z ^ 2 := by
  cases b <;> simp [signedHeight]

private theorem signedHeight_eq_iff (z : ℂ) (b d : Bool) :
    signedHeight z b = signedHeight z d ↔ b = d ∨ hemisphereHeight z = 0 := by
  cases b <;> cases d <;> simp [signedHeight] <;> constructor <;> intro h <;> linarith

private theorem signedHeight_conj_not (z : ℂ) (b : Bool) :
    signedHeight (conj z) (!b) = -signedHeight z b := by
  cases b <;> simp [signedHeight, hemisphereHeight]

private theorem signedHeight_not (z : ℂ) (b : Bool) :
    signedHeight z (!b) = -signedHeight z b := by
  cases b <;> simp [signedHeight]

/-- Project the folded triangles to opposite hemispheres. -/
private def doubleTriangleToSphere (p : PeriodTriangle × Bool) : LatitudeSphere := by
  let z := triangleDiskFold p.1
  let h := signedHeight z p.2
  refine ⟨(z.re, ⟨z.im, h⟩), ?_⟩
  have hn : ‖(⟨z.im, h⟩ : ℂ)‖ ^ 2 = z.im ^ 2 + h ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    exact (by ring : z.im * z.im + h * h = z.im ^ 2 + h ^ 2)
  change z.re ^ 2 + ‖(⟨z.im, h⟩ : ℂ)‖ ^ 2 = 1
  rw [hn, show h ^ 2 = hemisphereHeight z ^ 2 from signedHeight_sq z p.2,
    hemisphereHeight_sq (norm_triangleDiskFold_le_one p.1)]
  linarith only [Complex.sq_norm_sub_sq_re z]

private theorem continuous_doubleTriangleToSphere : Continuous doubleTriangleToSphere := by
  apply continuous_prod_of_discrete_right.mpr
  intro b
  let z : PeriodTriangle → ℂ := triangleDiskFold
  let h : PeriodTriangle → ℝ := fun p => signedHeight (z p) b
  have hz : Continuous z := continuous_triangleDiskFold
  have HH : Continuous (fun p => hemisphereHeight (z p)) :=
    (continuous_const.sub (hz.norm.pow 2)).sqrt
  have hh : Continuous h := by
    cases b
    · exact HH
    · exact HH.neg
  have hc : Continuous (fun p => (⟨(z p).im, h p⟩ : ℂ)) := by
    have he : (fun p => (⟨(z p).im, h p⟩ : ℂ)) = fun p => ((z p).im : ℂ) + (h p : ℂ) * Complex.I := by
      funext p
      exact Complex.ext (by simp [Complex.add_re]) (by simp [Complex.add_im])
    rw [he]
    exact (Complex.continuous_ofReal.comp (Complex.continuous_im.comp hz)).add
      ((Complex.continuous_ofReal.comp hh).mul_const _)
  exact ((Complex.continuous_re.comp hz).prodMk hc).subtype_mk _

private theorem doubleTriangleToSphere_surjective : Surjective doubleTriangleToSphere := by
  rintro ⟨⟨r, u⟩, h⟩
  let z : ℂ := ⟨r, u.re⟩
  have hN : ‖z‖ ^ 2 = r ^ 2 + u.re ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    change r * r + u.re * u.re = r ^ 2 + u.re ^ 2
    ring
  have hu := Complex.sq_norm_sub_sq_re u
  have hz : ‖z‖ ≤ 1 := (sq_le_sq₀ (norm_nonneg z) zero_le_one).mp (by
    change r ^ 2 + ‖u‖ ^ 2 = 1 at h
    rw [hN, one_pow]
    linarith only [hu, h, sq_nonneg u.im])
  obtain ⟨p, hp⟩ := exists_triangleDiskFold_eq z hz
  have hHeight : hemisphereHeight z = |u.im| := by
    apply (sq_eq_sq₀ (Real.sqrt_nonneg _) (abs_nonneg _)).mp
    change hemisphereHeight z ^ 2 = |u.im| ^ 2
    rw [hemisphereHeight_sq hz, sq_abs, hN]
    change r ^ 2 + ‖u‖ ^ 2 = 1 at h
    linarith only [hu, h]
  by_cases hu₀ : 0 ≤ u.im
  · refine ⟨(p, false), Subtype.ext (Prod.ext ?_ (Complex.ext ?_ ?_))⟩
    · change (triangleDiskFold p).re = r
      rw [hp]
    · change (triangleDiskFold p).im = u.re
      rw [hp]
    · change hemisphereHeight (triangleDiskFold p) = u.im
      rw [hp, hHeight, abs_of_nonneg hu₀]
  · refine ⟨(p, true), Subtype.ext (Prod.ext ?_ (Complex.ext ?_ ?_))⟩
    · change (triangleDiskFold p).re = r
      rw [hp]
    · change (triangleDiskFold p).im = u.re
      rw [hp]
    · change -hemisphereHeight (triangleDiskFold p) = u.im
      rw [hp, hHeight, abs_of_neg (lt_of_not_ge hu₀), neg_neg]

private theorem hemisphereHeight_triangle_eq_zero (p : PeriodTriangle) :
    hemisphereHeight (triangleDiskFold p) = 0 ↔ p.OnBoundary := by
  rw [← norm_triangleDiskFold_eq_one_iff]
  have h := hemisphereHeight_sq (norm_triangleDiskFold_le_one p)
  constructor
  · intro hz
    rw [hz, zero_pow (by decide : 2 ≠ 0)] at h
    apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
    linarith only [h]
  · intro he
    rw [he, one_pow, sub_self] at h
    by_contra hn
    exact pow_ne_zero 2 hn h

private theorem doubleTriangleToSphere_eq_iff (p q : PeriodTriangle × Bool) :
    doubleTriangleToSphere p = doubleTriangleToSphere q ↔
      (p.1 = q.1 ∨ p.1 = q.1.rotate ∨ p.1 = q.1.rotate.rotate) ∧ (p.2 = q.2 ∨ p.1.OnBoundary) := by
  have hChange : doubleTriangleToSphere p = doubleTriangleToSphere q ↔
      triangleDiskFold p.1 = triangleDiskFold q.1 ∧
        signedHeight (triangleDiskFold p.1) p.2 = signedHeight (triangleDiskFold q.1) q.2 := by
    constructor
    · intro h
      exact ⟨Complex.ext
        (congrArg (fun s : LatitudeSphere => s.val.1) h)
        (congrArg (fun s : LatitudeSphere => s.val.2.re) h),
        congrArg (fun s : LatitudeSphere => s.val.2.im) h⟩
    · rintro ⟨hz, h⟩
      exact Subtype.ext (Prod.ext (congrArg Complex.re hz) (Complex.ext (congrArg Complex.im hz) h))
  rw [hChange]
  constructor
  · rintro ⟨hz, h⟩
    rw [← hz, signedHeight_eq_iff, hemisphereHeight_triangle_eq_zero] at h
    exact ⟨(triangleDiskFold_eq_iff _ _).mp hz, h⟩
  · rintro ⟨hr, h⟩
    have hz := (triangleDiskFold_eq_iff _ _).mpr hr
    refine ⟨hz, ?_⟩
    rwa [← hz, signedHeight_eq_iff, hemisphereHeight_triangle_eq_zero]

private theorem doubleTriangleToSphere_reflect (p : PeriodTriangle × Bool) :
    (doubleTriangleToSphere (p.1.reflect, !p.2)).val =
      ((doubleTriangleToSphere p).val.1, -(doubleTriangleToSphere p).val.2) := by
  refine Prod.ext ?_ (Complex.ext ?_ ?_)
  · change (triangleDiskFold p.1.reflect).re = (triangleDiskFold p.1).re
    rw [triangleDiskFold_reflect, Complex.conj_re]
  · change (triangleDiskFold p.1.reflect).im = -(triangleDiskFold p.1).im
    rw [triangleDiskFold_reflect, Complex.conj_im]
  · change signedHeight (triangleDiskFold p.1.reflect) (!p.2) = -signedHeight (triangleDiskFold p.1) p.2
    rw [triangleDiskFold_reflect, signedHeight_conj_not]

private theorem doubleTriangleToSphere_toggle (p : PeriodTriangle × Bool) :
    (doubleTriangleToSphere (p.1, !p.2)).val =
      ((doubleTriangleToSphere p).val.1, conj (doubleTriangleToSphere p).val.2) := by
  refine Prod.ext rfl (Complex.ext rfl ?_)
  change signedHeight (triangleDiskFold p.1) (!p.2) = -signedHeight (triangleDiskFold p.1) p.2
  exact signedHeight_not _ _

private def periodTriangleCircleMap : C(PeriodTriangle × Bool, UnitAddCircle × UnitAddCircle) :=
  ⟨periodTriangleToCirclePair, continuous_periodTriangleToCirclePair⟩

private theorem isQuotientMap_periodTriangleToCirclePair : IsQuotientMap periodTriangleCircleMap :=
  continuous_periodTriangleToCirclePair.isClosedMap.isQuotientMap
    continuous_periodTriangleToCirclePair periodTriangleToCirclePair_surjective

private theorem doubleTriangleToSphere_factors : FactorsThrough doubleTriangleToSphere periodTriangleToCirclePair :=
  fun _ _ h => (doubleTriangleToSphere_eq_iff _ _).mpr (periodTriangleToCirclePair_eq_imp h)

/-- The sphere-valued quotient map for third-turn orbits on two period circles. -/
def thirdTurnCirclePairFold : C(UnitAddCircle × UnitAddCircle, LatitudeSphere) :=
  isQuotientMap_periodTriangleToCirclePair.lift
    ⟨doubleTriangleToSphere, continuous_doubleTriangleToSphere⟩ doubleTriangleToSphere_factors

private theorem thirdTurnCirclePairFold_eval (p : PeriodTriangle × Bool) :
    thirdTurnCirclePairFold (periodTriangleToCirclePair p) = doubleTriangleToSphere p := by
  have h := isQuotientMap_periodTriangleToCirclePair.lift_comp
    ⟨doubleTriangleToSphere, continuous_doubleTriangleToSphere⟩ doubleTriangleToSphere_factors
  exact congrArg (fun F : C(PeriodTriangle × Bool, LatitudeSphere) => F p) h

theorem thirdTurnCirclePairFold_surjective : Surjective thirdTurnCirclePairFold := by
  intro z
  obtain ⟨p, hp⟩ := doubleTriangleToSphere_surjective z
  exact ⟨periodTriangleToCirclePair p, (thirdTurnCirclePairFold_eval p).trans hp⟩

theorem thirdTurnCirclePairFold_neg (p : UnitAddCircle × UnitAddCircle) :
    (thirdTurnCirclePairFold (-p)).val = ((thirdTurnCirclePairFold p).val.1, -(thirdTurnCirclePairFold p).val.2) := by
  obtain ⟨q, rfl⟩ := periodTriangleToCirclePair_surjective p
  rw [← periodTriangleToCirclePair_reflect, thirdTurnCirclePairFold_eval, thirdTurnCirclePairFold_eval]
  exact doubleTriangleToSphere_reflect q

/-- Interchanging the two period-circle coordinates fixes the latitude and
complex-conjugates the longitude on the third-turn sphere. -/
theorem thirdTurnCirclePairFold_swap (p : UnitAddCircle × UnitAddCircle) :
    (thirdTurnCirclePairFold (p.2, p.1)).val =
      ((thirdTurnCirclePairFold p).val.1, conj (thirdTurnCirclePairFold p).val.2) := by
  obtain ⟨⟨q, b⟩, rfl⟩ := periodTriangleToCirclePair_surjective p
  have hSwap :
      ((periodTriangleToCirclePair (q, b)).2, (periodTriangleToCirclePair (q, b)).1) =
        periodTriangleToCirclePair (q, !b) := by
    cases b <;> rfl
  rw [hSwap, thirdTurnCirclePairFold_eval, thirdTurnCirclePairFold_eval]
  exact doubleTriangleToSphere_toggle (q, b)

theorem thirdTurnCirclePairFold_invariant (p : UnitAddCircle × UnitAddCircle) :
    thirdTurnCirclePairFold (thirdTurnCirclePair p) = thirdTurnCirclePairFold p := by
  obtain ⟨⟨q, b⟩, rfl⟩ := periodTriangleToCirclePair_surjective p
  cases b
  · rw [← periodTriangleToCirclePair_rotate_false, thirdTurnCirclePairFold_eval, thirdTurnCirclePairFold_eval]
    exact (doubleTriangleToSphere_eq_iff _ _).mpr ⟨Or.inr (Or.inl rfl), Or.inl rfl⟩
  · rw [← periodTriangleToCirclePair_rotate_true, thirdTurnCirclePairFold_eval, thirdTurnCirclePairFold_eval]
    exact (doubleTriangleToSphere_eq_iff _ _).mpr ⟨Or.inr (Or.inr rfl), Or.inl rfl⟩

/-- The exact fibers of the sphere quotient map are the third-turn orbits. -/
theorem thirdTurnCirclePairFold_eq_iff (p q : UnitAddCircle × UnitAddCircle) :
    thirdTurnCirclePairFold p = thirdTurnCirclePairFold q ↔ PeriodThirdTurnRel p q := by
  constructor
  · obtain ⟨a, rfl⟩ := periodTriangleToCirclePair_surjective p
    obtain ⟨b, rfl⟩ := periodTriangleToCirclePair_surjective q
    rw [thirdTurnCirclePairFold_eval, thirdTurnCirclePairFold_eval, doubleTriangleToSphere_eq_iff]
    exact fun h => periodTriangleToCirclePair_rel h.1 h.2
  · rintro (rfl | rfl | rfl)
    · rfl
    · exact thirdTurnCirclePairFold_invariant q
    · rw [thirdTurnCirclePairFold_invariant, thirdTurnCirclePairFold_invariant]

end

end MinMax.FlatTorus
