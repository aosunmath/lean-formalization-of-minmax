import MinMax.FlatTorus.SphereRotationQuotient
import MinMax.FlatTorus.ReflectionGlideDisk
import MinMax.FlatTorus.RectangularDoubleGlideQuotient
import MinMax.FlatTorus.CenteredDoubleReflectionQuotient

/-!
# Reversing affine actions with a half turn

This module classifies the translation term of a reversing generator after
an order-two rotation has been moved to the origin.  In rectangular
reflection coordinates the translation is one of the four half-period
pairs.  The subsequent theorems transfer the resulting orbit relations to
the explicit rectangular double-reflection, reflection--glide, and
double-glide models.
-/

namespace MinMax.FlatTorus

open Complex Function Metric Set Topology
open scoped ComplexConjugate

noncomputable section

private instance : Fact (0 < (1 : ℝ)) := ⟨one_pos⟩

/-- The half-period on the period-one circle. -/
abbrev unitCircleHalf : UnitAddCircle := ((1 / 2 : ℝ) : UnitAddCircle)

/-- Reflection in the first coordinate axis followed by a translation. -/
def rectangularReversingMap (t p : UnitAddCircle × UnitAddCircle) :
    UnitAddCircle × UnitAddCircle :=
  (p.1 + t.1, -p.2 + t.2)

/-- A point of the product of period-one circles fixed by inversion is one
of the four half-period pairs. -/
theorem circlePair_eq_neg_iff (t : UnitAddCircle × UnitAddCircle) :
    t = -t ↔
      t = (0, 0) ∨ t = (unitCircleHalf, 0) ∨
        t = (0, unitCircleHalf) ∨ t = (unitCircleHalf, unitCircleHalf) := by
  rw [Prod.ext_iff]
  change (t.1 = -t.1 ∧ t.2 = -t.2) ↔ _
  rw [unitAddCircle_eq_neg_iff, unitAddCircle_eq_neg_iff]
  constructor
  · rintro ⟨h₁, h₂⟩
    rcases h₁ with h₁ | h₁ <;> rcases h₂ with h₂ | h₂
    · exact Or.inl (Prod.ext h₁ h₂)
    · exact Or.inr (Or.inr (Or.inl (Prod.ext h₁ h₂)))
    · exact Or.inr (Or.inl (Prod.ext h₁ h₂))
    · exact Or.inr (Or.inr (Or.inr (Prod.ext h₁ h₂)))
  · rintro (rfl | rfl | rfl | rfl)
    · exact ⟨Or.inl rfl, Or.inl rfl⟩
    · exact ⟨Or.inr rfl, Or.inl rfl⟩
    · exact ⟨Or.inl rfl, Or.inr rfl⟩
    · exact ⟨Or.inr rfl, Or.inr rfl⟩

namespace AffineTorusAction

variable {G : Type*} [Group G] {basis : LatticeBasis}
  (A : AffineTorusAction G basis)

private theorem linear_eq_neg_of_order_two (r : G)
    (hlinear : Injective A.linear) (hrOrder : orderOf r = 2)
    (hrDet : 0 < LinearMap.det (A.linear r).toLinearMap) :
    ∀ p : Plane, A.linear r p = -p := by
  have hrNe : A.linear r ≠ 1 := by
    intro h
    have hr : r = 1 := hlinear (h.trans (map_one A.linear).symm)
    rw [hr, orderOf_one] at hrOrder
    norm_num at hrOrder
  have hrr : r * r = 1 := by
    simpa only [pow_two, hrOrder] using pow_orderOf_eq_one r
  have hSq (p : Plane) : A.linear r (A.linear r p) = p := by
    change (A.linear r * A.linear r) p = p
    rw [← map_mul, hrr, map_one]
    rfl
  have hInj := injective_id_sub_of_isometry_det_pos (A.linear r) hrNe hrDet
  intro p
  let D : Plane →ₗ[ℝ] Plane := LinearMap.id - (A.linear r).toLinearMap
  have he : D (p + A.linear r p) = D 0 := by
    rw [map_zero]
    change (p + A.linear r p) - A.linear r (p + A.linear r p) = 0
    rw [map_add, hSq]
    abel
  have hzero := hInj he
  calc
    A.linear r p = (p + A.linear r p) - p := by abel
    _ = -p := by rw [hzero, zero_sub]

private theorem rectangular_axis_action (s : G) (c : Plane ≃ₗᵢ[ℝ] ℂ)
    (hc : ∀ p, c (A.linear s p) = conj (c p)) (u v : ℝ) :
    A.linear s (complexAxis c 1 u + complexAxis c Complex.I v) =
      complexAxis c 1 u + complexAxis c Complex.I (-v) := by
  apply c.injective
  rw [hc]
  have hLeft : c (complexAxis c 1 u + complexAxis c Complex.I v) =
      u • (1 : ℂ) + v • Complex.I := by
    rw [map_add, complexAxis_coordinates, complexAxis_coordinates]
  have hRight : c (complexAxis c 1 u + complexAxis c Complex.I (-v)) =
      u • (1 : ℂ) + (-v) • Complex.I := by
    rw [map_add, complexAxis_coordinates, complexAxis_coordinates]
  rw [hLeft, hRight]
  apply Complex.ext <;> simp [Complex.add_re, Complex.add_im]

set_option maxHeartbeats 1700000 in
/-- Put an injective affine half-turn action into rectangular reflection
coordinates.  After translating a fixed point of the half turn to the
origin, the reversing generator has one of exactly four half-period
translation terms. -/
theorem exists_rectangularHalfTurnNormalForm (r s : G)
    (hlinear : Injective A.linear) (hrOrder : orderOf r = 2)
    (hrDet : 0 < LinearMap.det (A.linear r).toLinearMap)
    (_hsDet : LinearMap.det (A.linear s).toLinearMap < 0)
    (c : Plane ≃ₗᵢ[ℝ] ℂ) (hc : ∀ p, c (A.linear s p) = conj (c p))
    {a b : ℝ} (ha : a ≠ 0) (hb : b ≠ 0)
    (hLattice : ∀ p : Plane, p ∈ lattice basis ↔
      ∃ m n : ℤ, (c p).re = (m : ℝ) * a ∧ (c p).im = (n : ℝ) * b) :
    letI := A.torusMulAction
    ∃ E : (UnitAddCircle × UnitAddCircle) ≃ₜ Torus basis,
      (∀ p, r • E p = E (-p)) ∧
      ∃ t : UnitAddCircle × UnitAddCircle,
        (∀ p, s • E p = E (rectangularReversingMap t p)) ∧
        (t = (0, 0) ∨ t = (unitCircleHalf, 0) ∨
          t = (0, unitCircleHalf) ∨ t = (unitCircleHalf, unitCircleHalf)) := by
  let _ := A.torusMulAction
  have hrLinear := A.linear_eq_neg_of_order_two r hlinear hrOrder hrDet
  have hrNe : A.linear r ≠ 1 := by
    intro h
    have hr : r = 1 := hlinear (h.trans (map_one A.linear).symm)
    rw [hr, orderOf_one] at hrOrder
    norm_num at hrOrder
  obtain ⟨x, hx⟩ := A.exists_fixedOrigin r hrNe hrDet
  let u := complexAxis c 1
  let v := complexAxis c Complex.I
  have hC (q w : ℝ) : c (u q + v w) = (q : ℂ) + (w : ℂ) * Complex.I := by
    rw [map_add, complexAxis_coordinates, complexAxis_coordinates]
    simp only [Complex.real_smul, mul_one]
  have hRe (q w : ℝ) : (c (u q + v w)).re = q := by
    rw [hC]
    simp [Complex.add_re]
  have hIm (q w : ℝ) : (c (u q + v w)).im = w := by
    rw [hC]
    simp [Complex.add_im]
  have hu : u a ∈ lattice basis := (hLattice _).mpr ⟨1, 0, by
    simpa only [map_zero, add_zero, Int.cast_one, one_mul, Int.cast_zero, zero_mul] using
      And.intro (hRe a 0) (hIm a 0)⟩
  have hv : v b ∈ lattice basis := (hLattice _).mpr ⟨0, 1, by
    simpa only [map_zero, zero_add, Int.cast_one, one_mul, Int.cast_zero, zero_mul] using
      And.intro (hRe 0 b) (hIm 0 b)⟩
  obtain ⟨F, hF, hSurj, hEval⟩ := exists_axisPeriodTorusMap c ha hb hu hv
  have hInj : Injective F := by
    apply (injective_iff_map_eq_zero F).mpr
    rintro ⟨q, w⟩ h
    obtain ⟨q₀, rfl⟩ := QuotientAddGroup.mk_surjective q
    obtain ⟨w₀, rfl⟩ := QuotientAddGroup.mk_surjective w
    rw [hEval] at h
    obtain ⟨m, n, hm, hn⟩ := (hLattice _).mp ((QuotientAddGroup.eq_zero_iff _).mp h)
    rw [hRe (q₀ * a) (w₀ * b)] at hm
    rw [hIm (q₀ * a) (w₀ * b)] at hn
    have hq : (q₀ : UnitAddCircle) = 0 := (AddCircle.coe_eq_zero_iff (1 : ℝ)).mpr
      ⟨m, by simpa only [zsmul_eq_mul, mul_one] using (mul_right_cancel₀ ha hm).symm⟩
    have hw : (w₀ : UnitAddCircle) = 0 := (AddCircle.coe_eq_zero_iff (1 : ℝ)).mpr
      ⟨n, by simpa only [zsmul_eq_mul, mul_one] using (mul_right_cancel₀ hb hn).symm⟩
    exact Prod.ext hq hw
  let e : (UnitAddCircle × UnitAddCircle) ≃ₜ Torus basis :=
    Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective F ⟨hInj, hSurj⟩) hF
  have he (p : UnitAddCircle × UnitAddCircle) : e p = F p := rfl
  have heAdd (p q : UnitAddCircle × UnitAddCircle) : e (p + q) = e p + e q := by
    simp only [he, map_add]
  have heNeg (p : UnitAddCircle × UnitAddCircle) : e (-p) = -e p := by
    simp only [he, map_neg]
  have hLinearR (p : UnitAddCircle × UnitAddCircle) : A.linearTorus r (e p) = e (-p) := by
    obtain ⟨q, hq⟩ := QuotientAddGroup.mk_surjective p.1
    obtain ⟨w, hw⟩ := QuotientAddGroup.mk_surjective p.2
    have hp : p = ((q : UnitAddCircle), (w : UnitAddCircle)) := Prod.ext hq.symm hw.symm
    subst p
    rw [he, hEval]
    change ((A.linear r (u (q * a) + v (w * b)) : Plane) : Torus basis) =
      e (-((q : UnitAddCircle), (w : UnitAddCircle)))
    rw [hrLinear]
    calc
      ((-(u (q * a) + v (w * b)) : Plane) : Torus basis) =
          -((u (q * a) + v (w * b) : Plane) : Torus basis) := by
            rw [QuotientAddGroup.mk_neg]
      _ = -e ((q : UnitAddCircle), (w : UnitAddCircle)) := by rw [he, hEval]
      _ = e (-((q : UnitAddCircle), (w : UnitAddCircle))) := (heNeg _).symm
  have hLinearS (p : UnitAddCircle × UnitAddCircle) :
      A.linearTorus s (e p) = e (p.1, -p.2) := by
    obtain ⟨q, hq⟩ := QuotientAddGroup.mk_surjective p.1
    obtain ⟨w, hw⟩ := QuotientAddGroup.mk_surjective p.2
    have hp : p = ((q : UnitAddCircle), (w : UnitAddCircle)) := Prod.ext hq.symm hw.symm
    subst p
    rw [he, hEval]
    change ((A.linear s (u (q * a) + v (w * b)) : Plane) : Torus basis) =
      e ((q : UnitAddCircle), -(w : UnitAddCircle))
    rw [A.rectangular_axis_action s c hc]
    calc
      ((u (q * a) + v (-(w * b)) : Plane) : Torus basis) =
          F ((q : UnitAddCircle), -(w : UnitAddCircle)) := by
            rw [show -(w : UnitAddCircle) = ((-w : ℝ) : UnitAddCircle) by rfl, hEval]
            congr 1
            rw [neg_mul]
      _ = e ((q : UnitAddCircle), -(w : UnitAddCircle)) := (he _).symm
  have hrs : r * s = s * r := by
    apply hlinear
    apply LinearIsometryEquiv.ext
    intro p
    simp only [map_mul]
    change A.linear r (A.linear s p) = A.linear s (A.linear r p)
    rw [hrLinear, hrLinear, map_neg]
  let y : Torus basis := s • x
  have hy : r • y = y := by
    dsimp [y]
    rw [← mul_smul, hrs, mul_smul, hx]
  let d : Torus basis := y - x
  have hdNeg : d = -d := by
    have hy' : A.linearTorus r y + A.translation r = y := hy
    have hx' : A.linearTorus r x + A.translation r = x := hx
    have hyLin : A.linearTorus r y = y - A.translation r :=
      (eq_sub_iff_add_eq).mpr hy'
    have hxLin : A.linearTorus r x = x - A.translation r :=
      (eq_sub_iff_add_eq).mpr hx'
    have hFix : A.linearTorus r d = d := by
      dsimp [d]
      rw [map_sub, hyLin, hxLin]
      abel
    have hNeg : A.linearTorus r d = -d := by
      rw [← e.apply_symm_apply d, hLinearR, heNeg, e.apply_symm_apply]
    exact hFix.symm.trans hNeg
  let t : UnitAddCircle × UnitAddCircle := e.symm d
  have htNeg : t = -t := by
    apply e.injective
    simpa only [t, e.apply_symm_apply, heNeg] using hdNeg
  let E : (UnitAddCircle × UnitAddCircle) ≃ₜ Torus basis :=
    e.trans (Homeomorph.addLeft x)
  have hE (p : UnitAddCircle × UnitAddCircle) : E p = x + e p := rfl
  have hR (p : UnitAddCircle × UnitAddCircle) : r • E p = E (-p) := by
    rw [hE, hE]
    change A.linearTorus r (x + e p) + A.translation r = x + e (-p)
    rw [map_add, hLinearR]
    have hx' : A.linearTorus r x + A.translation r = x := hx
    calc
      A.linearTorus r x + e (-p) + A.translation r =
          (A.linearTorus r x + A.translation r) + e (-p) := by abel
      _ = x + e (-p) := by rw [hx']
  have hS (p : UnitAddCircle × UnitAddCircle) :
      s • E p = E (rectangularReversingMap t p) := by
    rw [hE, hE]
    change A.linearTorus s (x + e p) + A.translation s = _
    rw [map_add, hLinearS]
    have hy' : A.linearTorus s x + A.translation s = y := rfl
    calc
      A.linearTorus s x + e (p.1, -p.2) + A.translation s =
          (A.linearTorus s x + A.translation s) + e (p.1, -p.2) := by abel
      _ = y + e (p.1, -p.2) := by rw [hy']
      _ = x + e (rectangularReversingMap t p) := by
        have hd : y = x + d := by dsimp [d]; abel
        rw [hd]
        change x + d + e (p.1, -p.2) = x + e (rectangularReversingMap t p)
        have hdt : d = e t := by simp only [t, e.apply_symm_apply]
        rw [hdt, rectangularReversingMap]
        rw [show (p.1 + t.1, -p.2 + t.2) = (p.1, -p.2) + t from rfl, heAdd]
        abel
  exact ⟨E, hR, t, hS, (circlePair_eq_neg_iff t).mp htNeg⟩

/-- The zero-shift rectangular normal form has the checked
double-reflection quotient. -/
theorem exists_rectangularDoubleReflectionQuotient_of_normalForm (r s : G)
    (hG : ∀ k : G, k = 1 ∨ k = r ∨ k = s ∨ k = r * s)
    (E : (UnitAddCircle × UnitAddCircle) ≃ₜ Torus basis) :
    letI := A.torusMulAction
    (∀ p, r • E p = E (-p)) →
    (∀ p, s • E p = E (p.1, -p.2)) →
    Nonempty (TorusOrbit G basis ≃ₜ
      RectangularMirrorInterval × RectangularMirrorInterval) := by
  let _ := A.torusMulAction
  intro hR hS
  have hRS (p : UnitAddCircle × UnitAddCircle) :
      (r * s) • E p = E (-p.1, p.2) := by
    rw [mul_smul, hS, hR]
    apply congrArg E
    apply Prod.ext <;> simp
  have hRel (p q : UnitAddCircle × UnitAddCircle) :
      MulAction.orbitRel RectangularReflectionGroup
          (UnitAddCircle × UnitAddCircle) p q ↔
        MulAction.orbitRel G (Torus basis) (E p) (E q) := by
    rw [MulAction.orbitRel_apply, MulAction.mem_orbit_iff,
      MulAction.orbitRel_apply, MulAction.mem_orbit_iff]
    constructor
    · rintro ⟨⟨g₁, g₂⟩, h⟩
      cases g₁ <;> cases g₂
      · change q = p at h
        exact ⟨1, by simpa only [one_smul] using congrArg E h⟩
      · refine ⟨s, ?_⟩
        change (q.1, -q.2) = p at h
        rw [hS]
        exact congrArg E h
      · refine ⟨r * s, ?_⟩
        change (-q.1, q.2) = p at h
        rw [hRS]
        exact congrArg E h
      · refine ⟨r, ?_⟩
        change -q = p at h
        rw [hR]
        exact congrArg E h
    · rintro ⟨k, hk⟩
      rcases hG k with (rfl | rfl | rfl | rfl)
      · exact ⟨1, E.injective (by simpa only [one_smul] using hk)⟩
      · refine ⟨doubleReflectionHalfTurn, ?_⟩
        change -q = p
        exact E.injective ((hR q).symm.trans hk)
      · refine ⟨secondReflection, ?_⟩
        change (q.1, -q.2) = p
        exact E.injective ((hS q).symm.trans hk)
      · refine ⟨firstReflection, ?_⟩
        change (-q.1, q.2) = p
        exact E.injective ((hRS q).symm.trans hk)
  let hOrbit :
      MulAction.orbitRel.Quotient RectangularReflectionGroup
          (UnitAddCircle × UnitAddCircle) ≃ₜ TorusOrbit G basis :=
    Homeomorph.Quotient.congr E hRel
  exact ⟨hOrbit.symm.trans rectangularDoubleReflectionQuotientHomeomorph⟩

/-- A mixed rectangular half-period shift, after recentering by a quarter
period, has the checked reflection--glide quotient. -/
theorem exists_reflectionGlideQuotient_of_firstShiftNormalForm (r s : G)
    (hG : ∀ k : G, k = 1 ∨ k = r ∨ k = s ∨ k = r * s)
    (E : (UnitAddCircle × UnitAddCircle) ≃ₜ Torus basis) :
    letI := A.torusMulAction
    (∀ p, r • E p = E (-p)) →
    (∀ p, s • E p = E (p.1 + unitCircleHalf, -p.2)) →
    Nonempty (TorusOrbit G basis ≃ₜ closedBall (0 : ℂ) 1) := by
  let _ := A.torusMulAction
  intro hR hS
  let q : UnitAddCircle := ((1 / 4 : ℝ) : UnitAddCircle)
  let Q : UnitAddCircle × UnitAddCircle := (q, 0)
  have hQQ : q + q = unitCircleHalf := by
    dsimp [q, unitCircleHalf]
    rw [← AddCircle.coe_add]
    norm_num
  have hHalfHalf : unitCircleHalf + unitCircleHalf = 0 :=
    unitAddCircle_half_add_half
  have hNegHalf : -unitCircleHalf = unitCircleHalf :=
    neg_eq_iff_add_eq_zero.mpr hHalfHalf
  have hHalfQuarter : unitCircleHalf + q = -q := by
    apply eq_neg_iff_add_eq_zero.mpr
    rw [add_assoc, hQQ, hHalfHalf]
  have hNegQuarter : -q = q + unitCircleHalf := by
    rw [← hHalfQuarter, add_comm]
  let E' : (UnitAddCircle × UnitAddCircle) ≃ₜ Torus basis :=
    (Homeomorph.addLeft Q).trans E
  have hE' (p : UnitAddCircle × UnitAddCircle) : E' p = E (Q + p) := rfl
  have hS' (p : UnitAddCircle × UnitAddCircle) :
      s • E' p = E' (p.1 + unitCircleHalf, -p.2) := by
    rw [hE', hE', hS]
    apply congrArg E
    apply Prod.ext
    · change (q + p.1) + unitCircleHalf = q + (p.1 + unitCircleHalf)
      abel
    · simp [Q]
  have hR' (p : UnitAddCircle × UnitAddCircle) :
      r • E' p = E' (-p.1 + unitCircleHalf, -p.2) := by
    rw [hE', hE', hR]
    apply congrArg E
    apply Prod.ext
    · change -(q + p.1) = q + (-p.1 + unitCircleHalf)
      rw [neg_add, hNegQuarter]
      abel
    · simp [Q]
  have hRS' (p : UnitAddCircle × UnitAddCircle) :
      (r * s) • E' p = E' (-p.1, p.2) := by
    rw [mul_smul, hS', hR']
    apply congrArg E'
    apply Prod.ext
    · change -(p.1 + unitCircleHalf) + unitCircleHalf = -p.1
      rw [neg_add, hNegHalf]
      rw [add_assoc, hHalfHalf, add_zero]
    · simp
  have hRel (p w : UnitAddCircle × UnitAddCircle) :
      MulAction.orbitRel ReflectionGlideGroup
          (UnitAddCircle × UnitAddCircle) p w ↔
        MulAction.orbitRel G (Torus basis) (E' p) (E' w) := by
    rw [MulAction.orbitRel_apply, MulAction.mem_orbit_iff,
      MulAction.orbitRel_apply, MulAction.mem_orbit_iff]
    constructor
    · rintro ⟨⟨g₁, g₂⟩, h⟩
      cases g₁ <;> cases g₂
      · change (1 : ReflectionGlideGroup) • w = p at h
        rw [one_smul] at h
        exact ⟨1, by simpa only [one_smul] using congrArg E' h⟩
      · refine ⟨s, ?_⟩
        change reflectionGlideSecond • w = p at h
        rw [reflectionGlideSecond_smul] at h
        change (w.1 + unitCircleHalf, -w.2) = p at h
        rw [hS']
        exact congrArg E' h
      · refine ⟨r * s, ?_⟩
        change reflectionGlideFirst • w = p at h
        rw [reflectionGlideFirst_smul] at h
        change (-w.1, w.2) = p at h
        rw [hRS']
        exact congrArg E' h
      · refine ⟨r, ?_⟩
        change reflectionGlideProduct • w = p at h
        rw [reflectionGlideProduct_smul] at h
        change (-w.1 + unitCircleHalf, -w.2) = p at h
        rw [hR']
        exact congrArg E' h
    · rintro ⟨k, hk⟩
      rcases hG k with (rfl | rfl | rfl | rfl)
      · exact ⟨1, E'.injective (by simpa only [one_smul] using hk)⟩
      · refine ⟨reflectionGlideProduct, ?_⟩
        rw [reflectionGlideProduct_smul]
        change (-w.1 + unitCircleHalf, -w.2) = p
        exact E'.injective ((hR' w).symm.trans hk)
      · refine ⟨reflectionGlideSecond, ?_⟩
        rw [reflectionGlideSecond_smul]
        change (w.1 + unitCircleHalf, -w.2) = p
        exact E'.injective ((hS' w).symm.trans hk)
      · refine ⟨reflectionGlideFirst, ?_⟩
        rw [reflectionGlideFirst_smul]
        exact E'.injective ((hRS' w).symm.trans hk)
  let hOrbit :
      MulAction.orbitRel.Quotient ReflectionGlideGroup
          (UnitAddCircle × UnitAddCircle) ≃ₜ TorusOrbit G basis :=
    Homeomorph.Quotient.congr E' hRel
  exact ⟨hOrbit.symm.trans reflectionGlideQuotientHomeomorphDisk⟩

/-- The other mixed half-period shift is the same reflection--glide model
after interchanging the two period coordinates and replacing the reversing
generator by its product with the half turn. -/
theorem exists_reflectionGlideQuotient_of_secondShiftNormalForm (r s : G)
    (hG : ∀ k : G, k = 1 ∨ k = r ∨ k = s ∨ k = r * s)
    (hrr : r * r = 1)
    (E : (UnitAddCircle × UnitAddCircle) ≃ₜ Torus basis) :
    letI := A.torusMulAction
    (∀ p, r • E p = E (-p)) →
    (∀ p, s • E p = E (p.1, -p.2 + unitCircleHalf)) →
    Nonempty (TorusOrbit G basis ≃ₜ closedBall (0 : ℂ) 1) := by
  let _ := A.torusMulAction
  intro hR hS
  let E₀ : (UnitAddCircle × UnitAddCircle) ≃ₜ Torus basis :=
    (Homeomorph.prodComm UnitAddCircle UnitAddCircle).trans E
  have hE₀ (p : UnitAddCircle × UnitAddCircle) : E₀ p = E (p.2, p.1) := rfl
  have hR₀ (p : UnitAddCircle × UnitAddCircle) : r • E₀ p = E₀ (-p) := by
    rw [hE₀, hE₀, hR]
    apply congrArg E
    apply Prod.ext <;> simp
  have hNegHalf : -unitCircleHalf = unitCircleHalf :=
    neg_eq_iff_add_eq_zero.mpr unitAddCircle_half_add_half
  have hRS₀ (p : UnitAddCircle × UnitAddCircle) :
      (r * s) • E₀ p = E₀ (p.1 + unitCircleHalf, -p.2) := by
    rw [mul_smul, hE₀, hS, hR, hE₀]
    apply congrArg E
    apply Prod.ext
    · change -p.2 = -p.2
      rfl
    · change -(-p.1 + unitCircleHalf) = p.1 + unitCircleHalf
      rw [neg_add, neg_neg, hNegHalf]
  have hG' (k : G) :
      k = 1 ∨ k = r ∨ k = r * s ∨ k = r * (r * s) := by
    rcases hG k with (rfl | rfl | rfl | rfl)
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr (Or.inr (by rw [← mul_assoc, hrr, one_mul])))
    · exact Or.inr (Or.inr (Or.inl rfl))
  exact A.exists_reflectionGlideQuotient_of_firstShiftNormalForm r (r * s)
    hG' E₀ hR₀ hRS₀

/-- The diagonal-shift rectangular normal form has the checked
double-glide quotient. -/
theorem exists_rectangularDoubleGlideQuotient_of_normalForm (r s : G)
    (hG : ∀ k : G, k = 1 ∨ k = r ∨ k = s ∨ k = r * s)
    (E : (UnitAddCircle × UnitAddCircle) ≃ₜ Torus basis) :
    letI := A.torusMulAction
    (∀ p, r • E p = E (-p)) →
    (∀ p, s • E p = E (p.1 + unitCircleHalf, -p.2 + unitCircleHalf)) →
    Nonempty (TorusOrbit G basis ≃ₜ
      EquivariantSphere.AntipodalQuotient ThreeSpace) := by
  let _ := A.torusMulAction
  intro hR hS
  have hHalfNeg : -unitCircleHalf = unitCircleHalf :=
    neg_eq_iff_add_eq_zero.mpr unitAddCircle_half_add_half
  have hRS (p : UnitAddCircle × UnitAddCircle) :
      (r * s) • E p = E (-p.1 + unitCircleHalf, p.2 + unitCircleHalf) := by
    rw [mul_smul, hS, hR]
    apply congrArg E
    apply Prod.ext
    · change -(p.1 + unitCircleHalf) = -p.1 + unitCircleHalf
      rw [neg_add, hHalfNeg]
    · change -(-p.2 + unitCircleHalf) = p.2 + unitCircleHalf
      rw [neg_add, neg_neg, hHalfNeg]
  have hRel (p q : UnitAddCircle × UnitAddCircle) :
      MulAction.orbitRel RectangularDoubleGlideGroup
          (UnitAddCircle × UnitAddCircle) p q ↔
        MulAction.orbitRel G (Torus basis) (E p) (E q) := by
    rw [MulAction.orbitRel_apply, MulAction.mem_orbit_iff,
      MulAction.orbitRel_apply, MulAction.mem_orbit_iff]
    constructor
    · rintro ⟨⟨g₁, g₂⟩, h⟩
      cases g₁ <;> cases g₂
      · change q = p at h
        exact ⟨1, by simpa only [one_smul] using congrArg E h⟩
      · refine ⟨r * s, ?_⟩
        change rectangularDoubleGlideSecond • q = p at h
        rw [rectangularDoubleGlideSecond_smul] at h
        have h' : (-q.1 + unitCircleHalf, q.2 + unitCircleHalf) = p := by
          change (-(q.1 + unitCircleHalf), -(-q.2 + unitCircleHalf)) = p at h
          rw [neg_add, neg_add, hHalfNeg, neg_neg] at h
          exact h
        rw [hRS]
        exact congrArg E h'
      · refine ⟨s, ?_⟩
        change (q.1 + unitCircleHalf, -q.2 + unitCircleHalf) = p at h
        rw [hS]
        exact congrArg E h
      · refine ⟨r, ?_⟩
        change -q = p at h
        rw [hR]
        exact congrArg E h
    · rintro ⟨k, hk⟩
      rcases hG k with (rfl | rfl | rfl | rfl)
      · exact ⟨1, E.injective (by simpa only [one_smul] using hk)⟩
      · refine ⟨rectangularDoubleGlideProduct, ?_⟩
        change -q = p
        exact E.injective ((hR q).symm.trans hk)
      · refine ⟨rectangularDoubleGlideFirst, ?_⟩
        change (q.1 + unitCircleHalf, -q.2 + unitCircleHalf) = p
        exact E.injective ((hS q).symm.trans hk)
      · refine ⟨rectangularDoubleGlideSecond, ?_⟩
        have h' : (-q.1 + unitCircleHalf, q.2 + unitCircleHalf) = p :=
          E.injective ((hRS q).symm.trans hk)
        rw [rectangularDoubleGlideSecond_smul]
        change (-(q.1 + unitCircleHalf), -(-q.2 + unitCircleHalf)) = p
        rw [neg_add, neg_add, hHalfNeg, neg_neg]
        exact h'
  let hOrbit :
      MulAction.orbitRel.Quotient RectangularDoubleGlideGroup
          (UnitAddCircle × UnitAddCircle) ≃ₜ TorusOrbit G basis :=
    Homeomorph.Quotient.congr E hRel
  exact ⟨hOrbit.symm.trans rectangularDoubleGlideQuotientHomeomorphProjectivePlane⟩

set_option maxHeartbeats 2100000 in
/-- Classification of a four-element reduced reversing action in the
rectangular lattice case.  Its orbit quotient is transferred to exactly one
of the three checked explicit models: double reflection, reflection--glide,
or double glide. -/
theorem rectangularHalfTurnQuotient_classification (r s : G)
    (hG : ∀ k : G, k = 1 ∨ k = r ∨ k = s ∨ k = r * s)
    (hlinear : Injective A.linear) (hrOrder : orderOf r = 2)
    (hrDet : 0 < LinearMap.det (A.linear r).toLinearMap)
    (hsDet : LinearMap.det (A.linear s).toLinearMap < 0)
    (c : Plane ≃ₗᵢ[ℝ] ℂ) (hc : ∀ p, c (A.linear s p) = conj (c p))
    {a b : ℝ} (ha : a ≠ 0) (hb : b ≠ 0)
    (hLattice : ∀ p : Plane, p ∈ lattice basis ↔
      ∃ m n : ℤ, (c p).re = (m : ℝ) * a ∧ (c p).im = (n : ℝ) * b) :
    letI := A.torusMulAction
    Nonempty (TorusOrbit G basis ≃ₜ
        RectangularMirrorInterval × RectangularMirrorInterval) ∨
      Nonempty (TorusOrbit G basis ≃ₜ closedBall (0 : ℂ) 1) ∨
      Nonempty (TorusOrbit G basis ≃ₜ
        EquivariantSphere.AntipodalQuotient ThreeSpace) := by
  let _ := A.torusMulAction
  obtain ⟨E, hR, t, hS, ht⟩ := A.exists_rectangularHalfTurnNormalForm r s
    hlinear hrOrder hrDet hsDet c hc ha hb hLattice
  have hrr : r * r = 1 := by
    simpa only [pow_two, hrOrder] using pow_orderOf_eq_one r
  rcases ht with rfl | rfl | rfl | rfl
  · left
    apply A.exists_rectangularDoubleReflectionQuotient_of_normalForm r s hG E hR
    intro p
    simpa [rectangularReversingMap] using hS p
  · right; left
    apply A.exists_reflectionGlideQuotient_of_firstShiftNormalForm r s hG E hR
    intro p
    simpa [rectangularReversingMap] using hS p
  · right; left
    apply A.exists_reflectionGlideQuotient_of_secondShiftNormalForm r s hG hrr E hR
    intro p
    simpa [rectangularReversingMap] using hS p
  · right; right
    apply A.exists_rectangularDoubleGlideQuotient_of_normalForm r s hG E hR
    intro p
    simpa [rectangularReversingMap] using hS p

end AffineTorusAction

end

end MinMax.FlatTorus
