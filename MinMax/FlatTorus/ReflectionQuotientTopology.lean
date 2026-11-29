import MinMax.FlatTorus.ReflectionFixedLoci
import MinMax.FlatTorus.QuotientFilling
import Mathlib.Analysis.Normed.Group.AddCircle
import Mathlib.Topology.Homeomorph.Quotient

/-!
# Quotient topology for a reflected period circle

The norm on the period circle folds each pair of opposite points to one
point of a closed interval. In a product of circles this gives the annulus.
-/

namespace MinMax.FlatTorus

open Function Set Topology

private instance : Fact (0 < (1 : ℝ)) := ⟨one_pos⟩

/-- The orbits of an involution consist of each point and its image. -/
def involutionOrbitSetoid {X : Type*} (f : X → X) (hf : Involutive f) : Setoid X where
  r x y := x = y ∨ x = f y
  iseqv := by
    constructor
    · intro x
      exact Or.inl rfl
    · intro x y h
      rcases h with h | h
      · exact Or.inl h.symm
      · exact Or.inr ((congrArg f h).trans (hf y)).symm
    · intro x y z h₁ h₂
      rcases h₁ with rfl | h₁
      · exact h₂
      · rcases h₂ with rfl | h₂
        · exact Or.inr h₁
        · exact Or.inl (h₁.trans ((congrArg f h₂).trans (hf z)))

/-- A continuous surjection from a compact space to a Hausdorff space
identifies a quotient when its fibers are the prescribed equivalence classes. -/
noncomputable def quotientHomeomorphOfFibers {X Y : Type*} [TopologicalSpace X] [CompactSpace X]
    [TopologicalSpace Y] [T2Space Y] (s : Setoid X) (F : X → Y)
    (hF : Continuous F) (hSurj : Surjective F) (hFibers : ∀ x y, F x = F y ↔ s.r x y) :
    Quotient s ≃ₜ Y := by
  let respects (x y : X) (h : s.r x y) : F x = F y := (hFibers x y).mpr h
  let q : Quotient s → Y := Quotient.lift F respects
  have hq : Continuous q := continuous_quot_lift respects hF
  have hBij : Bijective q := by
    constructor
    · intro x y
      induction x, y using Quotient.inductionOn₂ with
      | h x y => exact fun he => Quotient.sound ((hFibers x y).mp he)
    · intro y
      obtain ⟨x, hx⟩ := hSurj y
      exact ⟨Quotient.mk'' x, hx⟩
  exact Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective q hBij) hq

/-- A continuous surjection whose fibers are involution orbits gives a
homeomorphism from the compact orbit quotient to its Hausdorff target. -/
noncomputable def involutionOrbitHomeomorph {X Y : Type*} [TopologicalSpace X] [CompactSpace X]
    [TopologicalSpace Y] [T2Space Y] (f : X → X) (hf : Involutive f) (F : X → Y)
    (hF : Continuous F) (hSurj : Surjective F) (hFibers : ∀ x y, F x = F y ↔ x = y ∨ x = f y) :
    Quotient (involutionOrbitSetoid f hf) ≃ₜ Y :=
  quotientHomeomorphOfFibers (involutionOrbitSetoid f hf) F hF hSurj hFibers

/-- Equal norm on the period circle means equality up to negation. -/
theorem unitAddCircle_norm_eq_iff (u v : UnitAddCircle) : ‖u‖ = ‖v‖ ↔ u = v ∨ u = -v := by
  constructor
  · intro h
    let a := AddCircle.equivIoc (1 : ℝ) (-1 / 2) u
    let b := AddCircle.equivIoc (1 : ℝ) (-1 / 2) v
    have ha : ((a.val : ℝ) : UnitAddCircle) = u := AddCircle.coe_equivIoc
    have hb : ((b.val : ℝ) : UnitAddCircle) = v := AddCircle.coe_equivIoc
    have hAbs (r : Ioc (-1 / 2 : ℝ) (-1 / 2 + 1)) : |r.val| ≤ |(1 : ℝ)| / 2 := by
      rw [abs_one, abs_le]
      exact ⟨by linarith [r.property.1], by linarith [r.property.2]⟩
    rw [← ha, ← hb, (AddCircle.norm_coe_eq_abs_iff _ one_ne_zero).mpr (hAbs a),
      (AddCircle.norm_coe_eq_abs_iff _ one_ne_zero).mpr (hAbs b)] at h
    rcases abs_eq_abs.mp h with he | he
    · exact Or.inl (ha.symm.trans ((congrArg (fun t : ℝ => (t : UnitAddCircle)) he).trans hb))
    · refine Or.inr (ha.symm.trans ?_)
      rw [he, AddCircle.coe_neg, hb]
  · rintro (rfl | rfl)
    · rfl
    · exact norm_neg _

/-- The annulus is the quotient of a product of period circles by
reflection of the second circle. -/
noncomputable def circleReflectionQuotientHomeomorphAnnulus :
    Quotient (involutionOrbitSetoid (fun p : UnitAddCircle × UnitAddCircle => (p.1, -p.2))
      (fun p => Prod.ext rfl (neg_neg p.2))) ≃ₜ UnitAddCircle × Icc (0 : ℝ) (1 / 2) := by
  let I := Icc (0 : ℝ) (1 / 2)
  have hBound (t : UnitAddCircle) : ‖t‖ ∈ I := by
    exact ⟨norm_nonneg _, by simpa only [abs_one] using AddCircle.norm_le_half_period 1 (x := t) one_ne_zero⟩
  let F : UnitAddCircle × UnitAddCircle → UnitAddCircle × I := fun p => (p.1, ⟨‖p.2‖, hBound p.2⟩)
  apply involutionOrbitHomeomorph _ _ F (continuous_fst.prodMk (continuous_snd.norm.subtype_mk fun p => hBound p.2))
  · rintro ⟨u, t⟩
    let v : UnitAddCircle := (t.val : ℝ)
    refine ⟨(u, v), Prod.ext rfl (Subtype.ext ?_)⟩
    change ‖(t.val : UnitAddCircle)‖ = t.val
    rw [(AddCircle.norm_coe_eq_abs_iff _ one_ne_zero).mpr (by simpa only [abs_one, abs_of_nonneg t.property.1] using t.property.2),
      abs_of_nonneg t.property.1]
  · intro x y
    constructor
    · intro h
      have h₁ : x.1 = y.1 := congrArg (fun p : UnitAddCircle × I => p.1) h
      have h₂ : ‖x.2‖ = ‖y.2‖ := congrArg (fun p : UnitAddCircle × I => p.2.val) h
      rcases (unitAddCircle_norm_eq_iff _ _).mp h₂ with he | he
      · exact Or.inl (Prod.ext h₁ he)
      · exact Or.inr (Prod.ext h₁ he)
    · rintro (rfl | he)
      · rfl
      · rw [he]
        exact Prod.ext rfl (Subtype.ext (norm_neg _))

/-- A pair of axis periods gives a continuous surjection from the
product of two period-one circles to the flat torus. -/
theorem exists_axisPeriodTorusMap {basis : LatticeBasis} (c : Plane ≃ₗᵢ[ℝ] ℂ) {a b : ℝ}
    (ha : a ≠ 0) (hb : b ≠ 0) (huv : complexAxis c 1 a ∈ lattice basis)
    (hvv : complexAxis c Complex.I b ∈ lattice basis) :
    ∃ F : UnitAddCircle × UnitAddCircle →+ Torus basis, Continuous F ∧ Surjective F ∧ ∀ s t : ℝ,
      F ((s : UnitAddCircle), (t : UnitAddCircle)) =
        ((complexAxis c 1 (s * a) + complexAxis c Complex.I (t * b) : Plane) : Torus basis) := by
  let u := complexAxis c 1
  let v := complexAxis c Complex.I
  let w₀ : lattice basis := ⟨u a, huv⟩
  let w₁ : lattice basis := ⟨v b, hvv⟩
  let F : UnitAddCircle × UnitAddCircle →+ Torus basis :=
    { toFun := fun p => latticeLine basis w₀ p.1 + latticeLine basis w₁ p.2
      map_zero' := by simp
      map_add' := fun p q => by
        change latticeLine basis w₀ (p.1 + q.1) + latticeLine basis w₁ (p.2 + q.2) = _
        simp only [map_add]
        abel }
  have hF : Continuous F := ((continuous_latticeLine basis w₀).comp continuous_fst).add
    ((continuous_latticeLine basis w₁).comp continuous_snd)
  have hEval (s t : ℝ) : F ((s : UnitAddCircle), (t : UnitAddCircle)) =
      ((u (s * a) + v (t * b) : Plane) : Torus basis) := by
    change latticeLine basis w₀ (s : UnitAddCircle) + latticeLine basis w₁ (t : UnitAddCircle) = _
    rw [latticeLine_coe, latticeLine_coe, ← QuotientAddGroup.mk_add]
    apply congrArg (fun p : Plane => (p : Torus basis))
    change s • u a + t • v b = _
    rw [← map_smul, ← map_smul, smul_eq_mul, smul_eq_mul]
  have hSurj : Surjective F := by
    intro q
    obtain ⟨p, rfl⟩ := QuotientAddGroup.mk_surjective q
    refine ⟨(((c p).re / a : ℝ), ((c p).im / b : ℝ)), ?_⟩
    rw [hEval, div_mul_cancel₀ _ ha, div_mul_cancel₀ _ hb]
    exact congrArg (fun p : Plane => (p : Torus basis)) (complexAxis_add_coordinates c p)
  exact ⟨F, hF, hSurj, hEval⟩

set_option maxHeartbeats 850000 in
/-- A rectangular lattice in complex coordinates identifies its quotient
with the product of the two period-one circles. -/
theorem exists_rectangularTorusCoordinates {basis : LatticeBasis} (c : Plane ≃ₗᵢ[ℝ] ℂ) {a b : ℝ}
    (ha : a ≠ 0) (hb : b ≠ 0)
    (hLattice : ∀ p : Plane, p ∈ lattice basis ↔
      ∃ m n : ℤ, (c p).re = (m : ℝ) * a ∧ (c p).im = (n : ℝ) * b) :
    ∃ e : UnitAddCircle × UnitAddCircle ≃ₜ Torus basis, ∀ s t : ℝ,
      e ((s : UnitAddCircle), (t : UnitAddCircle)) =
        ((complexAxis c 1 (s * a) + complexAxis c Complex.I (t * b) : Plane) : Torus basis) := by
  let u := complexAxis c 1
  let v := complexAxis c Complex.I
  have hC (r s : ℝ) : c (u r + v s) = (r : ℂ) + (s : ℂ) * Complex.I := by
    rw [map_add, show c (u r) = r • (1 : ℂ) from complexAxis_coordinates c 1 _,
      show c (v s) = s • Complex.I from complexAxis_coordinates c Complex.I _]
    simp only [Complex.real_smul, mul_one]
  have hRe (r s : ℝ) : (c (u r + v s)).re = r := by
    rw [hC]
    simp [Complex.add_re]
  have hIm (r s : ℝ) : (c (u r + v s)).im = s := by
    rw [hC]
    simp [Complex.add_im]
  have huv : u a ∈ lattice basis := (hLattice _).mpr ⟨1, 0, by
    simpa only [map_zero, add_zero, Int.cast_one, one_mul, Int.cast_zero, zero_mul] using
      And.intro (hRe a 0) (hIm a 0)⟩
  have hvv : v b ∈ lattice basis := (hLattice _).mpr ⟨0, 1, by
    simpa only [map_zero, zero_add, Int.cast_one, one_mul, Int.cast_zero, zero_mul] using
      And.intro (hRe 0 b) (hIm 0 b)⟩
  obtain ⟨F, hF, hSurj, hEval⟩ := exists_axisPeriodTorusMap c ha hb huv hvv
  have hInj : Injective F := by
    apply (injective_iff_map_eq_zero F).mpr
    rintro ⟨x, y⟩ h
    obtain ⟨s, rfl⟩ := QuotientAddGroup.mk_surjective x
    obtain ⟨t, rfl⟩ := QuotientAddGroup.mk_surjective y
    rw [hEval] at h
    obtain ⟨m, n, hm, hn⟩ := (hLattice _).mp ((QuotientAddGroup.eq_zero_iff _).mp h)
    rw [hRe (s * a) (t * b)] at hm
    rw [hIm (s * a) (t * b)] at hn
    have hs : (s : UnitAddCircle) = 0 := (AddCircle.coe_eq_zero_iff (1 : ℝ)).mpr
      ⟨m, by simpa only [zsmul_eq_mul, mul_one] using (mul_right_cancel₀ ha hm).symm⟩
    have ht : (t : UnitAddCircle) = 0 := (AddCircle.coe_eq_zero_iff (1 : ℝ)).mpr
      ⟨n, by simpa only [zsmul_eq_mul, mul_one] using (mul_right_cancel₀ hb hn).symm⟩
    exact Prod.ext hs ht
  exact ⟨Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective F ⟨hInj, hSurj⟩) hF, hEval⟩

/-- Reflection of the second circle with translation on the first. -/
def circleReflectionWithShift (d : UnitAddCircle) (p : UnitAddCircle × UnitAddCircle) :
    UnitAddCircle × UnitAddCircle := (p.1 + d, -p.2)

theorem involutive_circleReflectionWithShift {d : UnitAddCircle} (hd : d + d = 0) :
    Involutive (circleReflectionWithShift d) := fun p =>
  Prod.ext (by change (p.1 + d) + d = p.1; rw [add_assoc, hd, add_zero]) (neg_neg p.2)

namespace AffineTorusAction

open scoped ComplexConjugate

variable {G : Type*} [Group G] {basis : LatticeBasis} (A : AffineTorusAction G basis)

set_option maxHeartbeats 1250000 in
/-- A rectangular affine reflection quotient is identified with its
product-circle action, including the horizontal shift. -/
theorem exists_rectangularAffineReflectionQuotientHomeomorph (g : G) (hG : ∀ k : G, k = 1 ∨ k = g)
    (c : Plane ≃ₗᵢ[ℝ] ℂ) (hc : ∀ p, c (A.linear g p) = conj (c p)) {a b : ℝ} (ha : a ≠ 0) (hb : b ≠ 0)
    (hLattice : ∀ p : Plane, p ∈ lattice basis ↔
      ∃ m n : ℤ, (c p).re = (m : ℝ) * a ∧ (c p).im = (n : ℝ) * b)
    (x : Plane) (d : ℝ) (hd : (d : UnitAddCircle) + (d : UnitAddCircle) = 0)
    (hShift : letI := A.torusMulAction; ∀ y : Plane, g • ((x + y : Plane) : Torus basis) =
      ((x + A.linear g y + complexAxis c 1 (d * a) : Plane) : Torus basis)) :
    letI := A.torusMulAction
    Nonempty (TorusOrbit G basis ≃ₜ Quotient (involutionOrbitSetoid (circleReflectionWithShift (d : UnitAddCircle))
      (involutive_circleReflectionWithShift hd))) := by
  let _ := A.torusMulAction
  obtain ⟨e, he⟩ := exists_rectangularTorusCoordinates c ha hb hLattice
  let u := complexAxis c 1
  let v := complexAxis c Complex.I
  let E := e.trans (Homeomorph.addLeft (x : Torus basis))
  have hE (s t : ℝ) : E ((s : UnitAddCircle), (t : UnitAddCircle)) =
      ((x + (u (s * a) + v (t * b)) : Plane) : Torus basis) := by
    change (x : Torus basis) + e ((s : UnitAddCircle), (t : UnitAddCircle)) = _
    rw [he, ← QuotientAddGroup.mk_add]
  have hU (r : ℝ) : A.linear g (u r) = u r := by
    apply c.injective
    rw [hc, show c (u r) = r • (1 : ℂ) from complexAxis_coordinates c 1 r]
    simp [Complex.real_smul]
  have hV (r : ℝ) : A.linear g (v r) = -v r := by
    apply c.injective
    rw [hc, map_neg, show c (v r) = r • Complex.I from complexAxis_coordinates c Complex.I r]
    simp [Complex.real_smul]
  let R := circleReflectionWithShift (d : UnitAddCircle)
  have hR : Involutive R := involutive_circleReflectionWithShift hd
  have hAction (p : UnitAddCircle × UnitAddCircle) : E (R p) = g • E p := by
    rcases p with ⟨s, t⟩
    obtain ⟨r, rfl⟩ := QuotientAddGroup.mk_surjective s
    obtain ⟨q, rfl⟩ := QuotientAddGroup.mk_surjective t
    change E ((r : UnitAddCircle) + (d : UnitAddCircle), -(q : UnitAddCircle)) =
      g • E ((r : UnitAddCircle), (q : UnitAddCircle))
    rw [← AddCircle.coe_add, ← AddCircle.coe_neg, hE, hE, hShift]
    apply congrArg (fun p : Plane => (p : Torus basis))
    change x + (u ((r + d) * a) + v ((-q) * b)) =
      x + A.linear g (u (r * a) + v (q * b)) + u (d * a)
    simp only [add_mul, neg_mul, map_add, map_neg, hU, hV]
    abel
  have hOrbits : Quotient (involutionOrbitSetoid R hR) ≃ₜ TorusOrbit G basis := by
    apply Homeomorph.Quotient.congr E
    intro p q
    change (p = q ∨ p = R q) ↔ MulAction.orbitRel G (Torus basis) (E p) (E q)
    rw [MulAction.orbitRel_apply, MulAction.mem_orbit_iff]
    constructor
    · rintro (rfl | rfl)
      · exact ⟨1, one_smul _ _⟩
      · exact ⟨g, (hAction q).symm⟩
    · rintro ⟨k, hk⟩
      rcases hG k with rfl | rfl
      · exact Or.inl (E.injective (by simpa only [one_smul] using hk.symm))
      · exact Or.inr (E.injective (hk.symm.trans (hAction q).symm))
  exact ⟨hOrbits.symm⟩

/-- The quotient of a rectangular torus by a reflection with fixed points
is homeomorphic to an annulus. -/
theorem exists_rectangularReflectionQuotientHomeomorphAnnulus (g : G) (hG : ∀ k : G, k = 1 ∨ k = g)
    (c : Plane ≃ₗᵢ[ℝ] ℂ) (hc : ∀ p, c (A.linear g p) = conj (c p)) {a b : ℝ} (ha : a ≠ 0) (hb : b ≠ 0)
    (hLattice : ∀ p : Plane, p ∈ lattice basis ↔
      ∃ m n : ℤ, (c p).re = (m : ℝ) * a ∧ (c p).im = (n : ℝ) * b)
    (x : Plane) (hx : letI := A.torusMulAction; g • (x : Torus basis) = (x : Torus basis)) :
    letI := A.torusMulAction
    Nonempty (TorusOrbit G basis ≃ₜ UnitAddCircle × Icc (0 : ℝ) (1 / 2)) := by
  let _ := A.torusMulAction
  have hShift (y : Plane) : g • ((x + y : Plane) : Torus basis) = ((x + A.linear g y : Plane) : Torus basis) := by
    change A.linearTorus g ((x + y : Plane) : Torus basis) + A.translation g = _
    change A.linearTorus g (x : Torus basis) + A.translation g = (x : Torus basis) at hx
    rw [QuotientAddGroup.mk_add, map_add,
      show A.linearTorus g (x : Torus basis) + A.linearTorus g (y : Torus basis) + A.translation g =
        (A.linearTorus g (x : Torus basis) + A.translation g) + A.linearTorus g (y : Torus basis) by abel,
      hx, linearTorus, mapTorus_coe, ← QuotientAddGroup.mk_add]
    rfl
  have hd : ((0 : ℝ) : UnitAddCircle) + ((0 : ℝ) : UnitAddCircle) = 0 := by simp
  obtain ⟨e⟩ := A.exists_rectangularAffineReflectionQuotientHomeomorph g hG c hc ha hb hLattice x 0 hd
    (fun y => by simpa only [zero_mul, map_zero, add_zero] using hShift y)
  have h : Quotient (involutionOrbitSetoid (circleReflectionWithShift ((0 : ℝ) : UnitAddCircle))
        (involutive_circleReflectionWithShift hd)) ≃ₜ
      Quotient (involutionOrbitSetoid (fun p : UnitAddCircle × UnitAddCircle => (p.1, -p.2))
        (fun p => Prod.ext rfl (neg_neg p.2))) := by
    apply Homeomorph.Quotient.congrRight
    intro p q
    change (p = q ∨ p = (((q.1 + ((0 : ℝ) : UnitAddCircle)), -q.2))) ↔ (p = q ∨ p = (q.1, -q.2))
    simp
  exact ⟨e.trans (h.trans circleReflectionQuotientHomeomorphAnnulus)⟩

end AffineTorusAction

end MinMax.FlatTorus
