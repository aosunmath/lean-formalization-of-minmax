import MinMax.FlatTorus.FlatOrbifoldAffineStraightening
import MinMax.FlatTorus.AffinePerimeterSymmetry

/-!
# Equivariant affine straightening by finite orbit averaging

An equivariant torus homeomorphism has a periodic discrepancy from the linear
extension of its lattice-period map.  Comparing equivariant plane lifts at
lattice translates shows that the linear extension intertwines the two linear
actions.  Averaging the discrepancy over a finite orbit then supplies the
translation part of an affine conjugacy.
-/

namespace MinMax.FlatTorus

open Function

variable {G H : Type*} [Group G] [Group H] {a b : LatticeBasis}

/-- A chosen plane representative of the translation part of an affine torus
action. -/
noncomputable def AffineTorusAction.translationLift
    (A : AffineTorusAction G a) (g : G) : Plane :=
  (QuotientAddGroup.mk_surjective (A.translation g)).choose

@[simp] theorem AffineTorusAction.translationLift_coe
    (A : AffineTorusAction G a) (g : G) :
    (A.translationLift g : Torus a) = A.translation g :=
  (QuotientAddGroup.mk_surjective (A.translation g)).choose_spec

/-- The affine plane map obtained from the chosen representative of the torus
translation part. -/
noncomputable def AffineTorusAction.planeLift
    (A : AffineTorusAction G a) (g : G) (x : Plane) : Plane :=
  A.linear g x + A.translationLift g

@[simp] theorem AffineTorusAction.planeLift_coe
    (A : AffineTorusAction G a) (g : G) (x : Plane) :
    (A.planeLift g x : Torus a) = A.smulHomeomorph g (x : Torus a) := by
  exact (A.smul_homeomorph_lift g (A.translationLift g)
    (A.translationLift_coe g) x).symm

private theorem continuous_eq_add_baseDifference
    {f q : Plane → Plane} (hf : Continuous f) (hq : Continuous q)
    (hproj : ∀ x, (f x : Torus b) = (q x : Torus b)) (x : Plane) :
    f x = q x + (f 0 - q 0) := by
  let q' : Plane → Plane := fun y => q y + (f 0 - q 0)
  have hproj' : (fun y : Plane => (f y : Torus b)) = fun y => (q' y : Torus b) := by
    funext y
    change (f y : Torus b) = (q y : Torus b) + ((f 0 - q 0 : Plane) : Torus b)
    rw [QuotientAddGroup.mk_sub, hproj 0, sub_self, add_zero, hproj y]
  have h := (torusProjection_isAddQuotientCoveringMap b).isCoveringMap.eq_of_comp_eq
    hf (hq.add continuous_const) hproj' 0 (by simp)
  exact congrFun h x

/-- Equivariance on the quotient lifts to an affine identity on the covering
planes, up to the constant difference fixed at the origin. -/
theorem torusHomeomorphLift_planeLift
    (A : AffineTorusAction G a) (B : AffineTorusAction H b)
    (γ : G ≃* H) (e : Torus a ≃ₜ Torus b)
    (he : ∀ g x, e (A.torusMulAction.smul g x) =
      B.torusMulAction.smul (γ g) (e x))
    (g : G) (x : Plane) :
    torusHomeomorphLift e (A.planeLift g x) =
      (B.linear (γ g)) (torusHomeomorphLift e x) + B.translationLift (γ g) +
        (torusHomeomorphLift e (A.planeLift g 0) -
          ((B.linear (γ g)) (torusHomeomorphLift e 0) + B.translationLift (γ g))) := by
  let f : Plane → Plane := fun y => torusHomeomorphLift e (A.planeLift g y)
  let q : Plane → Plane := fun y =>
    (B.linear (γ g)) (torusHomeomorphLift e y) + B.translationLift (γ g)
  change f x = q x + (f 0 - q 0)
  apply continuous_eq_add_baseDifference
  · exact (torusHomeomorphLift e).continuous.comp
      ((A.linear g).continuous.add continuous_const)
  · exact ((B.linear (γ g)).continuous.comp (torusHomeomorphLift e).continuous).add
      continuous_const
  · intro y
    calc
      (torusHomeomorphLift e (A.planeLift g y) : Torus b) =
          e (A.smulHomeomorph g (y : Torus a)) := by
            rw [torusHomeomorphLift_coe, A.planeLift_coe]
      _ = B.smulHomeomorph (γ g) (e (y : Torus a)) := he g (y : Torus a)
      _ = (((B.linear (γ g)) (torusHomeomorphLift e y) + B.translationLift (γ g) :
          Plane) : Torus b) := by
            rw [← torusHomeomorphLift_coe]
            exact B.smul_homeomorph_lift (γ g) (B.translationLift (γ g))
              (B.translationLift_coe (γ g)) (torusHomeomorphLift e y)

/-- The linear extension of the period map intertwines the linear parts of
equivariant affine torus actions. -/
theorem torusHomeomorphLinearEquiv_intertwines
    (A : AffineTorusAction G a) (B : AffineTorusAction H b)
    (γ : G ≃* H) (e : Torus a ≃ₜ Torus b)
    (he : ∀ g x, e (A.torusMulAction.smul g x) =
      B.torusMulAction.smul (γ g) (e x))
    (g : G) :
    (torusHomeomorphLinearEquiv e).toLinearMap * (A.linear g).toLinearMap =
      (B.linear (γ g)).toLinearMap * (torusHomeomorphLinearEquiv e).toLinearMap := by
  apply a.ext
  intro i
  let z : lattice a := latticeBasisVector a i
  let Az : lattice a := ⟨A.linear g (z : Plane), A.lattice_mem g z⟩
  have hLiftZ := torusHomeomorphLift_planeLift A B γ e he g (z : Plane)
  have hA : A.planeLift g (z : Plane) = A.planeLift g 0 + (Az : Plane) := by
    simp only [AffineTorusAction.planeLift, map_zero, zero_add, Az]
    abel
  rw [hA, torusHomeomorphLift_add_lattice] at hLiftZ
  have hFz := torusHomeomorphLift_add_lattice e 0 z
  simp only [zero_add] at hFz
  rw [hFz, map_add] at hLiftZ
  have hPeriod : (torusHomeomorphPeriodEquiv e Az : Plane) =
      B.linear (γ g) (torusHomeomorphPeriodEquiv e z : Plane) := by
    rw [torusHomeomorphPeriodEquiv_apply, torusHomeomorphPeriodEquiv_apply]
    simp only [map_sub] at hLiftZ ⊢
    abel_nf at hLiftZ ⊢
    exact add_left_cancel hLiftZ
  change torusHomeomorphLinearEquiv e (A.linear g (a i)) =
    B.linear (γ g) (torusHomeomorphLinearEquiv e (a i))
  change torusHomeomorphLinearEquiv e (Az : Plane) =
    B.linear (γ g) (torusHomeomorphLinearEquiv e (z : Plane))
  rw [torusHomeomorphLinearEquiv_apply_lattice,
    torusHomeomorphLinearEquiv_apply_lattice, hPeriod]

/-- The constant term in the affine transformation law for the periodic
discrepancy. -/
noncomputable def equivariantDiscrepancyDefect
    (A : AffineTorusAction G a) (B : AffineTorusAction H b)
    (γ : G ≃* H) (e : Torus a ≃ₜ Torus b) (g : G) : Plane :=
  torusHomeomorphDiscrepancy e (A.planeLift g 0) -
    B.linear (γ g) (torusHomeomorphDiscrepancy e 0)

/-- The periodic discrepancy transforms by the target linear action plus a
constant cocycle. -/
theorem torusHomeomorphDiscrepancy_planeLift
    (A : AffineTorusAction G a) (B : AffineTorusAction H b)
    (γ : G ≃* H) (e : Torus a ≃ₜ Torus b)
    (he : ∀ g x, e (A.torusMulAction.smul g x) =
      B.torusMulAction.smul (γ g) (e x))
    (g : G) (x : Plane) :
    torusHomeomorphDiscrepancy e (A.planeLift g x) =
      B.linear (γ g) (torusHomeomorphDiscrepancy e x) +
        equivariantDiscrepancyDefect A B γ e g := by
  have hLiftX := torusHomeomorphLift_planeLift A B γ e he g x
  have hLinear := congrArg (fun L : Plane →ₗ[ℝ] Plane => L x)
    (torusHomeomorphLinearEquiv_intertwines A B γ e he g)
  change torusHomeomorphLinearEquiv e (A.linear g x) =
    B.linear (γ g) (torusHomeomorphLinearEquiv e x) at hLinear
  change torusHomeomorphLift e (A.planeLift g x) -
      torusHomeomorphLinearEquiv e (A.planeLift g x) =
    B.linear (γ g)
        (torusHomeomorphLift e x - torusHomeomorphLinearEquiv e x) +
      (torusHomeomorphLift e (A.planeLift g 0) -
        torusHomeomorphLinearEquiv e (A.planeLift g 0) -
        B.linear (γ g)
          (torusHomeomorphLift e 0 - torusHomeomorphLinearEquiv e 0))
  rw [hLiftX]
  simp only [AffineTorusAction.planeLift, map_add, map_sub, map_zero, zero_add]
  rw [hLinear]
  abel

/-- Periodicity makes the discrepancy depend only on the projected torus
point. -/
theorem torusHomeomorphDiscrepancy_eq_of_coe_eq
    (e : Torus a ≃ₜ Torus b) {x y : Plane}
    (hxy : (x : Torus a) = (y : Torus a)) :
    torusHomeomorphDiscrepancy e x = torusHomeomorphDiscrepancy e y := by
  have hmem : x - y ∈ lattice a := by
    apply (QuotientAddGroup.eq_zero_iff (N := (lattice a).toAddSubgroup) (x - y)).mp
    rw [QuotientAddGroup.mk_sub, hxy, sub_self]
  let z : lattice a := ⟨x - y, hmem⟩
  have hx : x = y + (z : Plane) := by
    simp only [z]
    abel
  rw [hx, torusHomeomorphDiscrepancy_add_lattice]

/-- Chosen affine plane lifts compose modulo a source lattice vector, which is
invisible to the periodic discrepancy. -/
theorem torusHomeomorphDiscrepancy_planeLift_mul
    (e : Torus a ≃ₜ Torus b) (A : AffineTorusAction G a)
    (g k : G) (x : Plane) :
    torusHomeomorphDiscrepancy e (A.planeLift g (A.planeLift k x)) =
      torusHomeomorphDiscrepancy e (A.planeLift (g * k) x) := by
  apply torusHomeomorphDiscrepancy_eq_of_coe_eq
  rw [A.planeLift_coe, A.planeLift_coe, A.planeLift_coe]
  change A.torusMulAction.smul g (A.torusMulAction.smul k (x : Torus a)) =
    A.torusMulAction.smul (g * k) (x : Torus a)
  exact (A.torusMulAction.mul_smul g k (x : Torus a)).symm

variable [Fintype G]

/-- The average of the periodic discrepancy over the chosen plane lifts of a
finite source orbit. -/
noncomputable def equivariantDiscrepancyAverage
    (A : AffineTorusAction G a) (e : Torus a ≃ₜ Torus b) : Plane :=
  (Fintype.card G : ℝ)⁻¹ •
    ∑ k : G, torusHomeomorphDiscrepancy e (A.planeLift k 0)

/-- The orbit average is a fixed point for the affine discrepancy cocycle. -/
theorem linear_average_add_equivariantDiscrepancyDefect
    (A : AffineTorusAction G a) (B : AffineTorusAction H b)
    (γ : G ≃* H) (e : Torus a ≃ₜ Torus b)
    (he : ∀ g x, e (A.torusMulAction.smul g x) =
      B.torusMulAction.smul (γ g) (e x))
    (g : G) :
    B.linear (γ g) (equivariantDiscrepancyAverage A e) +
        equivariantDiscrepancyDefect A B γ e g =
      equivariantDiscrepancyAverage A e := by
  classical
  let S : Plane := ∑ k : G, torusHomeomorphDiscrepancy e (A.planeLift k 0)
  let c : Plane := equivariantDiscrepancyDefect A B γ e g
  have hSum : B.linear (γ g) S + (Fintype.card G : ℝ) • c = S := by
    have h := calc
      (∑ k : G, ((B.linear (γ g))
          (torusHomeomorphDiscrepancy e (A.planeLift k 0)) + c)) =
          ∑ k : G, torusHomeomorphDiscrepancy e
            (A.planeLift g (A.planeLift k 0)) := by
              unfold c
              apply Fintype.sum_congr
              intro k
              exact (torusHomeomorphDiscrepancy_planeLift A B γ e he g
                (A.planeLift k 0)).symm
      _ = ∑ k : G, torusHomeomorphDiscrepancy e (A.planeLift (g * k) 0) := by
        apply Fintype.sum_congr
        intro k
        exact torusHomeomorphDiscrepancy_planeLift_mul e A g k 0
      _ = ∑ k : G, torusHomeomorphDiscrepancy e (A.planeLift k 0) :=
        Equiv.sum_comp (Equiv.mulLeft g)
          (fun k : G => torusHomeomorphDiscrepancy e (A.planeLift k 0))
    have hConst : (∑ _k : G, c) = (Fintype.card G : ℝ) • c := by
      rw [Finset.sum_const, Finset.card_univ,
        ← Nat.cast_smul_eq_nsmul (R := ℝ)]
    rw [Finset.sum_add_distrib, ← map_sum, hConst] at h
    simpa only [S, c] using h
  have hCard : (Fintype.card G : ℝ) ≠ 0 := by
    exact_mod_cast Fintype.card_ne_zero
  change B.linear (γ g) ((Fintype.card G : ℝ)⁻¹ • S) + c =
    (Fintype.card G : ℝ)⁻¹ • S
  rw [map_smul]
  calc
    (Fintype.card G : ℝ)⁻¹ • B.linear (γ g) S + c =
        (Fintype.card G : ℝ)⁻¹ •
          (B.linear (γ g) S + (Fintype.card G : ℝ) • c) := by
            rw [smul_add, smul_smul, inv_mul_cancel₀ hCard, one_smul]
    _ = (Fintype.card G : ℝ)⁻¹ • S := congrArg ((Fintype.card G : ℝ)⁻¹ • ·) hSum

variable [Finite G]

omit [Fintype G] in
/-- Finite source groups inherit the averaged fixed-point identity through the
canonical finite type structure. -/
theorem exists_equivariantDiscrepancyAverage_fixed
    (A : AffineTorusAction G a) (B : AffineTorusAction H b)
    (γ : G ≃* H) (e : Torus a ≃ₜ Torus b)
    (he : ∀ g x, e (A.torusMulAction.smul g x) =
      B.torusMulAction.smul (γ g) (e x)) :
    ∃ d : Plane, ∀ g : G,
      B.linear (γ g) d + equivariantDiscrepancyDefect A B γ e g = d := by
  let _ := Fintype.ofFinite G
  exact ⟨equivariantDiscrepancyAverage A e,
    linear_average_add_equivariantDiscrepancyDefect A B γ e he⟩

end MinMax.FlatTorus
