import MinMax.FlatTorus.FlatOrbifoldConjugacy
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Topology.Homotopy.Lifting

/-!
# Lifts of torus homeomorphisms and their period isomorphisms

This module begins the affine straightening of an equivariant homeomorphism
between flat tori.  The first step is independent of equivariance: a torus
homeomorphism lifts continuously to the covering planes, and the displacement
of that lift along lattice vectors is an additive equivalence of lattices.
-/

namespace MinMax.FlatTorus

open Function

variable {a b : LatticeBasis}

private def torusHomeomorphProjection (e : Torus a ≃ₜ Torus b) : C(Plane, Torus b) :=
  ⟨fun x => e (x : Torus a), e.continuous.comp QuotientAddGroup.continuous_mk⟩

private def torusHomeomorphInverseProjection (e : Torus a ≃ₜ Torus b) : C(Plane, Torus a) :=
  ⟨fun y => e.symm (y : Torus b), e.symm.continuous.comp QuotientAddGroup.continuous_mk⟩

/-- A chosen plane representative of the image of the torus origin. -/
noncomputable def torusHomeomorphLiftBasepoint (e : Torus a ≃ₜ Torus b) : Plane :=
  (QuotientAddGroup.mk_surjective (e 0)).choose

@[simp] theorem torusHomeomorphLiftBasepoint_coe (e : Torus a ≃ₜ Torus b) :
    (torusHomeomorphLiftBasepoint e : Torus b) = e 0 :=
  (QuotientAddGroup.mk_surjective (e 0)).choose_spec

private theorem torusHomeomorphLiftExistsUnique (e : Torus a ≃ₜ Torus b) :
    ∃! F : C(Plane, Plane),
      F 0 = torusHomeomorphLiftBasepoint e ∧
        (fun x : Plane => (x : Torus b)) ∘ F = torusHomeomorphProjection e :=
  (torusProjection_isAddQuotientCoveringMap b).isCoveringMap.existsUnique_continuousMap_lifts
    (torusHomeomorphProjection e) 0 (torusHomeomorphLiftBasepoint e)
    (by simp [torusHomeomorphProjection])

/-- The continuous lift of a torus homeomorphism whose value at the plane
origin is the chosen representative of the image of the torus origin. -/
noncomputable def torusHomeomorphLift (e : Torus a ≃ₜ Torus b) : C(Plane, Plane) :=
  (torusHomeomorphLiftExistsUnique e).choose

theorem continuous_torusHomeomorphLift (e : Torus a ≃ₜ Torus b) :
    Continuous (torusHomeomorphLift e) :=
  (torusHomeomorphLift e).continuous

@[simp] theorem torusHomeomorphLift_zero (e : Torus a ≃ₜ Torus b) :
    torusHomeomorphLift e 0 = torusHomeomorphLiftBasepoint e :=
  (torusHomeomorphLiftExistsUnique e).choose_spec.1.1

theorem torusHomeomorphLift_lifts (e : Torus a ≃ₜ Torus b) :
    (fun x : Plane => (torusHomeomorphLift e x : Torus b)) =
      fun x : Plane => e (x : Torus a) := by
  funext x
  exact congrFun (torusHomeomorphLiftExistsUnique e).choose_spec.1.2 x

@[simp] theorem torusHomeomorphLift_coe (e : Torus a ≃ₜ Torus b) (x : Plane) :
    (torusHomeomorphLift e x : Torus b) = e (x : Torus a) :=
  congrFun (torusHomeomorphLift_lifts e) x

private theorem torusHomeomorphInverseLiftExistsUnique
    (e : Torus a ≃ₜ Torus b) :
    ∃! F : C(Plane, Plane),
      F (torusHomeomorphLiftBasepoint e) = 0 ∧
        (fun x : Plane => (x : Torus a)) ∘ F = torusHomeomorphInverseProjection e :=
  (torusProjection_isAddQuotientCoveringMap a).isCoveringMap.existsUnique_continuousMap_lifts
    (torusHomeomorphInverseProjection e) (torusHomeomorphLiftBasepoint e) 0
    (by simp [torusHomeomorphInverseProjection])

/-- The inverse plane lift, normalized to carry the chosen lift of `e 0` back
to the plane origin. -/
noncomputable def torusHomeomorphInverseLift (e : Torus a ≃ₜ Torus b) : C(Plane, Plane) :=
  (torusHomeomorphInverseLiftExistsUnique e).choose

theorem continuous_torusHomeomorphInverseLift (e : Torus a ≃ₜ Torus b) :
    Continuous (torusHomeomorphInverseLift e) :=
  (torusHomeomorphInverseLift e).continuous

@[simp] theorem torusHomeomorphInverseLift_basepoint (e : Torus a ≃ₜ Torus b) :
    torusHomeomorphInverseLift e (torusHomeomorphLiftBasepoint e) = 0 :=
  (torusHomeomorphInverseLiftExistsUnique e).choose_spec.1.1

@[simp] theorem torusHomeomorphInverseLift_coe (e : Torus a ≃ₜ Torus b) (y : Plane) :
    (torusHomeomorphInverseLift e y : Torus a) = e.symm (y : Torus b) :=
  congrFun (torusHomeomorphInverseLiftExistsUnique e).choose_spec.1.2 y

/-- The normalized inverse lift is a left inverse of the chosen lift. -/
theorem torusHomeomorphInverseLift_comp_lift (e : Torus a ≃ₜ Torus b) (x : Plane) :
    torusHomeomorphInverseLift e (torusHomeomorphLift e x) = x := by
  have h := (torusProjection_isAddQuotientCoveringMap a).isCoveringMap.eq_of_comp_eq
    ((torusHomeomorphInverseLift e).continuous.comp (torusHomeomorphLift e).continuous)
    continuous_id' (by
      funext y
      simp only [Function.comp_apply, torusHomeomorphInverseLift_coe,
        torusHomeomorphLift_coe, Homeomorph.symm_apply_apply])
    0 (by simp)
  exact congrFun h x

/-- The normalized inverse lift is a right inverse of the chosen lift. -/
theorem torusHomeomorphLift_comp_inverseLift (e : Torus a ≃ₜ Torus b) (y : Plane) :
    torusHomeomorphLift e (torusHomeomorphInverseLift e y) = y := by
  have h := (torusProjection_isAddQuotientCoveringMap b).isCoveringMap.eq_of_comp_eq
    ((torusHomeomorphLift e).continuous.comp (torusHomeomorphInverseLift e).continuous)
    continuous_id' (by
      funext x
      simp only [Function.comp_apply, torusHomeomorphLift_coe,
        torusHomeomorphInverseLift_coe, Homeomorph.apply_symm_apply])
    (torusHomeomorphLiftBasepoint e) (by simp)
  exact congrFun h y

/-- Translating the source lift by a lattice vector translates the target
lift by the corresponding displacement at the origin. -/
theorem torusHomeomorphLift_add_lattice (e : Torus a ≃ₜ Torus b)
    (x : Plane) (z : lattice a) :
    torusHomeomorphLift e (x + z) =
      torusHomeomorphLift e x +
        (torusHomeomorphLift e z - torusHomeomorphLift e 0) := by
  let F := torusHomeomorphLift e
  have hz : ((z : Plane) : Torus a) = 0 :=
    (QuotientAddGroup.eq_zero_iff (N := (lattice a).toAddSubgroup) (z : Plane)).mpr z.property
  have h := (torusProjection_isAddQuotientCoveringMap b).isCoveringMap.eq_of_comp_eq
    (F.continuous.comp (continuous_id.add continuous_const))
    (F.continuous.add continuous_const)
    (by
      funext y
      change (F (y + z) : Torus b) =
        ((F y + (F z - F 0) : Plane) : Torus b)
      rw [torusHomeomorphLift_coe, QuotientAddGroup.mk_add, hz, add_zero,
        QuotientAddGroup.mk_add, QuotientAddGroup.mk_sub]
      have hF0 : (F 0 : Torus b) = e 0 := by simp [F]
      have hFz : (F z : Torus b) = e 0 := by
        change (torusHomeomorphLift e z : Torus b) = e 0
        rw [torusHomeomorphLift_coe, hz]
      have hFy : (F y : Torus b) = e (y : Torus a) := by simp [F]
      rw [hFz, hF0, sub_self, add_zero, hFy])
    0 (by simp [F])
  exact congrFun h x

/-- The displacement of the plane lift along a source lattice vector, regarded
as a vector in the target lattice. -/
noncomputable def torusHomeomorphPeriod (e : Torus a ≃ₜ Torus b)
    (z : lattice a) : lattice b :=
  ⟨torusHomeomorphLift e z - torusHomeomorphLift e 0, by
    apply (QuotientAddGroup.eq_zero_iff (N := (lattice b).toAddSubgroup) _).mp
    rw [QuotientAddGroup.mk_sub, torusHomeomorphLift_coe, torusHomeomorphLift_coe]
    have hz : ((z : Plane) : Torus a) = 0 :=
      (QuotientAddGroup.eq_zero_iff (N := (lattice a).toAddSubgroup) (z : Plane)).mpr z.property
    rw [hz, show (((0 : Plane) : Torus a)) = 0 from rfl, sub_self]⟩

/-- The period displacement is additive on the lattice. -/
noncomputable def torusHomeomorphPeriodHom (e : Torus a ≃ₜ Torus b) :
    lattice a →+ lattice b where
  toFun := torusHomeomorphPeriod e
  map_zero' := by
    apply Subtype.ext
    exact sub_self _
  map_add' z w := by
    apply Subtype.ext
    change torusHomeomorphLift e ((z + w : lattice a) : Plane) - torusHomeomorphLift e 0 =
      (torusHomeomorphLift e z - torusHomeomorphLift e 0) +
        (torusHomeomorphLift e w - torusHomeomorphLift e 0)
    rw [show ((z + w : lattice a) : Plane) = (z : Plane) + w from rfl,
      torusHomeomorphLift_add_lattice]
    abel

theorem torusHomeomorphPeriodHom_bijective (e : Torus a ≃ₜ Torus b) :
    Function.Bijective (torusHomeomorphPeriodHom e) := by
  constructor
  · intro z w hzw
    apply Subtype.ext
    have hp := congrArg Subtype.val hzw
    change torusHomeomorphLift e z - torusHomeomorphLift e 0 =
      torusHomeomorphLift e w - torusHomeomorphLift e 0 at hp
    have hF : torusHomeomorphLift e z = torusHomeomorphLift e w := sub_left_injective hp
    have hG := congrArg (torusHomeomorphInverseLift e) hF
    simpa only [torusHomeomorphInverseLift_comp_lift] using hG
  · intro w
    let y : Plane := torusHomeomorphLift e 0 + (w : Plane)
    let z₀ : Plane := torusHomeomorphInverseLift e y
    have hz₀ : z₀ ∈ lattice a := by
      apply (QuotientAddGroup.eq_zero_iff (N := (lattice a).toAddSubgroup) z₀).mp
      change (torusHomeomorphInverseLift e y : Torus a) = 0
      rw [torusHomeomorphInverseLift_coe]
      change e.symm ((torusHomeomorphLift e 0 + (w : Plane) : Plane) : Torus b) = 0
      rw [QuotientAddGroup.mk_add]
      have hw : ((w : Plane) : Torus b) = 0 :=
        (QuotientAddGroup.eq_zero_iff (N := (lattice b).toAddSubgroup) (w : Plane)).mpr w.property
      rw [hw, add_zero, torusHomeomorphLift_coe, Homeomorph.symm_apply_apply]
      rfl
    let z : lattice a := ⟨z₀, hz₀⟩
    refine ⟨z, Subtype.ext ?_⟩
    change torusHomeomorphLift e z₀ - torusHomeomorphLift e 0 = (w : Plane)
    rw [show torusHomeomorphLift e z₀ = y from torusHomeomorphLift_comp_inverseLift e y]
    simp only [y]
    abel

/-- A torus homeomorphism induces an additive equivalence between the two
period lattices through any normalized continuous plane lift. -/
noncomputable def torusHomeomorphPeriodEquiv (e : Torus a ≃ₜ Torus b) :
    lattice a ≃+ lattice b :=
  AddEquiv.ofBijective (torusHomeomorphPeriodHom e) (torusHomeomorphPeriodHom_bijective e)

@[simp] theorem torusHomeomorphPeriodEquiv_apply (e : Torus a ≃ₜ Torus b)
    (z : lattice a) :
    (torusHomeomorphPeriodEquiv e z : Plane) =
      torusHomeomorphLift e z - torusHomeomorphLift e 0 :=
  rfl

/-- The real-linear map obtained by prescribing the period equivalence on a
chosen lattice basis. -/
noncomputable def torusHomeomorphLinearMap (e : Torus a ≃ₜ Torus b) :
    Plane →ₗ[ℝ] Plane :=
  a.constr ℝ fun i => (torusHomeomorphPeriodEquiv e (latticeBasisVector a i) : Plane)

theorem torusHomeomorphLinearMap_apply_lattice (e : Torus a ≃ₜ Torus b)
    (z : lattice a) :
    torusHomeomorphLinearMap e (z : Plane) = (torusHomeomorphPeriodEquiv e z : Plane) := by
  let P := torusHomeomorphPeriodEquiv e
  let L := torusHomeomorphLinearMap e
  refine Submodule.span_induction (p := fun x hx => L x = (P ⟨x, hx⟩ : Plane)) ?_ ?_ ?_ ?_ z.property
  · intro x hx
    obtain ⟨i, rfl⟩ := hx
    change (a.constr ℝ (fun j => (P (latticeBasisVector a j) : Plane))) (a i) = _
    rw [Module.Basis.constr_basis]
    rfl
  · simp [L, P]
  · intro x y hx hy hLx hLy
    change L (x + y) = (P (⟨x, hx⟩ + ⟨y, hy⟩) : Plane)
    rw [map_add, map_add]
    exact congrArg₂ (.+.) hLx hLy
  · intro n x hx hLx
    change L (n • x) = (P (n • ⟨x, hx⟩) : Plane)
    rw [map_zsmul, map_zsmul]
    exact congrArg (n • .) hLx

private noncomputable def torusHomeomorphInverseLinearMap (e : Torus a ≃ₜ Torus b) :
    Plane →ₗ[ℝ] Plane :=
  b.constr ℝ fun i => ((torusHomeomorphPeriodEquiv e).symm (latticeBasisVector b i) : Plane)

private theorem torusHomeomorphInverseLinearMap_apply_lattice
    (e : Torus a ≃ₜ Torus b) (w : lattice b) :
    torusHomeomorphInverseLinearMap e (w : Plane) =
      ((torusHomeomorphPeriodEquiv e).symm w : Plane) := by
  let P := (torusHomeomorphPeriodEquiv e).symm
  let M := torusHomeomorphInverseLinearMap e
  refine Submodule.span_induction (p := fun y hy => M y = (P ⟨y, hy⟩ : Plane)) ?_ ?_ ?_ ?_ w.property
  · intro y hy
    obtain ⟨i, rfl⟩ := hy
    change (b.constr ℝ (fun j => (P (latticeBasisVector b j) : Plane))) (b i) = _
    rw [Module.Basis.constr_basis]
    rfl
  · rw [map_zero]
    exact (congrArg Subtype.val (map_zero P)).symm
  · intro x y hx hy hMx hMy
    change M (x + y) = (P (⟨x, hx⟩ + ⟨y, hy⟩) : Plane)
    rw [map_add, map_add]
    exact congrArg₂ (.+.) hMx hMy
  · intro n x hx hMx
    change M (n • x) = (P (n • ⟨x, hx⟩) : Plane)
    rw [map_zsmul, map_zsmul]
    exact congrArg (n • .) hMx

/-- The additive period equivalence extends to an invertible real-linear map
of the covering planes. -/
noncomputable def torusHomeomorphLinearEquiv (e : Torus a ≃ₜ Torus b) :
    Plane ≃ₗ[ℝ] Plane := by
  let L := torusHomeomorphLinearMap e
  let M := torusHomeomorphInverseLinearMap e
  apply LinearEquiv.ofLinearMap L M
  · apply b.ext
    intro i
    change L (M (b i)) = b i
    rw [show b i = (latticeBasisVector b i : Plane) from rfl,
      torusHomeomorphInverseLinearMap_apply_lattice,
      torusHomeomorphLinearMap_apply_lattice]
    simp only [AddEquiv.apply_symm_apply]
  · apply a.ext
    intro i
    change M (L (a i)) = a i
    rw [show a i = (latticeBasisVector a i : Plane) from rfl,
      torusHomeomorphLinearMap_apply_lattice,
      torusHomeomorphInverseLinearMap_apply_lattice]
    simp only [AddEquiv.symm_apply_apply]

@[simp] theorem torusHomeomorphLinearEquiv_apply_lattice (e : Torus a ≃ₜ Torus b)
    (z : lattice a) :
    torusHomeomorphLinearEquiv e (z : Plane) = (torusHomeomorphPeriodEquiv e z : Plane) := by
  change torusHomeomorphLinearMap e (z : Plane) = _
  exact torusHomeomorphLinearMap_apply_lattice e z

/-- The difference between the chosen plane lift and the real-linear extension
of its period equivalence. -/
noncomputable def torusHomeomorphDiscrepancy (e : Torus a ≃ₜ Torus b) :
    C(Plane, Plane) :=
  ⟨fun x => torusHomeomorphLift e x - torusHomeomorphLinearEquiv e x,
    (torusHomeomorphLift e).continuous.sub
      (torusHomeomorphLinearEquiv e).continuous_of_finiteDimensional⟩

/-- The nonlinear discrepancy of a lifted torus homeomorphism is periodic
under its source lattice. -/
theorem torusHomeomorphDiscrepancy_add_lattice (e : Torus a ≃ₜ Torus b)
    (x : Plane) (z : lattice a) :
    torusHomeomorphDiscrepancy e (x + z) = torusHomeomorphDiscrepancy e x := by
  change torusHomeomorphLift e (x + z) - torusHomeomorphLinearEquiv e (x + z) =
    torusHomeomorphLift e x - torusHomeomorphLinearEquiv e x
  rw [torusHomeomorphLift_add_lattice, map_add,
    torusHomeomorphLinearEquiv_apply_lattice, torusHomeomorphPeriodEquiv_apply]
  abel

end MinMax.FlatTorus
