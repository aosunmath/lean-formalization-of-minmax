import MinMax.FlatTorus.TranslationQuotient
import Mathlib.Algebra.Module.ZLattice.Covolume

/-!
# Fixed-point counts on a flat torus

For an invertible linear map that preserves a lattice, its torus kernel
is the quotient of the lattice by its image. The index is computed by the
covolume ratio, hence by the absolute real determinant.
-/

namespace MinMax.FlatTorus

open Function MeasureTheory Set

private instance (basis : LatticeBasis) : DiscreteTopology (lattice basis) :=
  inferInstanceAs (DiscreteTopology (Submodule.span ℤ (Set.range basis)))

private instance (basis : LatticeBasis) : IsZLattice ℝ (lattice basis) :=
  inferInstanceAs (IsZLattice ℝ (Submodule.span ℤ (Set.range basis)))

private theorem mem_lattice_map_iff (basis : LatticeBasis) (D : Plane ≃ₗ[ℝ] Plane) (z : Plane) :
    z ∈ lattice (basis.map D) ↔ D.symm z ∈ lattice basis := by
  have hmap : (lattice basis).map (D.restrictScalars ℤ : Plane →ₗ[ℤ] Plane) = lattice (basis.map D) :=
    ZSpan.map basis D
  rw [← hmap]
  constructor
  · rintro ⟨x, hx, hEq⟩
    have hEq' : D x = z := hEq
    rw [← hEq', D.symm_apply_apply]
    exact hx
  · intro hz
    exact ⟨D.symm z, hz, D.apply_symm_apply z⟩

private theorem natCard_ker_mapTorus_eq_relIndex (basis : LatticeBasis) (D : Plane ≃ₗ[ℝ] Plane)
    (hD : ∀ z : lattice basis, D (z : Plane) ∈ lattice basis) :
    Nat.card (mapTorus basis D.toLinearMap hD).ker =
      (lattice (basis.map D)).toAddSubgroup.relIndex (lattice basis).toAddSubgroup := by
  let K := (mapTorus basis D.toLinearMap hD).ker
  let ψ : lattice basis →+ K :=
    { toFun := fun z => ⟨(D.symm (z : Plane) : Torus basis), by
        change mapTorus basis D.toLinearMap hD (D.symm (z : Plane) : Torus basis) = 0
        rw [mapTorus_coe, LinearEquiv.coe_coe, D.apply_symm_apply]
        exact (QuotientAddGroup.eq_zero_iff _).mpr z.property⟩
      map_zero' := by
        apply Subtype.ext
        change (D.symm (0 : Plane) : Torus basis) = 0
        rw [map_zero, QuotientAddGroup.mk_zero]
      map_add' z w := by
        apply Subtype.ext
        change (D.symm ((z : Plane) + w) : Torus basis) =
          (D.symm (z : Plane) : Torus basis) + (D.symm (w : Plane) : Torus basis)
        rw [map_add, QuotientAddGroup.mk_add] }
  have hSurj : Surjective ψ := by
    intro x
    obtain ⟨u, hu⟩ : ∃ u : Plane, (u : Torus basis) = x.val := QuotientAddGroup.mk_surjective x.val
    have hmem : D u ∈ lattice basis := by
      have hx : mapTorus basis D.toLinearMap hD x.val = 0 := x.property
      rw [← hu, mapTorus_coe, LinearEquiv.coe_coe] at hx
      exact (QuotientAddGroup.eq_zero_iff _).mp hx
    refine ⟨⟨D u, hmem⟩, Subtype.ext ?_⟩
    change (D.symm (D u) : Torus basis) = x.val
    rwa [D.symm_apply_apply]
  have hKer : ψ.ker = (lattice (basis.map D)).toAddSubgroup.addSubgroupOf (lattice basis).toAddSubgroup := by
    ext z
    change ψ z = 0 ↔ (z : Plane) ∈ lattice (basis.map D)
    rw [mem_lattice_map_iff]
    exact ⟨fun h => (QuotientAddGroup.eq_zero_iff _).mp (congrArg Subtype.val h),
      fun h => Subtype.ext ((QuotientAddGroup.eq_zero_iff _).mpr h)⟩
  have hc := (Nat.card_congr (QuotientAddGroup.quotientKerEquivOfSurjective ψ hSurj).toEquiv).symm
  rw [hKer] at hc
  exact hc

private theorem covolume_lattice_map (basis : LatticeBasis) (D : Plane ≃ₗ[ℝ] Plane) :
    ZLattice.covolume (lattice (basis.map D)) = |LinearMap.det D.toLinearMap| * ZLattice.covolume (lattice basis) := by
  have h₁ := ZLattice.covolume_eq_det_mul_measureReal (lattice (basis.map D)) volume
    ((basis.map D).restrictScalars ℤ) basis
  have h₂ := ZLattice.covolume_eq_det_mul_measureReal (lattice basis) volume (basis.restrictScalars ℤ) basis
  have hmap : ((↑) : lattice (basis.map D) → Plane) ∘ (basis.map D).restrictScalars ℤ =
      D.toLinearMap ∘ basis := by
    funext i
    exact (basis.map D).restrictScalars_apply ℤ i
  have hbase : ((↑) : lattice basis → Plane) ∘ basis.restrictScalars ℤ = basis :=
    funext (basis.restrictScalars_apply ℤ)
  let V := volume.real (ZSpan.fundamentalDomain basis)
  have h₁' := h₁.trans (congrArg (fun v : Fin 2 → Plane => |basis.det v| * V) hmap)
  have h₂' := h₂.trans (congrArg (fun v : Fin 2 → Plane => |basis.det v| * V) hbase)
  rw [Module.Basis.det_comp, Module.Basis.det_self, mul_one] at h₁'
  rw [Module.Basis.det_self, abs_one, one_mul] at h₂'
  rw [h₁', h₂']

/-- The size of the kernel of an invertible lattice-preserving linear map
on the flat torus is the absolute value of its real determinant. -/
theorem natCard_ker_mapTorus_eq_det (basis : LatticeBasis) (D : Plane ≃ₗ[ℝ] Plane)
    (hD : ∀ z : lattice basis, D (z : Plane) ∈ lattice basis) :
    (Nat.card (mapTorus basis D.toLinearMap hD).ker : ℝ) = |LinearMap.det D.toLinearMap| := by
  have hsub : lattice (basis.map D) ≤ lattice basis := by
    intro z hz
    have hDz := (mem_lattice_map_iff basis D z).mp hz
    exact D.apply_symm_apply z ▸ hD ⟨D.symm z, hDz⟩
  rw [natCard_ker_mapTorus_eq_relIndex basis D hD,
    ← ZLattice.covolume_div_covolume_eq_relIndex' _ _ hsub,
    covolume_lattice_map basis D,
    mul_div_cancel_right₀ _ (ZLattice.covolume_ne_zero (lattice basis) volume)]

/-- Every fiber of an invertible lattice-preserving linear map on the torus
is a translate of its finite kernel. -/
theorem natCard_fiber_mapTorus_eq_det (basis : LatticeBasis) (D : Plane ≃ₗ[ℝ] Plane)
    (hD : ∀ z : lattice basis, D (z : Plane) ∈ lattice basis) (t : Torus basis) :
    (Nat.card {x : Torus basis | mapTorus basis D.toLinearMap hD x = t} : ℝ) =
      |LinearMap.det D.toLinearMap| := by
  let F := mapTorus basis D.toLinearMap hD
  obtain ⟨y, hy⟩ : ∃ y : Plane, (y : Torus basis) = t := QuotientAddGroup.mk_surjective t
  let x₀ : Torus basis := D.symm y
  have hx₀ : F x₀ = t := by
    change (D (D.symm y) : Torus basis) = t
    rwa [D.apply_symm_apply]
  let e : {x : Torus basis | F x = t} ≃ F.ker :=
    { toFun := fun x => ⟨x.val - x₀, by
        change F (x.val - x₀) = 0
        rw [map_sub, x.property, hx₀, sub_self]⟩
      invFun := fun x => ⟨x.val + x₀, by
        have hx : F x.val = 0 := x.property
        change F (x.val + x₀) = t
        rw [map_add, hx, hx₀, zero_add]⟩
      left_inv := fun x => Subtype.ext (sub_add_cancel x.val x₀)
      right_inv := fun x => Subtype.ext (add_sub_cancel_right x.val x₀) }
  change (Nat.card {x : Torus basis | F x = t} : ℝ) = _
  rw [Nat.card_congr e]
  exact natCard_ker_mapTorus_eq_det basis D hD

private theorem det_id_sub_eq (L : Plane →ₗ[ℝ] Plane) :
    LinearMap.det (LinearMap.id - L) = 1 - LinearMap.trace ℝ Plane L + LinearMap.det L := by
  let b := (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis
  rw [← LinearMap.det_toMatrix b (LinearMap.id - L), ← LinearMap.det_toMatrix b L,
    LinearMap.trace_eq_matrix_trace ℝ b, map_sub, LinearMap.toMatrix_id]
  let M := LinearMap.toMatrix b b L
  change Matrix.det (1 - M) = 1 - Matrix.trace M + Matrix.det M
  simp [Matrix.det_fin_two, Matrix.trace, Fin.sum_univ_two, Matrix.sub_apply]
  ring

namespace AffineTorusAction

variable {G : Type*} [Group G] {basis : LatticeBasis} (A : AffineTorusAction G basis)

/-- The number of fixed points of an affine rotation with nontrivial
linear part depends only on the determinant of its linear displacement. -/
theorem natCard_fixed_eq_det (g : G) (hL : A.linear g ≠ 1)
    (hpos : 0 < LinearMap.det (A.linear g).toLinearMap) :
    letI := A.torusMulAction
    (Nat.card {x : Torus basis | g • x = x} : ℝ) = |LinearMap.det (LinearMap.id - (A.linear g).toLinearMap)| := by
  let _ := A.torusMulAction
  let F : Plane →ₗ[ℝ] Plane := LinearMap.id - (A.linear g).toLinearMap
  let D := LinearEquiv.ofInjectiveEndo F (injective_id_sub_of_isometry_det_pos (A.linear g) hL hpos)
  have hD (z : lattice basis) : D (z : Plane) ∈ lattice basis :=
    (lattice basis).sub_mem z.property (A.lattice_mem g z)
  have hT (x : Torus basis) : mapTorus basis D.toLinearMap hD x = x - A.linearTorus g x := by
    obtain ⟨y, rfl⟩ : ∃ y : Plane, (y : Torus basis) = x := QuotientAddGroup.mk_surjective x
    change ((y - A.linear g y : Plane) : Torus basis) =
      (y : Torus basis) - (A.linear g y : Torus basis)
    rw [QuotientAddGroup.mk_sub]
  have hSet : {x : Torus basis | g • x = x} = {x : Torus basis | mapTorus basis D.toLinearMap hD x = A.translation g} := by
    ext x
    change A.linearTorus g x + A.translation g = x ↔ mapTorus basis D.toLinearMap hD x = A.translation g
    rw [hT]
    constructor
    · intro hx
      exact sub_eq_iff_eq_add.mpr (by simpa [add_comm] using hx.symm)
    · intro hx
      simpa [add_comm] using (sub_eq_iff_eq_add.mp hx).symm
  rw [hSet]
  exact natCard_fiber_mapTorus_eq_det basis D hD (A.translation g)

/-- The nontrivial rotations of orders 2, 3, 4 and 6 have respectively
4, 3, 2 and 1 fixed points on the torus, for any translation part. -/
theorem order_natCard_fixed_of_rotation (g : G) (hL : A.linear g ≠ 1)
    (hpos : 0 < LinearMap.det (A.linear g).toLinearMap) :
    letI := A.torusMulAction
    (orderOf (A.linear g), Nat.card {x : Torus basis | g • x = x}) ∈
      ({(2, 4), (3, 3), (4, 2), (6, 1)} : Finset (ℕ × ℕ)) := by
  let _ := A.torusMulAction
  let n := Nat.card {x : Torus basis | g • x = x}
  have hdet : LinearMap.det (A.linear g).toLinearMap = 1 := by
    rcases det_isometry_eq_one_or_neg_one (A.linear g) with h | h
    · exact h
    · linarith
  obtain ⟨k, hk, hpair⟩ := crystallographic_rotation_order_trace basis (A.linear g) (A.lattice_mem g) hpos
  have hcard : (n : ℝ) = |2 - (k : ℝ)| := by
    change (Nat.card {x : Torus basis | g • x = x} : ℝ) = _
    rw [A.natCard_fixed_eq_det g hL hpos, det_id_sub_eq, hdet, ← hk]
    congr 1
    ring
  change (orderOf (A.linear g), n) ∈ _
  simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hpair ⊢
  rcases hpair with h | h | h | h | h
  · exact (hL (orderOf_eq_one_iff.mp h.1)).elim
  · rw [h.2] at hcard
    norm_num at hcard
    exact Or.inl ⟨h.1, by exact_mod_cast hcard⟩
  · rw [h.2] at hcard
    norm_num at hcard
    exact Or.inr (Or.inl ⟨h.1, by exact_mod_cast hcard⟩)
  · rw [h.2] at hcard
    norm_num at hcard
    exact Or.inr (Or.inr (Or.inl ⟨h.1, by exact_mod_cast hcard⟩))
  · rw [h.2] at hcard
    norm_num at hcard
    exact Or.inr (Or.inr (Or.inr ⟨h.1, by exact_mod_cast hcard⟩))

/-- In a finite cyclic rotation action, the points whose stabilizer order
is divisible by `d` are precisely the fixed points of an element of order `d`. -/
theorem natCard_stabilizer_divisible [Finite G] [IsCyclic G]
    (hlinear : Injective A.linear) (hpos : ∀ g, 0 < LinearMap.det (A.linear g).toLinearMap)
    {d : ℕ} (hd : 1 < d) (hdvd : d ∣ Nat.card G) :
    letI := A.torusMulAction
    (d, Nat.card {x : Torus basis | d ∣ Nat.card (MulAction.stabilizer G x)}) ∈
      ({(2, 4), (3, 3), (4, 2), (6, 1)} : Finset (ℕ × ℕ)) := by
  let _ := A.torusMulAction
  obtain ⟨g, hgen⟩ := IsCyclic.exists_generator (α := G)
  obtain ⟨m, hm⟩ := hdvd
  have hm₀ : 0 < m := by
    cases m with
    | zero => simpa using (Nat.card_pos (α := G)).ne' (by simpa using hm)
    | succ m => exact Nat.succ_pos _
  let h := g ^ m
  have hOrder : orderOf h = d := by
    unfold h
    rw [orderOf_pow, orderOf_eq_card_of_forall_mem_zpowers hgen, hm,
      Nat.gcd_eq_right (dvd_mul_left m d), Nat.mul_div_cancel _ hm₀]
  have hLinearOrder : orderOf (A.linear h) = d := (orderOf_injective A.linear hlinear h).trans hOrder
  have hNontrivial : A.linear h ≠ 1 := by
    intro he
    rw [he, orderOf_one] at hLinearOrder
    omega
  have heq : {x : Torus basis | d ∣ Nat.card (MulAction.stabilizer G x)} = {x : Torus basis | h • x = x} := by
    ext x
    change d ∣ Nat.card (MulAction.stabilizer G x) ↔ h • x = x
    rw [← hOrder, ← Nat.card_zpowers,
      ← IsCyclic.subgroup_le_iff_card_dvd, Subgroup.zpowers_le]
    rfl
  rw [heq, ← hLinearOrder]
  exact A.order_natCard_fixed_of_rotation h hNontrivial (hpos h)

end AffineTorusAction

end MinMax.FlatTorus
