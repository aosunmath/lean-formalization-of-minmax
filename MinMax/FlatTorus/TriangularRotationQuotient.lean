import MinMax.FlatTorus.DoubleTriangleSphere
import MinMax.FlatTorus.TriangularRotationLattice

/-!
# The sphere quotients of triangular flat tori

The third-turn disk models give the sphere quotient at order three.
An additional inversion induces a half-turn about the latitude axis.
-/

namespace MinMax.FlatTorus

open Function Metric Topology

private instance : Fact (0 < (1 : ℝ)) := ⟨one_pos⟩

/-- The period coordinate homeomorphism for a basis of the same lattice,
translated to the specified origin. -/
noncomputable def latticeCoordinateHomeomorphAt {b basis : LatticeBasis}
    (hb : lattice b = lattice basis) (x : Torus basis) :
    UnitAddCircle × UnitAddCircle ≃ₜ Torus basis :=
  let Q : Torus b ≃ₜ Torus basis := Homeomorph.Quotient.congrRight fun _ _ => by rw [hb]
  (latticeCoordinateHomeomorph b).trans (Q.trans (Homeomorph.addLeft x))

theorem latticeCoordinateHomeomorphAt_coe {b basis : LatticeBasis}
    (hb : lattice b = lattice basis) (x : Torus basis) (s t : ℝ) :
    latticeCoordinateHomeomorphAt hb x ((s : UnitAddCircle), (t : UnitAddCircle)) =
      x + ((s • b 0 + t • b 1 : Plane) : Torus basis) := by
  let Q : Torus b ≃ₜ Torus basis := Homeomorph.Quotient.congrRight fun _ _ => by rw [hb]
  have hQ (p : Plane) : Q (p : Torus b) = (p : Torus basis) := rfl
  change x + Q (latticeCoordinates b ((s : UnitAddCircle), (t : UnitAddCircle))) = _
  change x + Q (latticeLine b (latticeBasisVector b 0) (s : UnitAddCircle) +
    latticeLine b (latticeBasisVector b 1) (t : UnitAddCircle)) = _
  rw [latticeLine_coe, latticeLine_coe, ← QuotientAddGroup.mk_add, hQ]
  rfl

namespace AffineTorusAction

variable {G : Type*} [Group G] {basis : LatticeBasis} (A : AffineTorusAction G basis)

/-- In coordinates centered at a fixed point, an affine map acts linearly. -/
theorem smul_add_plane_of_fixed (g : G) (x : Torus basis)
    (hx : letI := A.torusMulAction; g • x = x) (p : Plane) :
    letI := A.torusMulAction
    g • (x + (p : Torus basis)) = x + ((A.linear g p : Plane) : Torus basis) := by
  let _ := A.torusMulAction
  have hx' : A.linearTorus g x + A.translation g = x := hx
  change A.linearTorus g (x + (p : Torus basis)) + A.translation g = _
  rw [map_add]
  calc
    _ = (A.linearTorus g x + A.translation g) + A.linearTorus g (p : Torus basis) := by abel
    _ = _ := by rw [hx']; rfl

/-- Period coordinates centered at a fixed point put the third turn in
triangular form and send any inversion fixing that point to negation. -/
theorem exists_thirdTurnTorusCoordinates (g : G) (x : Torus basis)
    (hx : letI := A.torusMulAction; g • x = x)
    (hDet : 0 < LinearMap.det (A.linear g).toLinearMap) (hOrder : orderOf (A.linear g) = 3) :
    letI := A.torusMulAction
    ∃ E : UnitAddCircle × UnitAddCircle ≃ₜ Torus basis,
      (∀ p, g • E p = E (thirdTurnCirclePair p)) ∧
      ∀ k : G, k • x = x → (∀ p : Plane, A.linear k p = -p) → ∀ p, k • E p = E (-p) := by
  let _ := A.torusMulAction
  obtain ⟨b, hb, h₀, h₁, -, -, -⟩ :=
    exists_triangularRotationLatticeBasis basis (A.linear g) (A.lattice_mem g) hDet hOrder
  let E := latticeCoordinateHomeomorphAt hb x
  have hE (s t : ℝ) : E ((s : UnitAddCircle), (t : UnitAddCircle)) =
      x + ((s • b 0 + t • b 1 : Plane) : Torus basis) :=
    latticeCoordinateHomeomorphAt_coe hb x s t
  refine ⟨E, ?_, ?_⟩
  · rintro ⟨a, b'⟩
    obtain ⟨s, rfl⟩ := QuotientAddGroup.mk_surjective a
    obtain ⟨t, rfl⟩ := QuotientAddGroup.mk_surjective b'
    change g • E ((s : UnitAddCircle), (t : UnitAddCircle)) =
      E (-(t : UnitAddCircle), (s : UnitAddCircle) - (t : UnitAddCircle))
    rw [hE, ← AddCircle.coe_neg, ← AddCircle.coe_sub, hE, A.smul_add_plane_of_fixed g x hx]
    have h : A.linear g (s • b 0 + t • b 1) = (-t) • b 0 + (s - t) • b 1 := by
      rw [map_add, map_smul, map_smul, h₀, h₁, smul_neg, smul_add, neg_smul, sub_smul]
      abel
    rw [h]
  · rintro k hk hInv ⟨a, b'⟩
    obtain ⟨s, rfl⟩ := QuotientAddGroup.mk_surjective a
    obtain ⟨t, rfl⟩ := QuotientAddGroup.mk_surjective b'
    change k • E ((s : UnitAddCircle), (t : UnitAddCircle)) = E (-(s : UnitAddCircle), -(t : UnitAddCircle))
    rw [hE, ← AddCircle.coe_neg, ← AddCircle.coe_neg, hE, A.smul_add_plane_of_fixed k x hk, hInv]
    rw [neg_smul, neg_smul, neg_add]

/-- Compare third-turn orbits in period and affine coordinates. -/
theorem thirdTurnRel_iff_smul (g : G) (E : UnitAddCircle × UnitAddCircle ≃ₜ Torus basis)
    (hE : letI := A.torusMulAction; ∀ p, g • E p = E (thirdTurnCirclePair p))
    (p q : UnitAddCircle × UnitAddCircle) :
    letI := A.torusMulAction
    PeriodThirdTurnRel p q ↔ ∃ k : G, (k = 1 ∨ k = g ∨ k = g ^ 2) ∧ k • E q = E p := by
  let _ := A.torusMulAction
  have h₂ : g ^ 2 • E q = E (thirdTurnCirclePair (thirdTurnCirclePair q)) := by
    rw [pow_two, mul_smul, hE, hE]
  constructor
  · rintro (rfl | rfl | rfl)
    · exact ⟨1, Or.inl rfl, one_smul _ _⟩
    · exact ⟨g, Or.inr (Or.inl rfl), hE q⟩
    · exact ⟨g ^ 2, Or.inr (Or.inr rfl), h₂⟩
  · rintro ⟨k, (rfl | rfl | rfl), hk⟩
    · exact Or.inl (E.injective (hk.symm.trans (one_smul _ _)))
    · exact Or.inr (Or.inl (E.injective (hk.symm.trans (hE q))))
    · exact Or.inr (Or.inr (E.injective (hk.symm.trans h₂)))

/-- An affine torus action generated by an order-three rotation has sphere quotient. -/
theorem threeElementRotationQuotient_topology (g : G) (hG : ∀ k : G, k = 1 ∨ k = g ∨ k = g ^ 2)
    (hDet : 0 < LinearMap.det (A.linear g).toLinearMap) (hOrder : orderOf (A.linear g) = 3) :
    letI := A.torusMulAction
    Nonempty (TorusOrbit G basis ≃ₜ sphere (0 : ThreeSpace) 1) := by
  let _ := A.torusMulAction
  have hL : A.linear g ≠ 1 := by
    intro h
    rw [h, orderOf_one] at hOrder
    norm_num at hOrder
  obtain ⟨x, hx⟩ := A.exists_fixedOrigin g hL hDet
  obtain ⟨E, hE, -⟩ := A.exists_thirdTurnTorusCoordinates g x hx hDet hOrder
  let F := thirdTurnCirclePairFold ∘ E.symm
  refine ⟨(quotientHomeomorphOfFibers (MulAction.orbitRel G (Torus basis)) F
    (thirdTurnCirclePairFold.continuous.comp E.symm.continuous)
    (thirdTurnCirclePairFold_surjective.comp E.symm.surjective) ?_).trans sphereLatitudeHomeomorph.symm⟩
  intro y z
  obtain ⟨p, rfl⟩ := E.surjective y
  obtain ⟨q, rfl⟩ := E.surjective z
  change thirdTurnCirclePairFold (E.symm (E p)) = thirdTurnCirclePairFold (E.symm (E q)) ↔ _
  rw [E.symm_apply_apply, E.symm_apply_apply, thirdTurnCirclePairFold_eq_iff, A.thirdTurnRel_iff_smul g E hE,
    MulAction.orbitRel_apply, MulAction.mem_orbit_iff]
  exact ⟨fun ⟨k, _, h⟩ => ⟨k, h⟩, fun ⟨k, h⟩ => ⟨k, hG k, h⟩⟩

end AffineTorusAction

end MinMax.FlatTorus
