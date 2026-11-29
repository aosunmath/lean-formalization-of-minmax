import MinMax.FlatTorus.SixthTurnQuotient
import MinMax.FlatTorus.CyclicRotationStrata

/-!
# Underlying surfaces of orientation-preserving torus quotients

After quotienting the translation subgroup, the action is by a finite
cyclic point group. The trivial group gives a torus, and each of the
four nontrivial rotation orders gives a sphere.
-/

namespace MinMax.FlatTorus.AffineTorusAction

open Function Metric

variable {G : Type*} [Group G] [Finite G] {basis : LatticeBasis} (A : AffineTorusAction G basis)

/-- The underlying surface of an orientation-preserving finite torus
quotient is a torus for a trivial point group and a sphere otherwise. -/
theorem rotationPointGroup_surface {b : LatticeBasis}
    (hb : lattice b = translationPreimage basis A.translationSubgroup)
    (hDet : ∀ g, 0 < LinearMap.det (A.linear g).toLinearMap) :
    letI := A.torusMulAction
    (Nat.card A.linear.range = 1 ∧ Nonempty (TorusOrbit G basis ≃ₜ Torus b)) ∨
    (Nat.card A.linear.range ∈ ({2, 3, 4, 6} : Finset ℕ) ∧
      Nonempty (TorusOrbit G basis ≃ₜ sphere (0 : ThreeSpace) 1)) := by
  classical
  let _ := A.torusMulAction
  let B := A.pointGroupAction hb
  let _ := B.torusMulAction
  let _ : Finite A.linear.range := Finite.of_surjective _ A.linear.rangeRestrict_surjective
  have hPos (L : A.linear.range) : 0 < LinearMap.det L.val.toLinearMap := by
    obtain ⟨g, rfl⟩ := A.linear.rangeRestrict_surjective L
    exact hDet g
  let _ := isCyclic_of_finite_rotation_subgroup A.linear.range hPos
  let e := A.translationReducedOrbitHomeomorph hb
  have hSize := card_finite_lattice_rotation_subgroup b A.linear.range hPos B.lattice_mem
  change Nat.card A.linear.range ∈ ({1, 2, 3, 4, 6} : Finset ℕ) at hSize
  simp only [Finset.mem_insert, Finset.mem_singleton] at hSize
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := A.linear.range)
  have hCard : orderOf g = Nat.card A.linear.range := orderOf_eq_card_of_forall_mem_zpowers hg
  have hOrd : orderOf (B.linear g) = Nat.card A.linear.range :=
    (orderOf_injective B.linear Subtype.val_injective g).trans hCard
  have hPower (k : A.linear.range) :
      ∃ n : ℕ, n < Nat.card A.linear.range ∧ k = g ^ n := by
    obtain ⟨n, hn, he⟩ := Finset.mem_image.mp ((isOfFinOrder_of_finite g).mem_zpowers_iff_mem_range_orderOf.mp (hg k))
    exact ⟨n, by simpa only [Finset.mem_range, hCard] using hn, he.symm⟩
  rcases hSize with (h | h | h | h | h)
  · left
    refine ⟨h, ⟨e.trans (quotientHomeomorphOfFibers (MulAction.orbitRel A.linear.range (Torus b))
      id continuous_id surjective_id ?_)⟩⟩
    have hUnique := (Nat.card_eq_one_iff_unique.mp h).1
    intro p q
    rw [MulAction.orbitRel_apply, MulAction.mem_orbit_iff, id_eq, id_eq]
    constructor
    · rintro rfl
      exact ⟨1, one_smul _ _⟩
    · rintro ⟨k, hk⟩
      have hk' : k = 1 := hUnique.elim k 1
      simpa only [hk', one_smul] using hk.symm
  · right
    have hG (k : A.linear.range) : k = 1 ∨ k = g := by
      obtain ⟨n, hn, rfl⟩ := hPower k
      rw [h] at hn
      interval_cases n <;> simp
    have hg' : B.linear g ≠ 1 := by
      intro hx
      rw [hx, h, orderOf_one] at hOrd
      norm_num at hOrd
    obtain ⟨f⟩ := B.twoElementRotationQuotient_topology g hG hg' (hPos g)
    exact ⟨h.symm ▸ (by decide : 2 ∈ ({2, 3, 4, 6} : Finset ℕ)), ⟨e.trans f⟩⟩
  · right
    have hG (k : A.linear.range) : k = 1 ∨ k = g ∨ k = g ^ 2 := by
      obtain ⟨n, hn, rfl⟩ := hPower k
      rw [h] at hn
      interval_cases n <;> simp
    obtain ⟨f⟩ := B.threeElementRotationQuotient_topology g hG (hPos g) (hOrd.trans h)
    exact ⟨h.symm ▸ (by decide : 3 ∈ ({2, 3, 4, 6} : Finset ℕ)), ⟨e.trans f⟩⟩
  · right
    have hG (k : A.linear.range) : k = 1 ∨ k = g ∨ k = g ^ 2 ∨ k = g ^ 3 := by
      obtain ⟨n, hn, rfl⟩ := hPower k
      rw [h] at hn
      interval_cases n <;> simp
    obtain ⟨f⟩ := B.fourElementRotationQuotient_topology g hG (hPos g) (hOrd.trans h)
    exact ⟨h.symm ▸ (by decide : 4 ∈ ({2, 3, 4, 6} : Finset ℕ)), ⟨e.trans f⟩⟩
  · right
    obtain ⟨f⟩ := B.sixElementRotationQuotient_topology g (hCard.trans h) hg (hPos g) (hOrd.trans h)
    exact ⟨h.symm ▸ (by decide : 6 ∈ ({2, 3, 4, 6} : Finset ℕ)), ⟨e.trans f⟩⟩

end MinMax.FlatTorus.AffineTorusAction
