import MinMax.FlatTorus.TorusFixedPoints
import Mathlib.GroupTheory.GroupAction.SubMulAction

/-!
# Stabilizer strata of cyclic rotation quotients

Subgroups of a cyclic rotation group are determined by their orders.
Subtracting fixed-point sets counts the points with each exact stabilizer.
-/

namespace MinMax.FlatTorus

open Function Set

/-- The invariant set of points with a specified stabilizer order. -/
noncomputable def stabilizerOrderStratum (G X : Type*) [Group G] [MulAction G X] (d : ℕ) :
    SubMulAction G X where
  carrier := {x | Nat.card (MulAction.stabilizer G x) = d}
  smul_mem' g {x} hx := by
    change Nat.card (MulAction.stabilizer G x) = d at hx
    change Nat.card (MulAction.stabilizer G (g • x)) = d
    exact (Nat.card_congr (MulAction.stabilizerEquivStabilizer (g := g) (a := x) rfl).toEquiv).symm.trans hx

/-- Multiplying the number of stratum orbits by the group order gives the
number of stratum points times the common stabilizer order. -/
theorem natCard_stabilizerOrderStratum_orbits_mul (G X : Type*) [Group G] [Finite G] [MulAction G X]
    (d : ℕ) :
    Nat.card (MulAction.orbitRel.Quotient G (stabilizerOrderStratum G X d)) * Nat.card G =
      Nat.card (stabilizerOrderStratum G X d) * d := by
  classical
  let E := stabilizerOrderStratum G X d
  let Ω := MulAction.orbitRel.Quotient G E
  let _ : Fintype G := Fintype.ofFinite G
  have hstab (x : E) : MulAction.stabilizer G x = MulAction.stabilizer G x.val := by
    ext g
    simp only [MulAction.mem_stabilizer_iff, ← Subtype.coe_inj]
    rfl
  have hcard (x : E) : Fintype.card (MulAction.stabilizer G x) = d := by
    rw [← Nat.card_eq_fintype_card, hstab x]
    exact x.property
  let e : (Σ x : E, MulAction.stabilizer G x) ≃ E × Fin d :=
    (Equiv.sigmaCongrRight fun x => Fintype.equivFinOfCardEq (hcard x)).trans (Equiv.sigmaEquivProd _ _)
  let e' : (Σ x : E, MulAction.stabilizer G x) ≃ Ω × G :=
    calc
      (Σ x : E, MulAction.stabilizer G x) ≃ {q : E × G | q.2 • q.1 = q.1} :=
        (Equiv.subtypeProdEquivSigmaSubtype _).symm
      _ ≃ {q : G × E | q.1 • q.2 = q.2} := (Equiv.prodComm E G).subtypeEquiv fun _ => Iff.rfl
      _ ≃ Σ g : G, MulAction.fixedBy E g :=
        Equiv.subtypeProdEquivSigmaSubtype (fun (g : G) (x : E) => g • x = x)
      _ ≃ Ω × G := MulAction.sigmaFixedByEquivOrbitsProdGroup G E
  have h := Nat.card_congr (e'.symm.trans e)
  simpa only [Nat.card_prod, Nat.card_fin] using h

private theorem order_eq_two_or_four_dvd (k : ℕ) (hk : k ∣ 4) (hd : 2 ∣ k) : k = 2 ∨ 4 ∣ k := by
  have hb := Nat.le_of_dvd (by decide : 0 < 4) hk
  interval_cases k <;> norm_num at *
private theorem order_eq_two_or_six_dvd (k : ℕ) (hk : k ∣ 6) (hd : 2 ∣ k) : k = 2 ∨ 6 ∣ k := by
  have hb := Nat.le_of_dvd (by decide : 0 < 6) hk
  interval_cases k <;> norm_num at *
private theorem order_eq_three_or_six_dvd (k : ℕ) (hk : k ∣ 6) (hd : 3 ∣ k) : k = 3 ∨ 6 ∣ k := by
  have hb := Nat.le_of_dvd (by decide : 0 < 6) hk
  interval_cases k <;> norm_num at *

namespace AffineTorusAction

variable {G : Type*} [Group G] [Finite G] [IsCyclic G] {basis : LatticeBasis} (A : AffineTorusAction G basis)

/-- The numbers of torus points with nontrivial exact stabilizers for the
cyclic rotation groups of orders 2, 3, 4 and 6. -/
theorem natCard_exact_rotationStabilizers
    (hlinear : Injective A.linear) (hpos : ∀ g, 0 < LinearMap.det (A.linear g).toLinearMap) :
    letI := A.torusMulAction
    let E (d : ℕ) := stabilizerOrderStratum G (Torus basis) d
    (Nat.card G = 2 → Nat.card (E 2) = 4) ∧
    (Nat.card G = 3 → Nat.card (E 3) = 3) ∧
    (Nat.card G = 4 → Nat.card (E 4) = 2 ∧ Nat.card (E 2) = 2) ∧
    (Nat.card G = 6 → Nat.card (E 6) = 1 ∧ Nat.card (E 3) = 2 ∧ Nat.card (E 2) = 3) := by
  classical
  let _ := A.torusMulAction
  let K (x : Torus basis) := Nat.card (MulAction.stabilizer G x)
  let D (d : ℕ) : Set (Torus basis) := {x | d ∣ K x}
  let E (d : ℕ) : Set (Torus basis) := {x | K x = d}
  have hD (d : ℕ) (hd : 1 < d) (hdvd : d ∣ Nat.card G) :
      (d, (D d).ncard) ∈ ({(2, 4), (3, 3), (4, 2), (6, 1)} : Finset (ℕ × ℕ)) :=
    A.natCard_stabilizer_divisible hlinear hpos hd hdvd
  have h₂ (h : 2 ∣ Nat.card G) : (D 2).ncard = 4 := by simpa using hD 2 (by decide) h
  have h₃ (h : 3 ∣ Nat.card G) : (D 3).ncard = 3 := by simpa using hD 3 (by decide) h
  have h₄ (h : 4 ∣ Nat.card G) : (D 4).ncard = 2 := by simpa using hD 4 (by decide) h
  have h₆ (h : 6 ∣ Nat.card G) : (D 6).ncard = 1 := by simpa using hD 6 (by decide) h
  have hK (x : Torus basis) : K x ∣ Nat.card G := (MulAction.stabilizer G x).card_subgroup_dvd_card
  have hLargest {d : ℕ} (h : Nat.card G = d) : E d = D d := by
    ext x
    change K x = d ↔ d ∣ K x
    exact ⟨fun hx => hx ▸ dvd_refl _, fun hx => Nat.dvd_antisymm (h ▸ hK x) hx⟩
  have hExact {d n : ℕ} (hn : Nat.card G = n) (hnd : ¬ n ∣ d)
      (hOnly : ∀ k, k ∣ n → d ∣ k → k = d ∨ n ∣ k) :
      E d = D d \ D n := by
    ext x
    change K x = d ↔ d ∣ K x ∧ ¬ n ∣ K x
    constructor
    · rintro rfl
      exact ⟨dvd_refl _, hnd⟩
    · exact fun h => (hOnly (K x) (hn ▸ hK x) h.1).resolve_right h.2
  have hSub {d n : ℕ} (hdn : d ∣ n) : D n ⊆ D d := fun _ hx => hdn.trans hx
  have hExactCard {d n : ℕ} (hn : Nat.card G = n) (hnd : ¬ n ∣ d) (hdn : d ∣ n)
      (hOnly : ∀ k, k ∣ n → d ∣ k → k = d ∨ n ∣ k) (hFin : (D d).ncard ≠ 0) :
      (E d).ncard = (D d).ncard - (D n).ncard := by
    rw [hExact hn hnd hOnly, Set.ncard_sdiff' (hSub hdn) (Set.finite_of_ncard_ne_zero hFin)]
  change (Nat.card G = 2 → (E 2).ncard = 4) ∧ (Nat.card G = 3 → (E 3).ncard = 3) ∧
    (Nat.card G = 4 → (E 4).ncard = 2 ∧ (E 2).ncard = 2) ∧
    (Nat.card G = 6 → (E 6).ncard = 1 ∧ (E 3).ncard = 2 ∧ (E 2).ncard = 3)
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_⟩
  · rw [hLargest h]
    exact h₂ (h.symm ▸ dvd_refl 2)
  · rw [hLargest h]
    exact h₃ (h.symm ▸ dvd_refl 3)
  · have hc₄ := h₄ (h.symm ▸ dvd_refl 4)
    have hc₂ := h₂ (h.symm ▸ (by decide : 2 ∣ 4))
    refine ⟨(congrArg Set.ncard (hLargest h)).trans hc₄, ?_⟩
    rw [hExactCard h (by decide) (by decide) order_eq_two_or_four_dvd (by rw [hc₂]; decide), hc₂, hc₄]
  · have hc₆ := h₆ (h.symm ▸ dvd_refl 6)
    have hc₃ := h₃ (h.symm ▸ (by decide : 3 ∣ 6))
    have hc₂ := h₂ (h.symm ▸ (by decide : 2 ∣ 6))
    refine ⟨(congrArg Set.ncard (hLargest h)).trans hc₆, ?_, ?_⟩
    · rw [hExactCard h (by decide) (by decide) order_eq_three_or_six_dvd (by rw [hc₃]; decide), hc₃, hc₆]
    · rw [hExactCard h (by decide) (by decide) order_eq_two_or_six_dvd (by rw [hc₂]; decide), hc₂, hc₆]

/-- The numbers of orbits with each nontrivial stabilizer for a finite
cyclic action by rotations. These are the stabilizer orders at the cone
orbits in the orientation-preserving entries of the quotient table. -/
theorem natCard_rotationStabilizer_orbits
    (hlinear : Injective A.linear) (hpos : ∀ g, 0 < LinearMap.det (A.linear g).toLinearMap) :
    letI := A.torusMulAction
    let O (d : ℕ) := MulAction.orbitRel.Quotient G (stabilizerOrderStratum G (Torus basis) d)
    (Nat.card G = 2 → Nat.card (O 2) = 4) ∧
    (Nat.card G = 3 → Nat.card (O 3) = 3) ∧
    (Nat.card G = 4 → Nat.card (O 4) = 2 ∧ Nat.card (O 2) = 1) ∧
    (Nat.card G = 6 → Nat.card (O 6) = 1 ∧ Nat.card (O 3) = 1 ∧ Nat.card (O 2) = 1) := by
  let _ := A.torusMulAction
  dsimp only
  obtain ⟨h₂, h₃, h₄, h₆⟩ := A.natCard_exact_rotationStabilizers hlinear hpos
  dsimp only at h₂ h₃ h₄ h₆
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_⟩
  · have hc := natCard_stabilizerOrderStratum_orbits_mul G (Torus basis) 2
    rw [h, h₂ h] at hc
    omega
  · have hc := natCard_stabilizerOrderStratum_orbits_mul G (Torus basis) 3
    rw [h, h₃ h] at hc
    omega
  · obtain ⟨hp₄, hp₂⟩ := h₄ h
    have hc₄ := natCard_stabilizerOrderStratum_orbits_mul G (Torus basis) 4
    have hc₂ := natCard_stabilizerOrderStratum_orbits_mul G (Torus basis) 2
    rw [h, hp₄] at hc₄
    rw [h, hp₂] at hc₂
    exact ⟨by omega, by omega⟩
  · obtain ⟨hp₆, hp₃, hp₂⟩ := h₆ h
    have hc₆ := natCard_stabilizerOrderStratum_orbits_mul G (Torus basis) 6
    have hc₃ := natCard_stabilizerOrderStratum_orbits_mul G (Torus basis) 3
    have hc₂ := natCard_stabilizerOrderStratum_orbits_mul G (Torus basis) 2
    rw [h, hp₆] at hc₆
    rw [h, hp₃] at hc₃
    rw [h, hp₂] at hc₂
    exact ⟨by omega, by omega, by omega⟩

omit [IsCyclic G] in
/-- The stabilizer-orbit counts apply to the point-group presentation of
every finite orientation-preserving affine torus quotient. -/
theorem pointGroup_rotationStabilizer_orbits {b : LatticeBasis}
    (hb : lattice b = translationPreimage basis A.translationSubgroup)
    (hpos : ∀ g, 0 < LinearMap.det (A.linear g).toLinearMap) :
    letI := (A.pointGroupAction hb).torusMulAction
    let O (d : ℕ) := MulAction.orbitRel.Quotient A.linear.range
      (stabilizerOrderStratum A.linear.range (Torus b) d)
    (Nat.card A.linear.range = 2 → Nat.card (O 2) = 4) ∧
    (Nat.card A.linear.range = 3 → Nat.card (O 3) = 3) ∧
    (Nat.card A.linear.range = 4 → Nat.card (O 4) = 2 ∧ Nat.card (O 2) = 1) ∧
    (Nat.card A.linear.range = 6 → Nat.card (O 6) = 1 ∧ Nat.card (O 3) = 1 ∧ Nat.card (O 2) = 1) := by
  let _ : Finite A.linear.range := Finite.of_surjective _ A.linear.rangeRestrict_surjective
  have hrot (L : A.linear.range) : 0 < LinearMap.det L.val.toLinearMap := by
    obtain ⟨g, rfl⟩ := A.linear.rangeRestrict_surjective L
    exact hpos g
  let _ := isCyclic_of_finite_rotation_subgroup A.linear.range hrot
  exact (A.pointGroupAction hb).natCard_rotationStabilizer_orbits Subtype.val_injective hrot

end AffineTorusAction
end MinMax.FlatTorus
