import MinMax.FlatTorus.FlatOrbifoldOtherNormalForms
import Mathlib.Topology.Connected.TotallyDisconnected

/-! # Distinguishing the three reflection-only orbifold types -/

namespace MinMax.FlatTorus.AffineTorusAction

open Function Set

variable {G : Type*} [Group G] {basis : LatticeBasis} (A : AffineTorusAction G basis)

private theorem reflectionHalf_ne_zero : unitCircleHalf ≠ (0 : UnitAddCircle) := by
  have hNorm : ‖unitCircleHalf‖ = 1 / 2 := by
    change ‖(((1 / 2 : ℝ) : UnitAddCircle))‖ = 1 / 2
    rw [(AddCircle.norm_coe_eq_abs_iff _ one_ne_zero).mpr (by norm_num), abs_of_nonneg (by norm_num)]
  intro h
  rw [h, norm_zero] at hNorm
  norm_num at hNorm

/-- A rectangular mirror has a nonempty disconnected fixed locus. -/
theorem reflectionOnly_pm_nonempty_not_preconnected (r s : G)
    (hModel : A.IsOtherReversingAffineNormalForm r s .pm) :
    letI := A.torusMulAction
    ({x : Torus basis | s • x = x}).Nonempty ∧ ¬ IsPreconnected {x : Torus basis | s • x = x} := by
  let _ := A.torusMulAction
  obtain ⟨E, hE⟩ := hModel
  let S : Set (Torus basis) := {x | s • x = x}
  let T : Set UnitAddCircle := {0, unitCircleHalf}
  let f : Torus basis → UnitAddCircle := fun x => (E.symm x).2
  have hMap : MapsTo f S T := by
    intro x hx
    obtain ⟨p, rfl⟩ := E.surjective x
    change s • E p = E p at hx
    rw [hE p] at hx
    have hn : -p.2 = p.2 := congrArg Prod.snd (E.injective hx)
    change (E.symm (E p)).2 ∈ T
    rw [E.symm_apply_apply]
    exact (unitAddCircle_eq_neg_iff p.2).mp hn.symm
  have h₀ : E (0, 0) ∈ S := by
    change s • E (0, 0) = E (0, 0)
    rw [hE]
    simp [circleReflectionWithShift]
  have hh : E (0, unitCircleHalf) ∈ S := by
    change s • E (0, unitCircleHalf) = E (0, unitCircleHalf)
    rw [hE]
    have hNeg := (unitAddCircle_eq_neg_iff unitCircleHalf).mpr (Or.inr rfl)
    simp [circleReflectionWithShift, ← hNeg]
  refine ⟨⟨_, h₀⟩, fun hConn => ?_⟩
  have hT : T.Finite := (finite_singleton unitCircleHalf).insert 0
  have hSame := hConn.constant_of_mapsTo hT.isDiscrete
    (continuous_snd.comp E.symm.continuous).continuousOn hMap h₀ hh
  have hEq : (0 : UnitAddCircle) = unitCircleHalf := by simpa [f] using hSame
  exact reflectionHalf_ne_zero hEq.symm

/-- A glide reflection has no fixed points. -/
theorem reflectionOnly_pg_fixed_empty (r s : G)
    (hModel : A.IsOtherReversingAffineNormalForm r s .pg) :
    letI := A.torusMulAction
    {x : Torus basis | s • x = x} = ∅ := by
  let _ := A.torusMulAction
  obtain ⟨E, hE⟩ := hModel
  apply eq_empty_iff_forall_notMem.mpr
  intro x hx
  obtain ⟨p, rfl⟩ := E.surjective x
  change s • E p = E p at hx
  rw [hE p] at hx
  have he : p.1 + unitCircleHalf = p.1 := congrArg Prod.fst (E.injective hx)
  exact reflectionHalf_ne_zero (add_left_cancel (he.trans (add_zero p.1).symm))

/-- A centered mirror has a nonempty connected fixed locus. -/
theorem reflectionOnly_cm_fixed_connected (r s : G)
    (hModel : A.IsOtherReversingAffineNormalForm r s .cm) :
    letI := A.torusMulAction
    IsConnected {x : Torus basis | s • x = x} := by
  let _ := A.torusMulAction
  obtain ⟨F, hCont, hSurj, hKer, x, hEval⟩ := hModel
  let f (p : UnitAddCircle) : Torus basis := x + F (p, 0)
  have hRange : {y : Torus basis | s • y = y} = range f := by
    ext y
    constructor
    · intro hy
      obtain ⟨p, hp⟩ := hSurj (y - x)
      have hy' : x + F p = y := by rw [hp]; abel
      rw [← hy'] at hy ⊢
      change s • (x + F p) = x + F p at hy
      rw [hEval] at hy
      have hF : F (p.1, -p.2) = F p := add_left_cancel hy
      have hFzero : F ((p.1, -p.2) - p) = 0 := by rw [map_sub, hF, sub_self]
      rcases (hKer _).mp hFzero with h | h
      · have hNeg : -p.2 - p.2 = 0 := congrArg Prod.snd h
        rcases (unitAddCircle_eq_neg_iff p.2).mp (sub_eq_zero.mp hNeg).symm with h₀ | hh
        · exact ⟨p.1, by simp only [f, ← h₀]⟩
        · have hHalf : p = (p.1 + unitCircleHalf, 0) + (unitCircleHalf, unitCircleHalf) := by
            apply Prod.ext
            · change p.1 = (p.1 + unitCircleHalf) + unitCircleHalf
              rw [add_assoc, unitAddCircle_half_add_half, add_zero]
            · simpa only [Prod.snd_add, zero_add] using hh
          have hZero : F (unitCircleHalf, unitCircleHalf) = 0 := (hKer _).mpr (Or.inr rfl)
          refine ⟨p.1 + unitCircleHalf, ?_⟩
          change x + F (p.1 + unitCircleHalf, 0) = x + F p
          conv_rhs => rw [hHalf]
          rw [map_add, hZero, add_zero]
      · exact (reflectionHalf_ne_zero ((congrArg Prod.fst h).symm.trans (sub_self p.1))).elim
    · rintro ⟨p, rfl⟩
      change s • (x + F (p, 0)) = x + F (p, 0)
      rw [hEval, neg_zero]
  rw [hRange]
  exact isConnected_range (continuous_const.add (hCont.comp (continuous_id.prodMk continuous_const)))

/-- For a reflection-only point group, the three normal forms are distinct. -/
theorem reflectionOnly_normalForm_unique {r s : G} {k l : FlatOrbifoldType}
    (hk : k = .pm ∨ k = .pg ∨ k = .cm) (hl : l = .pm ∨ l = .pg ∨ l = .cm)
    (hK : A.IsOtherReversingAffineNormalForm r s k) (hL : A.IsOtherReversingAffineNormalForm r s l) : k = l := by
  let _ := A.torusMulAction
  have hpg_pm (hg : A.IsOtherReversingAffineNormalForm r s .pg)
      (hm : A.IsOtherReversingAffineNormalForm r s .pm) : False :=
    (A.reflectionOnly_pm_nonempty_not_preconnected r s hm).1.ne_empty (A.reflectionOnly_pg_fixed_empty r s hg)
  have hpg_cm (hg : A.IsOtherReversingAffineNormalForm r s .pg)
      (hm : A.IsOtherReversingAffineNormalForm r s .cm) : False :=
    (A.reflectionOnly_cm_fixed_connected r s hm).1.ne_empty (A.reflectionOnly_pg_fixed_empty r s hg)
  have hpm_cm (hp : A.IsOtherReversingAffineNormalForm r s .pm)
      (hc : A.IsOtherReversingAffineNormalForm r s .cm) : False :=
    (A.reflectionOnly_pm_nonempty_not_preconnected r s hp).2 (A.reflectionOnly_cm_fixed_connected r s hc).2
  rcases hk with rfl | rfl | rfl <;> rcases hl with rfl | rfl | rfl
  all_goals first | rfl | exact False.elim (hpg_pm hK hL) | exact False.elim (hpg_pm hL hK) |
    exact False.elim (hpg_cm hK hL) | exact False.elim (hpg_cm hL hK) |
    exact False.elim (hpm_cm hK hL) | exact False.elim (hpm_cm hL hK)

end MinMax.FlatTorus.AffineTorusAction
