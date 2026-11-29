import MinMax.VolumeSpectrum.ProjectiveObstruction
import Mathlib.Data.ZMod.Basic
import Mathlib.Topology.Covering.Quotient

/-!
# The antipodal covering of real projective space

The two-element group acts freely on the unit sphere by the antipodal
involution. The projection satisfies the quotient covering property.
-/

namespace MinMax.EquivariantSphere

open Set Topology

variable {E : Type*} [NormedAddCommGroup E]

/-- The nonzero element acts by the antipodal map. -/
instance : AddAction (ZMod 2) (UnitSphere E) where
  vadd a x := if a = 0 then x else antipode x
  zero_vadd x := ite_eq_left rfl
  add_vadd a b x := by
    change (if a + b = 0 then x else antipode x) =
      (if a = 0 then (if b = 0 then x else antipode x)
        else antipode (if b = 0 then x else antipode x))
    have hcases : ∀ a : ZMod 2, a = 0 ∨ a = 1 := by decide
    have hsum : (1 : ZMod 2) + 1 = 0 := by decide
    rcases hcases a with rfl | rfl <;> rcases hcases b with rfl | rfl <;>
      simp [hsum, antipode_antipode]

theorem vadd_eq_antipode_of_ne_zero {a : ZMod 2} (ha : a ≠ 0) (x : UnitSphere E) :
    a +ᵥ x = antipode x := ite_eq_right ha

theorem ne_antipode [NormedSpace ℝ E] (x : UnitSphere E) : x ≠ antipode x := by
  intro h
  have he : x.val = -x.val := congrArg Subtype.val h
  have hz : (2 : ℝ) • x.val = 0 := by
    rw [two_smul, ← neg_eq_iff_add_eq_zero]
    exact he.symm
  have hzero := (smul_eq_zero.mp hz).resolve_left two_ne_zero
  simpa [hzero] using x.property

theorem isAddQuotientCoveringMap_projectivize [NormedSpace ℝ E] :
    IsAddQuotientCoveringMap (projectivize : UnitSphere E → AntipodalQuotient E) (ZMod 2) where
  __ := isOpenQuotientMap_projectivize.isQuotientMap
  continuous_const_vadd a := by
    by_cases ha : a = 0
    · subst a
      simp only [zero_vadd]
      exact continuous_id
    · simpa only [vadd_eq_antipode_of_ne_zero ha] using (continuous_antipode (E := E))
  apply_eq_iff_mem_orbit := by
    intro e₁ e₂
    rw [projectivize_eq_iff]
    constructor
    · rintro (rfl | h)
      · exact ⟨0, zero_vadd (ZMod 2) _⟩
      · exact ⟨1, (vadd_eq_antipode_of_ne_zero (by decide) _).trans h.symm⟩
    · rintro ⟨a, h⟩
      by_cases ha : a = 0
      · exact Or.inl (by simpa [ha] using h.symm)
      · exact Or.inr (h.symm.trans (vadd_eq_antipode_of_ne_zero ha _))
  disjoint x := by
    obtain ⟨U, V, hU, hV, hx, hax, hdisj⟩ := t2_separation (ne_antipode x)
    let W := U ∩ antipode ⁻¹' V
    have hW : IsOpen W := hU.inter (hV.preimage continuous_antipode)
    refine ⟨W, hW.mem_nhds ⟨hx, hax⟩, fun a ha => ?_⟩
    by_contra hn
    obtain ⟨y, ⟨z, hz, rfl⟩, hy⟩ := ha
    have hzu : antipode z ∈ V := hz.2
    have hyu : a +ᵥ z ∈ U := hy.1
    rw [vadd_eq_antipode_of_ne_zero hn] at hyu
    exact Set.disjoint_left.mp hdisj hyu hzu

theorem isCoveringMap_projectivize [NormedSpace ℝ E] :
    IsCoveringMap (projectivize : UnitSphere E → AntipodalQuotient E) :=
  isAddQuotientCoveringMap_projectivize.isCoveringMap

end MinMax.EquivariantSphere
