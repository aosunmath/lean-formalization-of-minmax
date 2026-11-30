import MinMax.FlatTorus.CenteredReflectionQuotient
import MinMax.FlatTorus.RectangularDoubleReflectionQuotient

/-!
# Removing the mirror translation in a centered half-turn action

An affine reflection commuting with inversion on the centered torus can
be made linear by moving the origin to another inversion fixed point.
-/

namespace MinMax.FlatTorus

private instance : Fact (0 < (1 : ℝ)) := ⟨one_pos⟩

private noncomputable abbrev h : UnitAddCircle := ((1 / 2 : ℝ) : UnitAddCircle)

private theorem half_ne_zero : h ≠ 0 := by
  intro hh
  have hz := congrArg norm hh
  have hn : ‖h‖ = 1 / 2 := by
    simpa only [abs_one] using AddCircle.norm_half_period_eq (p := (1 : ℝ))
  rw [hn, norm_zero] at hz
  norm_num at hz

private theorem half_eq_neg : h = -h := (unitAddCircle_eq_neg_iff h).mpr (Or.inr rfl)

/-- If the mirror translation commutes with inversion and the affine
mirror squares to the identity, a change of inversion center removes it. -/
theorem centeredHalfTurn_reflection_has_rebased_origin {T : Type*} [AddCommGroup T]
    (F : UnitAddCircle × UnitAddCircle →+ T)
    (hKer : ∀ p, F p = 0 ↔ p = 0 ∨ p = (h, h))
    (t : UnitAddCircle × UnitAddCircle)
    (hInv : F (-t) = F t) (hSquare : F (t + (t.1, -t.2)) = 0) :
    ∃ x : UnitAddCircle × UnitAddCircle,
      F (-x) = F x ∧ F (x - (x.1, -x.2)) = F t := by
  have ht₂ : F (t + t) = 0 := by
    rw [map_add]
    nth_rw 2 [← hInv]
    rw [map_neg, add_neg_cancel]
  have htSquare : t + (t.1, -t.2) = (t.1 + t.1, 0) := Prod.ext rfl (add_neg_cancel _)
  rw [htSquare, hKer] at hSquare
  have ht₁ : t.1 + t.1 = 0 := by
    rcases hSquare with he | he
    · exact congrArg Prod.fst he
    · exact (half_ne_zero (congrArg Prod.snd he).symm).elim
  have ht : t + t = 0 := by
    rcases (hKer _).mp ht₂ with h | he
    · exact h
    · exact (half_ne_zero ((congrArg Prod.fst he).symm.trans ht₁)).elim
  have ht₁' : t.1 = 0 ∨ t.1 = h :=
    (unitAddCircle_eq_neg_iff _).mp (eq_neg_iff_add_eq_zero.mpr ht₁)
  have ht₂' : t.2 = 0 ∨ t.2 = h :=
    (unitAddCircle_eq_neg_iff _).mp (eq_neg_iff_add_eq_zero.mpr (congrArg Prod.snd ht))
  have hDiag : F (h, h) = 0 := (hKer _).mpr (Or.inr rfl)
  let q : UnitAddCircle := ((1 / 4 : ℝ) : UnitAddCircle)
  let x : UnitAddCircle × UnitAddCircle := (q, q)
  have hq : q + q = h := by
    change ((1 / 4 : ℝ) : UnitAddCircle) + ((1 / 4 : ℝ) : UnitAddCircle) = h
    rw [← AddCircle.coe_add, show (1 / 4 : ℝ) + 1 / 4 = 1 / 2 by norm_num]
  have hx₂ : x + x = (h, h) := Prod.ext hq hq
  have hxInv : F (-x) = F x := by
    rw [map_neg, neg_eq_iff_add_eq_zero, ← map_add, hx₂, hDiag]
  have hxShift : x - (x.1, -x.2) = (0, h) := Prod.ext (sub_self _) (by
    change q - -q = h
    rw [sub_neg_eq_add, hq])
  have hShiftEq : F (0, h) = F (h, 0) := by
    have he : (0, h) - (h, 0) = (h, h) := by
      refine Prod.ext ?_ ?_
      · change 0 - h = h
        rw [zero_sub, ← half_eq_neg]
      · exact sub_zero h
    exact sub_eq_zero.mp (by rw [← map_sub, he, hDiag])
  have hZero : F ((0 : UnitAddCircle), 0) = 0 := map_zero F
  rcases ht₁' with h₁ | h₁ <;> rcases ht₂' with h₂ | h₂
  · have ht0 : t = 0 := Prod.ext h₁ h₂
    rw [ht0]
    exact ⟨0, by simp, by simpa using hZero⟩
  · have ht0 : t = (0, h) := Prod.ext h₁ h₂
    exact ⟨x, hxInv, by rw [hxShift, ht0]⟩
  · have ht0 : t = (h, 0) := Prod.ext h₁ h₂
    exact ⟨x, hxInv, by rw [hxShift, ht0, hShiftEq]⟩
  · have ht0 : t = (h, h) := Prod.ext h₁ h₂
    rw [ht0, hDiag]
    exact ⟨0, by simp, by simpa using hZero⟩

end MinMax.FlatTorus
