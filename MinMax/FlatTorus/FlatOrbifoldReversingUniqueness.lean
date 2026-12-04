import MinMax.FlatTorus.FlatOrbifoldOtherNormalForms

/-!
# Distinguishing the reversing flat-orbifold normal forms

The four order-two reversing normal forms are separated by an intrinsic
fixed-point signature.  We count which of the two reversing coset
representatives `s` and `r * s` have fixed points, and, when both do, whether
the rotation has a fixed point on neither mirror.
-/

namespace MinMax.FlatTorus

open Function

noncomputable section

namespace AffineTorusAction

variable {G : Type*} [Group G] {basis : LatticeBasis}
  (A : AffineTorusAction G basis)

/-- The element `g` has a fixed point in the affine torus action. -/
def HasFixedPoint (g : G) : Prop :=
  let _ := A.torusMulAction
  ∃ x : Torus basis, g • x = x

/-- The rotation has a fixed point lying on neither of the two reversing
fixed loci. -/
def HasRotationOnlyFixedPoint (r s : G) : Prop :=
  let _ := A.torusMulAction
  ∃ x : Torus basis,
    r • x = x ∧ s • x ≠ x ∧ (r * s) • x ≠ x

/-- The intrinsic fixed-point signature attached to each order-two affine
normal form. -/
def MatchesRotationTwoFixedPointSignature (r s : G) : FlatOrbifoldType → Prop
  | .pmm =>
      A.HasFixedPoint s ∧ A.HasFixedPoint (r * s) ∧
        ¬ A.HasRotationOnlyFixedPoint r s
  | .cmm =>
      A.HasFixedPoint s ∧ A.HasFixedPoint (r * s) ∧
        A.HasRotationOnlyFixedPoint r s
  | .pmg =>
      (A.HasFixedPoint s ∧ ¬ A.HasFixedPoint (r * s)) ∨
        (¬ A.HasFixedPoint s ∧ A.HasFixedPoint (r * s))
  | .pgg =>
      ¬ A.HasFixedPoint s ∧ ¬ A.HasFixedPoint (r * s)
  | _ => False

private theorem unitCircleHalf_ne_zero : unitCircleHalf ≠ 0 := by
  intro h
  have hn := congrArg norm h
  rw [show ‖unitCircleHalf‖ = 1 / 2 by
    simpa only [unitCircleHalf, abs_one] using
      AddCircle.norm_half_period_eq (p := (1 : ℝ)), norm_zero] at hn
  norm_num at hn

private theorem eq_zero_of_add_half_eq_self (z : UnitAddCircle)
    (h : z + unitCircleHalf = z) : False := by
  apply unitCircleHalf_ne_zero
  have := congrArg (fun w => w - z) h
  simpa using this

/-- Every exact order-two affine normal-form witness has its advertised
intrinsic fixed-point signature. -/
theorem rotationTwoAffineNormalForm_fixedPointSignature (r s : G)
    (kind : FlatOrbifoldType)
    (h : A.IsRotationTwoAffineNormalForm r s kind) :
    A.MatchesRotationTwoFixedPointSignature r s kind := by
  let _ := A.torusMulAction
  cases kind with
  | pmm =>
      rcases h with ⟨E, hR, hS⟩
      refine ⟨⟨E (0, 0), by simpa only [neg_zero] using hS (0, 0)⟩, ?_, ?_⟩
      · refine ⟨E (0, 0), ?_⟩
        rw [mul_smul, hS, hR]
        simp
      · rintro ⟨x, hxR, hxS, _⟩
        obtain ⟨p, rfl⟩ := E.surjective x
        apply hxS
        rw [hS]
        apply congrArg E
        have hp : -p = p := E.injective ((hR p).symm.trans hxR)
        have hp2 : -p.2 = p.2 := by simpa using congrArg Prod.snd hp
        exact Prod.ext rfl hp2
  | cmm =>
      rcases h with ⟨E, hR, hS⟩
      let o : CenteredCirclePair := Quotient.mk'' (0, 0)
      have hSo : secondReflection • o = o := by
        apply MulAction.mem_stabilizer_iff.mp
        change secondReflection ∈ MulAction.stabilizer RectangularReflectionGroup
          (Quotient.mk'' (0, 0) : CenteredCirclePair)
        rw [centered_secondReflection_mem_stabilizer_iff]
        simp
      have hFirsto : firstReflection • o = o := by
        apply MulAction.mem_stabilizer_iff.mp
        change firstReflection ∈ MulAction.stabilizer RectangularReflectionGroup
          (Quotient.mk'' (0, 0) : CenteredCirclePair)
        rw [centered_firstReflection_mem_stabilizer_iff]
        simp
      have hRSo : (r * s) • E o = E (firstReflection • o) := by
        rw [mul_smul, hS, hR]
        apply congrArg E
        rw [← mul_smul]
        rfl
      refine ⟨⟨E o, by rw [hS, hSo]⟩,
        ⟨E o, by rw [hRSo, hFirsto]⟩, ?_⟩
      let q0 : UnitAddCircle := ((1 / 4 : ℝ) : UnitAddCircle)
      let q : CenteredCirclePair := Quotient.mk'' (q0, q0)
      have hCone : IsCenteredConeLift (q0, q0) :=
        ⟨Or.inl rfl, Or.inl rfl⟩
      have hStab := centered_stabilizer_eq_rotation_of_cone hCone
      have hRmem : doubleReflectionHalfTurn ∈
          MulAction.stabilizer RectangularReflectionGroup q := by
        rw [hStab, rectangularRotationSubgroup_eq]
        exact Or.inr rfl
      have hSnot : secondReflection ∉
          MulAction.stabilizer RectangularReflectionGroup q := by
        rw [hStab, rectangularRotationSubgroup_eq]
        decide
      have hFirstNot : firstReflection ∉
          MulAction.stabilizer RectangularReflectionGroup q := by
        rw [hStab, rectangularRotationSubgroup_eq]
        decide
      have hRq : r • E q = E q := by
        rw [hR]
        exact congrArg E (MulAction.mem_stabilizer_iff.mp hRmem)
      have hSq : s • E q ≠ E q := by
        rw [hS]
        exact fun he => hSnot (MulAction.mem_stabilizer_iff.mpr (E.injective he))
      have hRSq : (r * s) • E q ≠ E q := by
        rw [mul_smul, hS, hR]
        have hMap : doubleReflectionHalfTurn • secondReflection • q =
            firstReflection • q := by
          rw [← mul_smul]
          rfl
        rw [hMap]
        exact fun he =>
          hFirstNot (MulAction.mem_stabilizer_iff.mpr (E.injective he))
      exact ⟨E q, hRq, hSq, hRSq⟩
  | pmg =>
      rcases h with ⟨u, hu, E, hR, hU⟩
      have hUfree : ¬ A.HasFixedPoint u := by
        rintro ⟨x, hx⟩
        obtain ⟨p, rfl⟩ := E.surjective x
        have hp := E.injective ((hU p).symm.trans hx)
        exact eq_zero_of_add_half_eq_self p.1 (congrArg Prod.fst hp)
      have hRUfixed : A.HasFixedPoint (r * u) := by
        refine ⟨E 0, ?_⟩
        rw [mul_smul, hU, hR]
        apply congrArg E
        apply Prod.ext
        · change -(0 + unitCircleHalf) + unitCircleHalf = 0
          rw [zero_add, neg_eq_iff_add_eq_zero.mpr unitAddCircle_half_add_half,
            unitAddCircle_half_add_half]
        · simp
      have hRR (x : Torus basis) : (r * r) • x = x := by
        obtain ⟨p, rfl⟩ := E.surjective x
        rw [mul_smul, hR, hR]
        simp
      rcases hu with rfl | rfl
      · exact Or.inr ⟨hUfree, hRUfixed⟩
      · refine Or.inl ⟨?_, hUfree⟩
        refine ⟨E 0, ?_⟩
        calc
          s • E 0 = (r * r) • (s • E 0) := (hRR _).symm
          _ = r • ((r * s) • E 0) := by
            simp only [mul_smul]
          _ = E 0 := by
            rw [hU, hR]
            apply congrArg E
            apply Prod.ext
            · change -(0 + unitCircleHalf) + unitCircleHalf = 0
              rw [zero_add, neg_eq_iff_add_eq_zero.mpr unitAddCircle_half_add_half,
                unitAddCircle_half_add_half]
            · simp
  | pgg =>
      rcases h with ⟨E, hR, hS⟩
      constructor
      · rintro ⟨x, hx⟩
        obtain ⟨p, rfl⟩ := E.surjective x
        have hp := E.injective ((hS p).symm.trans hx)
        exact eq_zero_of_add_half_eq_self p.1 (congrArg Prod.fst hp)
      · rintro ⟨x, hx⟩
        obtain ⟨p, rfl⟩ := E.surjective x
        have hRS : (r * s) • E p =
            E (-p.1 + unitCircleHalf, p.2 + unitCircleHalf) := by
          rw [mul_smul, hS, hR]
          change E (-(p.1 + unitCircleHalf), -(-p.2 + unitCircleHalf)) = _
          apply congrArg E
          apply Prod.ext
          · change -(p.1 + unitCircleHalf) = -p.1 + unitCircleHalf
            rw [neg_add, neg_eq_iff_add_eq_zero.mpr unitAddCircle_half_add_half]
          · change -(-p.2 + unitCircleHalf) = p.2 + unitCircleHalf
            rw [neg_add, neg_neg,
              neg_eq_iff_add_eq_zero.mpr unitAddCircle_half_add_half]
        have hp := E.injective (hRS.symm.trans hx)
        exact eq_zero_of_add_half_eq_self p.2 (congrArg Prod.snd hp)
  | p1 => simp [IsRotationTwoAffineNormalForm] at h
  | p2 => simp [IsRotationTwoAffineNormalForm] at h
  | p3 => simp [IsRotationTwoAffineNormalForm] at h
  | p4 => simp [IsRotationTwoAffineNormalForm] at h
  | p6 => simp [IsRotationTwoAffineNormalForm] at h
  | pm => simp [IsRotationTwoAffineNormalForm] at h
  | cm => simp [IsRotationTwoAffineNormalForm] at h
  | pg => simp [IsRotationTwoAffineNormalForm] at h
  | p3m1 => simp [IsRotationTwoAffineNormalForm] at h
  | p31m => simp [IsRotationTwoAffineNormalForm] at h
  | p4m => simp [IsRotationTwoAffineNormalForm] at h
  | p4g => simp [IsRotationTwoAffineNormalForm] at h
  | p6m => simp [IsRotationTwoAffineNormalForm] at h

/-- Two exact order-two reversing normal-form witnesses for the same action
and the same coset representatives name the same affine type. -/
theorem rotationTwoAffineNormalForm_unique (r s : G)
    {kind kind' : FlatOrbifoldType}
    (h : A.IsRotationTwoAffineNormalForm r s kind)
    (h' : A.IsRotationTwoAffineNormalForm r s kind') :
    kind = kind' := by
  have hs := A.rotationTwoAffineNormalForm_fixedPointSignature r s kind h
  have hs' := A.rotationTwoAffineNormalForm_fixedPointSignature r s kind' h'
  cases kind <;> cases kind' <;>
    simp_all [MatchesRotationTwoFixedPointSignature]

/-- Exchanging the two reversing representatives leaves the fixed-point signature unchanged. -/
theorem rotationTwoFixedPointSignature_mul (r s : G) (hr : r * r = 1) (kind : FlatOrbifoldType) :
    A.MatchesRotationTwoFixedPointSignature r (r * s) kind ↔
      A.MatchesRotationTwoFixedPointSignature r s kind := by
  have hRS : r * (r * s) = s := by rw [← mul_assoc, hr, one_mul]
  have hFixed : A.HasRotationOnlyFixedPoint r (r * s) ↔ A.HasRotationOnlyFixedPoint r s := by
    simp only [HasRotationOnlyFixedPoint, hRS]
    constructor <;> rintro ⟨x, hx, h₁, h₂⟩ <;> exact ⟨x, hx, h₂, h₁⟩
  cases kind <;> simp only [MatchesRotationTwoFixedPointSignature, hRS, hFixed] <;> tauto

/-- The four order-two reversing types are distinct even after exchanging the
two reversing coset representatives. -/
theorem rotationTwoAffineNormalForm_unique_of_coset (r s s' : G) (hr : r * r = 1)
    (hs : s' = s ∨ s' = r * s) {kind kind' : FlatOrbifoldType}
    (h : A.IsRotationTwoAffineNormalForm r s kind)
    (h' : A.IsRotationTwoAffineNormalForm r s' kind') : kind = kind' := by
  have hOld := A.rotationTwoAffineNormalForm_fixedPointSignature r s kind h
  have hNew : A.MatchesRotationTwoFixedPointSignature r s kind' := by
    rcases hs with he | he
    · rw [he] at h'
      exact A.rotationTwoAffineNormalForm_fixedPointSignature r s kind' h'
    · rw [he] at h'
      exact (A.rotationTwoFixedPointSignature_mul r s hr kind').mp
        (A.rotationTwoAffineNormalForm_fixedPointSignature r (r * s) kind' h')
  cases kind <;> cases kind' <;> simp_all [MatchesRotationTwoFixedPointSignature]

end AffineTorusAction

end

end MinMax.FlatTorus
