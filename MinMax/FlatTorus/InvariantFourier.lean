import MinMax.FlatTorus.FrequencyOrbits
import MinMax.FlatTorus.RealForm
import Mathlib.Algebra.Group.AddChar
import Mathlib.Analysis.Complex.Basic
import Mathlib.GroupTheory.GroupAction.Quotient
import Mathlib.RepresentationTheory.Character

/-!
# Invariant Fourier coefficients

A phase cocycle gives a representation on the complex coefficients of a finite
invariant frequency set. The character is a sum of phases over fixed
frequencies. Averaging annihilates the contribution from noncompatible
stabilizers, and Burnside's lemma computes the invariant dimension.
-/

namespace MinMax.FlatTorus.FrequencyPhase

open scoped BigOperators

noncomputable section

variable {G A B : Type*} [Group G] [MulAction G A] [AddGroup B]
variable (F : FrequencyPhase G A B) (χ : AddChar B ℂ) (s : SubMulAction G A)

/-- The action on coefficients sends the mode at `a` to the mode at
`g • a`, multiplied by its phase. -/
def coefficientRepresentation : Representation ℂ G (s → ℂ) where
  toFun g :=
    { toFun f := fun a => χ (F.phase g (g⁻¹ • (a : A))) * f (g⁻¹ • a)
      map_add' f h := by
        funext a
        exact mul_add _ _ _
      map_smul' c f := by
        funext a
        change _ * (c * _) = c * (_ * _)
        exact mul_left_comm _ _ _ }
  map_one' := by
    ext f a
    change χ (F.phase 1 ((1 : G)⁻¹ • (a : A))) * f ((1 : G)⁻¹ • a) = f a
    simp only [inv_one, one_smul, F.phase_one, AddChar.map_zero_eq_one, one_mul]
  map_mul' g h := by
    ext f a
    change χ (F.phase (g * h) ((g * h)⁻¹ • (a : A))) * f ((g * h)⁻¹ • a) =
      χ (F.phase g (g⁻¹ • (a : A))) *
        (χ (F.phase h (h⁻¹ • (g⁻¹ • (a : A)))) * f (h⁻¹ • (g⁻¹ • a)))
    simp only [mul_inv_rev, mul_smul, F.phase_mul, smul_inv_smul, AddChar.map_add_eq_mul, mul_assoc]

@[simp] theorem coefficientRepresentation_apply (g : G) (f : s → ℂ) (a : s) :
    F.coefficientRepresentation χ s g f a =
      χ (F.phase g (g⁻¹ • (a : A))) * f (g⁻¹ • a) :=
  rfl

/-- The diagonal contribution from one frequency to the trace. -/
noncomputable def fixedPhaseWeight (g : G) (a : A) : ℂ := by
  classical
  exact if g • a = a then χ (F.phase g a) else 0

theorem fixedPhaseWeight_of_fixed {g : G} {a : A} (ha : g • a = a) :
    F.fixedPhaseWeight χ g a = χ (F.phase g a) := by
  classical
  simp only [fixedPhaseWeight, ite_eq_left ha]

theorem fixedPhaseWeight_of_not_fixed {g : G} {a : A} (ha : g • a ≠ a) :
    F.fixedPhaseWeight χ g a = 0 := by
  classical
  simp only [fixedPhaseWeight, ite_eq_right ha]

theorem character_coefficientRepresentation [Fintype s] (g : G) :
    (F.coefficientRepresentation χ s).character g =
      ∑ a : s, F.fixedPhaseWeight χ g (a : A) := by
  classical
  rw [Representation.character, LinearMap.trace_eq_matrix_trace ℂ (Pi.basisFun ℂ s), Matrix.trace]
  apply Finset.sum_congr rfl
  intro a _
  rw [Matrix.diag_apply, LinearMap.toMatrix_apply, Pi.basisFun_repr, coefficientRepresentation_apply,
    Pi.basisFun_apply]
  by_cases h : g • (a : A) = (a : A)
  · have hi : g⁻¹ • a = a := Subtype.ext ((inv_smul_eq_iff).mpr h.symm)
    have hi' : g⁻¹ • (a : A) = (a : A) := congrArg Subtype.val hi
    simp [hi, hi', F.fixedPhaseWeight_of_fixed χ h]
  · have hi : g⁻¹ • a ≠ a := fun ha =>
      h ((inv_smul_eq_iff.mp (congrArg Subtype.val ha)).symm)
    simp [hi, F.fixedPhaseWeight_of_not_fixed χ h]

/-- A nontrivial stabilizer phase cancels in the sum over the group. -/
theorem sum_fixedPhaseWeight_of_not_compatible [Fintype G] (hχ : Function.Injective χ)
    {a : A} (ha : ¬F.Compatible a) : ∑ g : G, F.fixedPhaseWeight χ g a = 0 := by
  classical
  obtain ⟨h, hh, hphase⟩ : ∃ h : G, h • a = a ∧ F.phase h a ≠ 0 := by
    by_contra hn
    apply ha
    intro g hg
    by_contra hp
    exact hn ⟨g, hg, hp⟩
  have hχne : χ (F.phase h a) ≠ 1 := by
    rw [← χ.map_zero_eq_one]
    exact fun he => hphase (hχ he)
  have htranslate (g : G) : F.fixedPhaseWeight χ (h * g) a =
      χ (F.phase h a) * F.fixedPhaseWeight χ g a := by
    have hfixed : (h * g) • a = a ↔ g • a = a := by
      rw [mul_smul]
      exact ⟨fun hg => (smul_left_cancel_iff h).mp (hg.trans hh.symm),
        fun hg => by rw [hg, hh]⟩
    by_cases hg : g • a = a
    · rw [F.fixedPhaseWeight_of_fixed χ (hfixed.mpr hg), F.fixedPhaseWeight_of_fixed χ hg,
        F.phase_mul, hg, χ.map_add_eq_mul]
    · rw [F.fixedPhaseWeight_of_not_fixed χ (fun he => hg (hfixed.mp he)),
        F.fixedPhaseWeight_of_not_fixed χ hg, mul_zero]
  let total := ∑ g : G, F.fixedPhaseWeight χ g a
  have heq : total = χ (F.phase h a) * total := by
    calc
      total = ∑ g : G, F.fixedPhaseWeight χ (h * g) a :=
        (Equiv.sum_comp (Equiv.mulLeft h) fun g => F.fixedPhaseWeight χ g a).symm
      _ = χ (F.phase h a) * total := by
        simp only [htranslate, total, Finset.mul_sum]
  have hzero : (χ (F.phase h a) - 1) * total = 0 := by
    rw [sub_mul, one_mul, ← heq, sub_self]
  exact (mul_eq_zero.mp hzero).resolve_left (sub_ne_zero.mpr hχne)

/-- The averaged trace formula for the invariant coefficient space. -/
theorem finrank_invariants_eq_average [Fintype G] [Fintype s] :
    (Module.finrank ℂ (F.coefficientRepresentation χ s).invariants : ℂ) =
      (Nat.card G : ℂ)⁻¹ * ∑ g : G, ∑ a : s, F.fixedPhaseWeight χ g (a : A) := by
  let : Invertible (Nat.card G : ℂ) :=
    invertibleOfNonzero (Nat.cast_ne_zero.mpr Nat.card_pos.ne')
  rw [← (F.coefficientRepresentation χ s).card_inv_mul_sum_char_eq_finrank]
  simp only [F.character_coefficientRepresentation]

private theorem sum_fixedPhaseWeight_eq_orbitCount_mul_card [Fintype G] [Fintype s]
    (hχ : Function.Injective χ) :
    (∑ g : G, ∑ a : s, F.fixedPhaseWeight χ g (a : A)) =
      (F.orbitCount s : ℂ) * (Fintype.card G : ℂ) := by
  classical
  let C := F.compatibleFrequencies s
  let e : C ≃ {a : s // F.Compatible (a : A)} :=
    { toFun := fun a => ⟨⟨a.val, a.property.1⟩, a.property.2⟩
      invFun := fun a => ⟨a.val.val, a.val.property, a.property⟩
      left_inv := fun a => rfl
      right_inv := fun a => rfl }
  let : Fintype C := Fintype.ofEquiv _ e.symm
  let : Fintype (MulAction.orbitRel.Quotient G C) := Fintype.ofFinite _
  let (g : G) : Fintype (MulAction.fixedBy C g) :=
    inferInstanceAs (Fintype {a : C // g • a = a})
  have hindicator (g : G) :
      (∑ a : C, if g • a = a then (1 : ℂ) else 0) =
        (Fintype.card (MulAction.fixedBy C g) : ℂ) := by
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
    exact_mod_cast (Fintype.card_subtype (fun a : C => g • a = a)).symm
  calc
    (∑ g : G, ∑ a : s, F.fixedPhaseWeight χ g (a : A)) =
        ∑ a : s, ∑ g : G, F.fixedPhaseWeight χ g (a : A) := Finset.sum_comm
    _ = ∑ a : {a : s // F.Compatible (a : A)}, ∑ g : G,
          if g • (a.val : A) = (a.val : A) then (1 : ℂ) else 0 := by
      rw [← Fintype.sum_subtype_add_sum_subtype (fun a : s => F.Compatible (a : A))
        (fun a => ∑ g : G, F.fixedPhaseWeight χ g (a : A))]
      have hzero : (∑ a : {a : s // ¬F.Compatible (a : A)}, ∑ g : G,
          F.fixedPhaseWeight χ g (a.val : A)) = 0 :=
        Finset.sum_eq_zero fun a _ => F.sum_fixedPhaseWeight_of_not_compatible χ hχ a.property
      rw [hzero, add_zero]
      apply Finset.sum_congr rfl
      intro a _
      apply Finset.sum_congr rfl
      intro g _
      by_cases hg : g • (a.val : A) = (a.val : A)
      · simp only [F.fixedPhaseWeight_of_fixed χ hg, a.property g hg,
          AddChar.map_zero_eq_one, ite_eq_left hg]
      · simp only [F.fixedPhaseWeight_of_not_fixed χ hg, ite_eq_right hg]
    _ = ∑ a : C, ∑ g : G, if g • a = a then (1 : ℂ) else 0 := by
      rw [← Equiv.sum_comp e]
      apply Finset.sum_congr rfl
      intro a _
      apply Finset.sum_congr rfl
      intro g _
      have hfix : g • (a : A) = (a : A) ↔ g • a = a :=
        ⟨fun h => Subtype.ext (by exact h), fun h => congrArg Subtype.val h⟩
      change (if g • (a : A) = (a : A) then (1 : ℂ) else 0) = _
      by_cases hg : g • a = a
      · rw [ite_eq_left (hfix.mpr hg), ite_eq_left hg]
      · rw [ite_eq_right (fun h => hg (hfix.mp h)), ite_eq_right hg]
    _ = ∑ g : G, (Fintype.card (MulAction.fixedBy C g) : ℂ) := by
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun g _ => hindicator g
    _ = (F.orbitCount s : ℂ) * (Fintype.card G : ℂ) := by
      rw [← Nat.cast_sum, MulAction.sum_card_fixedBy_eq_card_orbits_mul_card_group, Nat.cast_mul]
      have horbits : Fintype.card (MulAction.orbitRel.Quotient G C) = F.orbitCount s :=
        Fintype.card_eq_nat_card
      rw [horbits]

/-- The complex invariant dimension is the number of compatible frequency orbits. -/
theorem finrank_coefficientInvariants [Fintype G] [Fintype s] (hχ : Function.Injective χ) :
    Module.finrank ℂ (F.coefficientRepresentation χ s).invariants = F.orbitCount s := by
  have h := F.finrank_invariants_eq_average χ s
  rw [F.sum_fixedPhaseWeight_eq_orbitCount_mul_card χ s hχ,
    ← Fintype.card_eq_nat_card] at h
  have hcard : (Fintype.card G : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  rw [mul_comm (F.orbitCount s : ℂ), ← mul_assoc, inv_mul_cancel₀ hcard, one_mul] at h
  exact_mod_cast h

/-- The real coefficient space consists of the invariant coefficients satisfying
the Fourier reality condition under frequency reversal. -/
def realCoefficientInvariants (reverse : s → s) :
    Submodule ℝ (F.coefficientRepresentation χ s).invariants where
  carrier := {f | ∀ a, star (f.val (reverse a)) = f.val a}
  zero_mem' := fun _ => star_zero ℂ
  add_mem' {f g} hf hg := fun a => by
    change star (f.val (reverse a) + g.val (reverse a)) = f.val a + g.val a
    rw [star_add, hf a, hg a]
  smul_mem' r f hf := fun a => by
    change star (r • f.val (reverse a)) = r • f.val a
    rw [star_smul, star_trivial, hf a]

/-- When frequency reversal is equivariant and conjugates the phase factors,
the real invariant dimension is the number of compatible frequency orbits. -/
theorem finrank_realCoefficientInvariants [Fintype G] [Fintype s]
    (hχ : Function.Injective χ) (reverse : s → s)
    (hreverse : Function.Involutive reverse)
    (hcomm : ∀ (g : G) (a : s), reverse (g • a) = g • reverse a)
    (hphase : ∀ (g : G) (a : s),
      χ (F.phase g (reverse a : A)) = star (χ (F.phase g (a : A)))) :
    Module.finrank ℝ (F.realCoefficientInvariants χ s reverse) = F.orbitCount s := by
  let V := (F.coefficientRepresentation χ s).invariants
  let conjugate (f : V) : V :=
    ⟨fun a => star (f.val (reverse a)), fun g => by
      funext a
      change χ (F.phase g ((g⁻¹ • a : s) : A)) * star (f.val (reverse (g⁻¹ • a))) =
        star (f.val (reverse a))
      have he := congrArg star (congrFun (f.property g) (reverse a))
      change star (χ (F.phase g ((g⁻¹ • reverse a : s) : A)) *
        f.val (g⁻¹ • reverse a)) = star (f.val (reverse a)) at he
      simp only [← hcomm, hphase, star_mul, star_star] at he
      exact (mul_comm _ _).trans he⟩
  let : StarAddMonoid V :=
    { star := conjugate
      star_involutive := fun f => by
        apply Subtype.ext
        funext a
        change star (star (f.val (reverse (reverse a)))) = f.val a
        rw [star_star, hreverse a]
      star_add := fun f g => by
        apply Subtype.ext
        funext a
        exact star_add (f.val (reverse a)) (g.val (reverse a)) }
  let : StarModule ℂ V :=
    ⟨fun c f => Subtype.ext (funext fun a => star_smul c (f.val (reverse a)))⟩
  have hreal : F.realCoefficientInvariants χ s reverse = selfAdjoint.submodule ℝ V := by
    ext f
    change (∀ a, star (f.val (reverse a)) = f.val a) ↔ conjugate f = f
    rw [Subtype.ext_iff, funext_iff]
  rw [hreal, MinMax.finrank_selfAdjoint_eq_complex V]
  exact F.finrank_coefficientInvariants χ s hχ

end

end MinMax.FlatTorus.FrequencyPhase
