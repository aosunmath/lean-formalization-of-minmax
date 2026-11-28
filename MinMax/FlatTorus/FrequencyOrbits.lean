import Mathlib.GroupTheory.GroupAction.SubMulAction
import Mathlib.SetTheory.Cardinal.Finite

/-!
# Compatibility of affine Fourier frequencies

An affine action on Fourier modes has a permutation of frequencies and an
additive phase. The phase of a stabilizer element must vanish for a frequency
to contribute to the invariant space. In the torus application the phases
take values in the additive circle ℝ/ℤ.
-/

namespace MinMax.FlatTorus

/-- Phase of an action on a family of modes, written in additive notation. -/
structure FrequencyPhase (G A B : Type*) [Group G] [MulAction G A] [AddGroup B] where
  phase : G → A → B
  phase_mul (g h : G) (a : A) : phase (g * h) a = phase g (h • a) + phase h a

namespace FrequencyPhase

variable {G A B : Type*} [Group G] [MulAction G A] [AddGroup B]
variable (F : FrequencyPhase G A B)

/-- A frequency is compatible when its stabilizer acts with zero phase. -/
def Compatible (a : A) : Prop :=
  ∀ g : G, g • a = a → F.phase g a = 0

theorem compatible_smul {a : A} (ha : F.Compatible a) (h : G) :
    F.Compatible (h • a) := by
  intro g hg
  let k := h⁻¹ * (g * h)
  have hk : k • a = a := by
    simp [k, mul_smul, hg]
  have hmul : h * k = g * h := by
    simp [k, ← mul_assoc]
  have heq := F.phase_mul g h a
  rw [← hmul, F.phase_mul h k a, hk, ha k hk, add_zero] at heq
  exact add_right_cancel (heq.symm.trans (zero_add (F.phase h a)).symm)

/-- The compatible frequencies in an invariant finite set form a subaction. -/
def compatibleFrequencies (s : SubMulAction G A) : SubMulAction G A where
  carrier := {a | a ∈ s ∧ F.Compatible a}
  smul_mem' g _ ha := ⟨s.smul_mem g ha.1, F.compatible_smul ha.2 g⟩

/-- The number of orbits of compatible frequencies in a finite invariant set. -/
noncomputable def orbitCount (s : SubMulAction G A) [Finite s] : ℕ :=
  Nat.card (MulAction.orbitRel.Quotient G (F.compatibleFrequencies s))

end FrequencyPhase
end MinMax.FlatTorus
