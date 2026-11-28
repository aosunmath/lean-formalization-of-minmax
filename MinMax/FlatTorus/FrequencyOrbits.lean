import Mathlib.Data.Set.Card
import Mathlib.Data.Set.Finite.Range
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

@[simp] theorem phase_one (a : A) : F.phase 1 a = 0 := by
  have h := F.phase_mul 1 1 a
  simp only [one_mul, one_smul] at h
  exact add_left_cancel (h.symm.trans (add_zero (F.phase 1 a)).symm)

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

theorem compatible_neg_iff [InvolutiveNeg A]
    (smul_neg : ∀ (g : G) (a : A), g • (-a) = -(g • a))
    (phase_neg : ∀ (g : G) (a : A), F.phase g (-a) = -F.phase g a) (a : A) :
    F.Compatible (-a) ↔ F.Compatible a := by
  have preserve (x : A) (hx : F.Compatible x) : F.Compatible (-x) := by
    intro g hg
    rw [smul_neg, neg_inj] at hg
    rw [phase_neg, hx g hg, neg_zero]
  exact ⟨fun h => by simpa only [neg_neg] using preserve (-a) h, preserve a⟩

/-- The compatible frequencies in an invariant finite set form a subaction. -/
def compatibleFrequencies (s : SubMulAction G A) : SubMulAction G A where
  carrier := {a | a ∈ s ∧ F.Compatible a}
  smul_mem' g _ ha := ⟨s.smul_mem g ha.1, F.compatible_smul ha.2 g⟩

/-- The number of orbits of compatible frequencies in a finite invariant set. -/
noncomputable def orbitCount (s : SubMulAction G A) [Finite s] : ℕ :=
  Nat.card (MulAction.orbitRel.Quotient G (F.compatibleFrequencies s))

/-- The ambient orbit classes that are represented by compatible points of a subaction. -/
def compatibleOrbitClasses (s : SubMulAction G A) : Set (MulAction.orbitRel.Quotient G A) :=
  Set.range fun a : F.compatibleFrequencies s => Quotient.mk'' (a : A)

theorem finite_compatibleOrbitClasses (s : SubMulAction G A) [Finite s] :
    (F.compatibleOrbitClasses s).Finite := by
  let : Finite (F.compatibleFrequencies s) := Finite.of_injective
    (fun a => (⟨a.val, a.property.1⟩ : s)) (fun _ _ h =>
      Subtype.ext (congrArg (fun z : s => z.val) h))
  exact Set.finite_range _

theorem orbitCount_eq_ncard (s : SubMulAction G A) [Finite s] :
    F.orbitCount s = (F.compatibleOrbitClasses s).ncard := by
  let lift : MulAction.orbitRel.Quotient G (F.compatibleFrequencies s) →
      MulAction.orbitRel.Quotient G A :=
    Quotient.map' Subtype.val fun _ _ ⟨g, hg⟩ => ⟨g, congrArg Subtype.val hg⟩
  have hinj : Function.Injective lift := by
    intro x y
    refine Quotient.inductionOn₂' x y fun a b h => ?_
    change (Quotient.mk'' (a : A) : MulAction.orbitRel.Quotient G A) = Quotient.mk'' (b : A) at h
    obtain ⟨g, hg⟩ := Quotient.exact h
    exact Quotient.sound ⟨g, Subtype.ext hg⟩
  have hrange : Set.range lift = F.compatibleOrbitClasses s :=
    (Quotient.mk''_surjective.range_comp lift).symm
  rw [← hrange, Set.ncard_range_of_injective hinj]
  rfl

/-- An orbit class belongs to the orbit set precisely when the point itself is
compatible and belongs to the subaction. -/
theorem mk_mem_compatibleOrbitClasses_iff (s : SubMulAction G A) (a : A) :
    (Quotient.mk'' a : MulAction.orbitRel.Quotient G A) ∈ F.compatibleOrbitClasses s ↔
      a ∈ s ∧ F.Compatible a := by
  constructor
  · rintro ⟨b, hb⟩
    obtain ⟨g, hg⟩ := Quotient.exact hb.symm
    rw [← hg]
    exact ⟨s.smul_mem g b.property.1, F.compatible_smul b.property.2 g⟩
  · intro ha
    exact ⟨⟨a, ha⟩, rfl⟩

/-- Each distinct compatible orbit represented outside the smaller subaction
contributes one to the orbit-count increase. -/
theorem orbitCount_add_le_of_new_orbits (s t : SubMulAction G A) [Finite s] [Finite t]
    (hst : s ≤ t) {n : ℕ} (a : Fin n → A) (hat : ∀ i, a i ∈ t)
    (has : ∀ i, a i ∉ s) (hc : ∀ i, F.Compatible (a i))
    (hdistinct : Function.Injective (fun i =>
      (Quotient.mk'' (a i) : MulAction.orbitRel.Quotient G A))) :
    F.orbitCount s + n ≤ F.orbitCount t := by
  let new := Set.range (fun i => (Quotient.mk'' (a i) : MulAction.orbitRel.Quotient G A))
  have hdisjoint : Disjoint (F.compatibleOrbitClasses s) new := by
    rw [Set.disjoint_left]
    rintro _ hx ⟨i, rfl⟩
    exact has i ((F.mk_mem_compatibleOrbitClasses_iff s (a i)).mp hx).1
  have hsub : F.compatibleOrbitClasses s ∪ new ⊆ F.compatibleOrbitClasses t := by
    rintro _ (⟨b, rfl⟩ | ⟨i, rfl⟩)
    · exact (F.mk_mem_compatibleOrbitClasses_iff t b.val).mpr ⟨hst b.property.1, b.property.2⟩
    · exact (F.mk_mem_compatibleOrbitClasses_iff t (a i)).mpr ⟨hat i, hc i⟩
  have hcard := Set.ncard_le_ncard hsub (F.finite_compatibleOrbitClasses t)
  rw [Set.ncard_union_eq hdisjoint (F.finite_compatibleOrbitClasses s) (Set.finite_range _),
    Set.ncard_range_of_injective hdistinct, Nat.card_fin, ← F.orbitCount_eq_ncard s,
    ← F.orbitCount_eq_ncard t] at hcard
  exact hcard

end FrequencyPhase
end MinMax.FlatTorus
