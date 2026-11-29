import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.RingTheory.RootsOfUnity.Complex
import Mathlib.Topology.Algebra.Polynomial
import Mathlib.Topology.Homeomorph.Quotient

/-!
# Rotation quotients of a complex disk

The power map has exactly the orbits of the roots of unity as its fibers.
Its restriction to a disk models the underlying space of a rotation cone.
-/

namespace MinMax

open Function Metric Set Topology
open scoped ComplexConjugate

theorem complexPow_eq_iff_exists_root (n : ℕ) [NeZero n] (z w : ℂ) :
    z ^ n = w ^ n ↔ ∃ a : rootsOfUnity n ℂ, (a.val : ℂ) * w = z := by
  constructor
  · intro h
    by_cases hw : w = 0
    · subst w
      have hz : z = 0 := by simpa [NeZero.ne n] using h
      exact ⟨1, by simp [hz]⟩
    · have ha : (z / w) ^ n = 1 := by rw [div_pow, h, div_self (pow_ne_zero _ hw)]
      exact ⟨rootsOfUnity.mkOfPowEq (z / w) ha, div_mul_cancel₀ _ hw⟩
  · rintro ⟨a, ha⟩
    rw [← ha, mul_pow, (mem_rootsOfUnity' _ _).mp a.property, one_mul]

private theorem preimage_ball_complexPow (n : ℕ) [NeZero n] {r : ℝ} (hr : 0 ≤ r) :
    (fun z : ℂ => z ^ n) ⁻¹' ball 0 (r ^ n) = ball 0 r := by
  ext z
  simp only [mem_preimage, mem_ball, dist_zero_right, norm_pow]
  exact pow_lt_pow_iff_left₀ (norm_nonneg _) hr (NeZero.ne n)

/-- The power map between open disks is a quotient map. -/
noncomputable def complexDiskPower (n : ℕ) [NeZero n] {r : ℝ} (hr : 0 ≤ r) :
    ball (0 : ℂ) r → ball (0 : ℂ) (r ^ n) :=
  (ball (0 : ℂ) (r ^ n)).restrictPreimage (fun z : ℂ => z ^ n) ∘
    Homeomorph.setCongr (preimage_ball_complexPow n hr).symm

@[simp] theorem complexDiskPower_apply (n : ℕ) [NeZero n] {r : ℝ} (hr : 0 ≤ r)
    (z : ball (0 : ℂ) r) : (complexDiskPower n hr z : ℂ) = (z : ℂ) ^ n := rfl

theorem isQuotientMap_complexDiskPower (n : ℕ) [NeZero n] {r : ℝ} (hr : 0 ≤ r) :
    IsQuotientMap (complexDiskPower n hr) := by
  have hpow : IsQuotientMap (fun z : ℂ => z ^ n) :=
    (isClosedMap_pow ℂ n).isQuotientMap (continuous_id.pow n)
      (fun z => IsAlgClosed.exists_pow_nat_eq z (Nat.pos_of_ne_zero (NeZero.ne n)))
  exact (hpow.restrictPreimage_isOpen isOpen_ball).comp (Homeomorph.isQuotientMap _)

/-- The disk restricted to the closed upper half-plane, including its mirror diameter. -/
def complexHalfDisk (r : ℝ) : Set ℂ := {z | z ∈ ball 0 r ∧ 0 ≤ z.im}

/-- Fold the lower half-plane into the upper half-plane by conjugation. -/
noncomputable def complexFold (z : ℂ) : ℂ := ⟨z.re, |z.im|⟩

theorem complexFold_eq_self (z : ℂ) (hz : 0 ≤ z.im) : complexFold z = z :=
  Complex.ext rfl (abs_of_nonneg hz)

theorem complexFold_eq_conj (z : ℂ) (hz : z.im ≤ 0) : complexFold z = conj z :=
  Complex.ext rfl (abs_of_nonpos hz)

theorem complexFold_eq_iff (z w : ℂ) :
    complexFold z = complexFold w ↔ z = w ∨ z = conj w := by
  rw [Complex.ext_iff]
  change z.re = w.re ∧ |z.im| = |w.im| ↔ _
  rw [abs_eq_abs, and_or_left]
  simp only [Complex.ext_iff, Complex.conj_re, Complex.conj_im]

theorem continuous_complexFold : Continuous complexFold := by
  have h : complexFold = fun z : ℂ => (z.re : ℂ) + ((|z.im| : ℝ) : ℂ) * Complex.I := by
    funext z
    apply Complex.ext <;> simp [complexFold, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im]
  rw [h]
  exact (Complex.continuous_ofReal.comp Complex.continuous_re).add
    ((Complex.continuous_ofReal.comp Complex.continuous_im.abs).mul continuous_const)

/-- The disk modulo conjugation is represented by its upper half-disk. -/
noncomputable def complexDiskFold (r : ℝ) : ball (0 : ℂ) r → complexHalfDisk r :=
  fun z => ⟨complexFold z, by
    constructor
    · rcases le_total 0 z.val.im with hz | hz
      · rw [complexFold_eq_self _ hz]
        exact z.property
      · rw [complexFold_eq_conj _ hz, mem_ball, dist_zero_right, Complex.norm_conj]
        exact mem_ball_zero_iff.mp z.property
    · exact abs_nonneg _⟩

@[simp] theorem complexDiskFold_apply (r : ℝ) (z : ball (0 : ℂ) r) :
    (complexDiskFold r z : ℂ) = complexFold z := rfl

theorem isQuotientMap_complexDiskFold (r : ℝ) : IsQuotientMap (complexDiskFold r) := by
  let i (z : complexHalfDisk r) : ball (0 : ℂ) r := ⟨z, z.property.1⟩
  have hi : Continuous i := continuous_subtype_val.subtype_mk _
  have hf : Continuous (complexDiskFold r) := (continuous_complexFold.comp continuous_subtype_val).subtype_mk _
  exact .of_inverse hi hf fun z => Subtype.ext (complexFold_eq_self z z.property.2)

/-- A quotient map identifies its target with the quotient by an explicitly
given setoid, provided the classes are exactly its fibers. -/
noncomputable def homeomorphOfQuotientMapFibers {X Y : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] (s : Setoid X) {f : X → Y} (hf : IsQuotientMap f)
    (h : ∀ x y, s x y ↔ f x = f y) : Quotient s ≃ₜ Y := by
  let g : Quotient s → Y := Quotient.lift f (fun x y hxy => (h x y).mp hxy)
  have hg : Bijective g := by
    constructor
    · intro u v
      induction u using Quotient.inductionOn' with
      | h u =>
        induction v using Quotient.inductionOn' with
        | h v => exact fun he => Quotient.sound' ((h u v).mpr he)
    · intro y
      obtain ⟨x, hx⟩ := hf.surjective y
      exact ⟨Quotient.mk' x, hx⟩
  let e := Equiv.ofBijective g hg
  refine ⟨e, isQuotientMap_quotient_mk'.continuous_iff.mpr hf.continuous,
    hf.continuous_iff.mpr ?_⟩
  have he : e.symm ∘ f = @Quotient.mk' X s := by
    funext x
    exact e.symm_apply_apply (Quotient.mk' x)
  change Continuous (e.symm ∘ f)
  rw [he]
  exact continuous_quotient_mk'

end MinMax
