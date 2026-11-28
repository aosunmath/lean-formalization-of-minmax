import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Data.Set.Card

/-!
# Counting zeros of a trigonometric sum

After multiplication by a character, a sum with integer frequencies in
`[a, b]` is an ordinary polynomial of degree at most `b - a` in the
unit-circle variable. The zeros are counted on the parameter circle.
-/

namespace MinMax.FlatTorus

/-- A finite linear combination of integer-frequency characters on the unit parameter circle. -/
noncomputable def trigonometricSum {ι : Type*} (terms : Finset ι)
    (frequency : ι → ℤ) (coeff : ι → ℂ)
    (t : AddCircle (1 : ℝ)) : ℂ :=
  ∑ i ∈ terms, coeff i * (AddCircle.toCircle t : ℂ) ^ frequency i

open Polynomial in
/-- A nonzero trigonometric sum has at most `b - a` distinct zeros on the
parameter circle when all its frequencies lie in `[a, b]`. -/
theorem trigonometricSum_zero_bound {ι : Type*} (terms : Finset ι)
    (frequency : ι → ℤ) (coeff : ι → ℂ)
    {a b : ℤ} (hfreq : ∀ i ∈ terms, a ≤ frequency i ∧ frequency i ≤ b)
    (hnonzero : ∃ t, trigonometricSum terms frequency coeff t ≠ 0) :
    {t | trigonometricSum terms frequency coeff t = 0}.Finite ∧
      {t | trigonometricSum terms frequency coeff t = 0}.ncard ≤ (b - a).toNat := by
  classical
  let e : AddCircle (1 : ℝ) → ℂ := fun t => AddCircle.toCircle t
  have he (t : AddCircle (1 : ℝ)) : e t ≠ 0 := (AddCircle.toCircle t).coe_ne_zero
  let poly : Polynomial ℂ := ∑ i ∈ terms, C (coeff i) * X ^ (frequency i - a).toNat
  have hdegree : poly.natDegree ≤ (b - a).toNat := by
    apply natDegree_sum_le_of_forall_le
    intro i hi
    exact (natDegree_C_mul_X_pow_le _ _).trans (by have := (hfreq i hi).2; omega)
  have heval (t : AddCircle (1 : ℝ)) :
      poly.eval (e t) = e t ^ (-a) * trigonometricSum terms frequency coeff t := by
    simp only [poly, eval_finsetSum, eval_mul, eval_C, eval_pow, eval_X,
      trigonometricSum, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i hi
    have hpow : (e t) ^ (frequency i - a).toNat = (e t) ^ frequency i * (e t) ^ (-a) := by
      rw [← zpow_natCast, Int.toNat_of_nonneg (sub_nonneg.mpr (hfreq i hi).1),
        sub_eq_add_neg, zpow_add₀ (he t)]
    change coeff i * (e t) ^ (frequency i - a).toNat = (e t) ^ (-a) * (coeff i * (e t) ^ frequency i)
    rw [hpow]
    ac_rfl
  obtain ⟨t₀, ht₀⟩ := hnonzero
  have hpoly : poly ≠ 0 := by
    intro h
    have hz := heval t₀
    rw [h, eval_zero] at hz
    exact (mul_ne_zero (zpow_ne_zero _ (he t₀)) ht₀) hz.symm
  let roots : Set ℂ := ↑poly.roots.toFinset
  have hroots : roots.Finite := Finset.finite_toSet _
  have hinj : Function.Injective e :=
    Subtype.val_injective.comp (AddCircle.injective_toCircle one_ne_zero)
  have hmaps : Set.MapsTo e {t | trigonometricSum terms frequency coeff t = 0} roots := by
    intro t ht
    apply Multiset.mem_toFinset.mpr
    apply (mem_roots hpoly).mpr
    change poly.eval (e t) = 0
    change trigonometricSum terms frequency coeff t = 0 at ht
    rw [heval, ht, mul_zero]
  refine ⟨hroots.of_injOn hmaps hinj.injOn, ?_⟩
  calc
    {t | trigonometricSum terms frequency coeff t = 0}.ncard ≤ roots.ncard :=
      Set.ncard_le_ncard_of_injOn e hmaps hinj.injOn hroots
    _ = poly.roots.toFinset.card := Set.ncard_coe_finset _
    _ ≤ poly.roots.card := Multiset.toFinset_card_le _
    _ ≤ poly.natDegree := card_roots' poly
    _ ≤ (b - a).toNat := hdegree

end MinMax.FlatTorus
