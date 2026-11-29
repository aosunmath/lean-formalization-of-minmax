import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul

/-!
# Regular equations covering a polynomial zero set

At a zero of a nonzero real polynomial, an iterated partial derivative
vanishes with some first partial derivative nonzero. Consequently the whole
zero set is covered by the regular loci of a countable family of polynomials.
-/

namespace MinMax

open MvPolynomial Set
open scoped ContDiff

variable {ι : Type*}

/-- Differentiate successively in the directions specified by the list. -/
noncomputable def iteratedPartial : List ι → MvPolynomial ι ℝ → MvPolynomial ι ℝ
  | [], f => f
  | i :: rest, f => iteratedPartial rest (pderiv i f)

private theorem totalDegree_pderiv_lt (f : MvPolynomial ι ℝ) (i : ι) (h : pderiv i f ≠ 0) :
    (pderiv i f).totalDegree < f.totalDegree := by
  classical
  obtain ⟨m, hm, hmax⟩ := Finset.exists_mem_eq_sup _ (support_nonempty.mpr h)
    (fun m => Multiset.card (Finsupp.toMultiset m))
  have hm' : m + Finsupp.single i 1 ∈ f.support := by
    have hc := mem_support_iff.mp hm
    rw [coeff_pderiv] at hc
    exact mem_support_iff.mpr (fun hz => hc (by simp [hz]))
  have hdeg := Finset.le_sup (f := fun m => Multiset.card (Finsupp.toMultiset m)) hm'
  rw [Finsupp.toMultiset_add, Finsupp.toMultiset_single, one_nsmul,
    Multiset.card_add, Multiset.card_singleton, ← hmax, ← totalDegree_eq, ← totalDegree_eq] at hdeg
  exact hdeg

private theorem exists_pderiv_ne_zero_of_totalDegree_pos (f : MvPolynomial ι ℝ)
    (h : 0 < f.totalDegree) : ∃ i, pderiv i f ≠ 0 := by
  classical
  have hf : f ≠ 0 := by
    rintro rfl
    simp at h
  obtain ⟨m, hm, hmax⟩ := Finset.exists_mem_eq_sup _ (support_nonempty.mpr hf)
    (fun m => Multiset.card (Finsupp.toMultiset m))
  have hm₀ : m ≠ 0 := by
    intro hz
    rw [totalDegree_eq, hmax, hz] at h
    simp at h
  obtain ⟨i, hi⟩ := Finsupp.support_nonempty_iff.mpr hm₀
  let d := m - Finsupp.single i 1
  have hd : d + Finsupp.single i 1 = m :=
    tsub_add_cancel_of_le (Finsupp.single_le_iff.mpr
      (Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp hi)))
  refine ⟨i, fun hzero => ?_⟩
  have hz : (pderiv i f).coeff d = 0 := by simp [hzero]
  rw [coeff_pderiv, hd] at hz
  have hcast : ((d i : ℝ) + 1) ≠ 0 := by positivity
  exact (mem_support_iff.mp hm) ((mul_eq_zero.mp hz).resolve_right hcast)

/-- Each zero is a regular zero of some iterated partial derivative. -/
theorem exists_regular_iteratedPartial (f : MvPolynomial ι ℝ) (h₀ : f ≠ 0)
    (x : ι → ℝ) (hx : eval x f = 0) :
    ∃ (steps : List ι) (i : ι), eval x (iteratedPartial steps f) = 0 ∧
      eval x (pderiv i (iteratedPartial steps f)) ≠ 0 := by
  classical
  by_cases h : ∃ i, eval x (pderiv i f) ≠ 0
  · obtain ⟨i, hi⟩ := h
    exact ⟨[], i, hx, hi⟩
  have hdegree : 0 < f.totalDegree := by
    by_contra! hn
    have heq := totalDegree_eq_zero_iff_eq_C.mp (Nat.eq_zero_of_le_zero hn)
    have hcoeff : f.coeff 0 = 0 := by
      conv_lhs at hx => rw [heq]
      simpa only [eval_C] using hx
    exact h₀ (by rw [heq, hcoeff, map_zero])
  obtain ⟨i, hi⟩ := exists_pderiv_ne_zero_of_totalDegree_pos f hdegree
  have hix : eval x (pderiv i f) = 0 := by
    by_contra! hix
    exact h ⟨i, hix⟩
  obtain ⟨steps, j, hj, hj'⟩ := exists_regular_iteratedPartial (pderiv i f) hi x hix
  exact ⟨i :: steps, j, hj, hj'⟩
termination_by f.totalDegree
decreasing_by exact totalDegree_pderiv_lt f i hi

/-- Evaluating a polynomial at smooth coordinate functions is smooth. -/
theorem contDiff_eval_coordinates {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {n : ℕ∞ω} (f : MvPolynomial ι ℝ) (g : ι → E → ℝ)
    (hg : ∀ i, ContDiff ℝ n (g i)) :
    ContDiff ℝ n (fun x => eval (fun i => g i x) f) := by
  induction f using MvPolynomial.induction_on with
  | C c => simpa only [eval_C] using (contDiff_const : ContDiff ℝ n (fun _ : E => c))
  | add p q hp hq => simpa only [map_add] using hp.add hq
  | mul_X p i hp => simpa only [map_mul, eval_X] using hp.mul (hg i)

/-- The derivative obtained by varying one coordinate evaluates the formal
partial derivative. -/
theorem hasDerivAt_eval_update (f : MvPolynomial ι ℝ) [DecidableEq ι]
    (x : ι → ℝ) (i : ι) (t : ℝ) :
    HasDerivAt (fun s => eval (Function.update x i s) f)
      (eval (Function.update x i t) (pderiv i f)) t := by
  have hvar (j : ι) :
      HasDerivAt (fun s => Function.update x i s j)
        (eval (Function.update x i t) (pderiv i (X j : MvPolynomial ι ℝ))) t := by
    by_cases h : j = i
    · subst j
      simpa only [Function.update_self, pderiv_X_self, map_one] using hasDerivAt_id' t
    · simpa only [Function.update_of_ne h, pderiv_X_of_ne h, map_zero] using hasDerivAt_const t (x j)
  induction f using MvPolynomial.induction_on with
  | C c => simpa only [eval_C, pderiv_C, map_zero] using hasDerivAt_const t c
  | add p q hp hq => simpa only [map_add] using HasDerivAt.fun_add hp hq
  | mul_X p j hp =>
    simpa only [pderiv_mul, map_add, map_mul, eval_X, add_comm] using hp.fun_mul (hvar j)

/-- The zero set lies in the union of the regular loci of the iterated partial
derivatives. When the variable set is finite this is a countable union. -/
theorem zeroSet_subset_iUnion_regular_iteratedPartial (f : MvPolynomial ι ℝ) (h₀ : f ≠ 0) :
    {x : ι → ℝ | eval x f = 0} ⊆
      ⋃ (steps : List ι) (i : ι), {x | eval x (iteratedPartial steps f) = 0 ∧
        eval x (pderiv i (iteratedPartial steps f)) ≠ 0} := by
  intro x hx
  obtain ⟨steps, i, h1, h2⟩ := exists_regular_iteratedPartial f h₀ x hx
  exact mem_iUnion.mpr ⟨steps, mem_iUnion.mpr ⟨i, h1, h2⟩⟩

end MinMax
