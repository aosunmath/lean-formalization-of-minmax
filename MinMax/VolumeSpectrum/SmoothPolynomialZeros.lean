import MinMax.VolumeSpectrum.PolynomialFibers
import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.ContDiff.Polynomial
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.Deriv.Prod

/-!
# Smooth planar polynomial zero sets away from finitely many points

The fibers away from the exceptional first coordinates have a simple-root
equation. On each exceptional fiber, divide out its vertical factor. Away
from the finitely many roots of the residual specialization, the zero set
is either empty or locally the vertical line.
-/

namespace MinMax

open Polynomial Set Filter
open scoped Polynomial Topology

/-- Evaluate the coefficients at the first coordinate and the resulting
polynomial at the second coordinate. -/
noncomputable def evaluatePolynomialPair (P : (ℝ[X])[X]) (x : ℝ × ℝ) : ℝ :=
  (P.map (evalRingHom x.1)).eval x.2

theorem contDiff_evaluatePolynomialPair {n : WithTop ENat} (P : (ℝ[X])[X]) :
    ContDiff ℝ n (evaluatePolynomialPair P) := by
  induction P using Polynomial.induction_on' with
  | add P Q hP hQ =>
    change ContDiff ℝ n (fun x : ℝ × ℝ => ((P + Q).map (evalRingHom x.1)).eval x.2)
    simp only [Polynomial.map_add, eval_add]
    exact hP.add hQ
  | monomial k p =>
    change ContDiff ℝ n (fun x : ℝ × ℝ => ((monomial k p).map (evalRingHom x.1)).eval x.2)
    simp only [Polynomial.map_monomial, eval_monomial, coe_evalRingHom]
    have hp : ContDiff ℝ n (fun t : ℝ => p.eval t) := by
      simpa only [coe_aeval_eq_eval] using p.contDiff_aeval (𝕜 := ℝ) n
    exact (hp.comp contDiff_fst).mul (contDiff_snd.pow k)

theorem fderiv_evaluatePolynomialPair_snd (P : (ℝ[X])[X]) (x : ℝ × ℝ) :
    fderiv ℝ (evaluatePolynomialPair P) x (0, 1) =
      (P.map (evalRingHom x.1)).derivative.eval x.2 := by
  have hd := ((contDiff_evaluatePolynomialPair (n := 1) P).differentiable one_ne_zero x).hasFDerivAt
  have hpair : HasDerivAt (fun y : ℝ => (x.1, y)) (0, 1) x.2 :=
    (hasDerivAt_const x.2 x.1).prodMk (hasDerivAt_id' x.2)
  have hcalc := hd.comp_hasDerivAt x.2 hpair
  change HasDerivAt (fun y : ℝ => (P.map (evalRingHom x.1)).eval y)
    (fderiv ℝ (evaluatePolynomialPair P) x (0, 1)) x.2 at hcalc
  exact hcalc.unique ((P.map (evalRingHom x.1)).hasDerivAt x.2)

/-- Away from finitely many points, the zeros of a nonzero bivariate polynomial
have a local continuously differentiable defining equation with nonzero derivative. -/
theorem exists_regularEquation_off_finite_polynomialZeros (P : (ℝ[X])[X]) (hP : P ≠ 0) :
    ∃ bad : Set (ℝ × ℝ), bad.Finite ∧ ∀ x ∉ bad, evaluatePolynomialPair P x = 0 →
      ∃ F : ℝ × ℝ → ℝ, (∀ n : WithTop ENat, ContDiff ℝ n F) ∧ F x = 0 ∧
        (fderiv ℝ F x (1, 0) ≠ 0 ∨ fderiv ℝ F x (0, 1) ≠ 0) ∧
        ∀ᶠ y in 𝓝 x, evaluatePolynomialPair P y = 0 ↔ F y = 0 := by
  classical
  obtain ⟨Q, exceptional, hfin, hsimple⟩ := exists_polynomial_simpleFiberRoots P hP
  have hfactor (a : exceptional) := exists_polynomial_remove_fiber_factor P hP a.val
  choose m R hR hnonzero using hfactor
  let E (a : exceptional) := (fun y : ℝ => (a.val, y)) ''
    {y : ℝ | ((R a).map (evalRingHom a.val)).eval y = 0}
  let bad := ⋃ a : exceptional, E a
  let _ : Finite exceptional := hfin.to_subtype
  have hbad : bad.Finite := finite_iUnion fun a =>
    (finite_setOfPred_isRoot (hnonzero a)).image _
  refine ⟨bad, hbad, fun x hx hx₀ => ?_⟩
  by_cases ha : x.1 ∈ exceptional
  · let a : exceptional := ⟨x.1, ha⟩
    have hRne : evaluatePolynomialPair (R a) x ≠ 0 := by
      intro hz
      apply hx
      exact mem_iUnion.mpr ⟨a, x.2, hz, rfl⟩
    have h_eval (y : ℝ × ℝ) :
        evaluatePolynomialPair P y = (y.1 - x.1) ^ m a * evaluatePolynomialPair (R a) y := by
      rw [hR a]
      simp [evaluatePolynomialPair, a, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_C]
    have hma : m a ≠ 0 := by
      intro he
      exact hRne (by simpa [h_eval, he] using hx₀)
    let F : ℝ × ℝ → ℝ := fun y => y.1 - x.1
    have hF (n : WithTop ENat) : ContDiff ℝ n F := contDiff_fst.sub contDiff_const
    refine ⟨F, hF, sub_self _, Or.inl ?_, ?_⟩
    · have hd := (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.sub_const x.1 (x := x)
      rw [show fderiv ℝ F x = ContinuousLinearMap.fst ℝ ℝ ℝ from hd.fderiv]
      exact one_ne_zero
    · have hnear : ∀ᶠ y in 𝓝 x, evaluatePolynomialPair (R a) y ≠ 0 :=
        (contDiff_evaluatePolynomialPair (n := 0) (R a)).continuous.continuousAt.eventually_ne hRne
      filter_upwards [hnear] with y hy
      rw [h_eval, mul_eq_zero, or_iff_left hy, pow_eq_zero_iff hma]
  · have hQ := (hsimple x.1 ha x.2).1.mp hx₀
    refine ⟨evaluatePolynomialPair Q, fun _ => contDiff_evaluatePolynomialPair Q, hQ, Or.inr ?_, ?_⟩
    · rw [fderiv_evaluatePolynomialPair_snd]
      exact (hsimple x.1 ha x.2).2 hQ
    · have hnear : ∀ᶠ y : ℝ × ℝ in 𝓝 x, y.1 ∉ exceptional :=
        (hfin.isClosed.isOpen_compl.preimage continuous_fst).mem_nhds ha
      filter_upwards [hnear] with y hy
      exact (hsimple y.1 hy y.2).1

/-- The regular defining equations also apply to polynomials indexed by `Fin 2`. -/
theorem exists_regularEquation_off_finite_mvPolynomialZeros
    (P : MvPolynomial (Fin 2) ℝ) (hP : P ≠ 0) :
    ∃ bad : Set (ℝ × ℝ), bad.Finite ∧ ∀ x ∉ bad, MvPolynomial.eval ![x.1, x.2] P = 0 →
      ∃ F : ℝ × ℝ → ℝ, (∀ n : WithTop ENat, ContDiff ℝ n F) ∧ F x = 0 ∧
        (fderiv ℝ F x (1, 0) ≠ 0 ∨ fderiv ℝ F x (0, 1) ≠ 0) ∧
        ∀ᶠ y in 𝓝 x, MvPolynomial.eval ![y.1, y.2] P = 0 ↔ F y = 0 := by
  let e := MvPolynomial.uniqueAlgEquiv ℝ (Fin 1)
  let Q := (MvPolynomial.finSuccEquiv ℝ 1 P).map e.toRingHom
  have hQ : Q ≠ 0 := fun h => hP ((MvPolynomial.finSuccEquiv ℝ 1).injective (by
    apply Polynomial.map_injective e.toRingHom e.injective
    change Q = Polynomial.map e.toRingHom (MvPolynomial.finSuccEquiv ℝ 1 0)
    rw [map_zero, Polynomial.map_zero]
    exact h))
  have hcomp (y : ℝ) : (evalRingHom y).comp e.toRingHom = MvPolynomial.eval (fun _ => y) := by
    apply RingHom.ext
    intro p
    change (e p).eval y = MvPolynomial.eval (fun _ => y) p
    simpa [e, Polynomial.eval₂_id, MvPolynomial.eval₂_id] using
      (MvPolynomial.eval₂_const_uniqueAlgEquiv (f := p) (φ := RingHom.id ℝ) (a := y))
  have heval (x : ℝ × ℝ) :
      MvPolynomial.eval ![x.1, x.2] P = evaluatePolynomialPair Q x.swap := by
    have hvec : ![x.1, x.2] = Fin.cons x.1 (fun _ : Fin 1 => x.2) := by
      funext i
      fin_cases i <;> rfl
    rw [hvec, MvPolynomial.eval_eq_eval_mv_eval']
    unfold evaluatePolynomialPair Q
    rw [Polynomial.map_map, Prod.fst_swap, Prod.snd_swap, hcomp]
  obtain ⟨bad, hbad, hlocal⟩ := exists_regularEquation_off_finite_polynomialZeros Q hQ
  let S := (LinearIsometryEquiv.prodComm ℝ ℝ ℝ).toContinuousLinearEquiv
  refine ⟨Prod.swap ⁻¹' bad, hbad.preimage Prod.swap_injective.injOn, fun x hx hz => ?_⟩
  obtain ⟨F, hF, hF₀, hderiv, hnear⟩ := hlocal x.swap hx ((heval x).symm.trans hz)
  have hcalc : fderiv ℝ (F ∘ S) x = (fderiv ℝ F x.swap).comp S.toContinuousLinearMap :=
    ((((hF 1).differentiable one_ne_zero x.swap).hasFDerivAt).comp x
      S.toContinuousLinearMap.hasFDerivAt).fderiv
  refine ⟨F ∘ S, fun n => (hF n).comp S.toContinuousLinearMap.contDiff, hF₀, ?_, ?_⟩
  · rw [hcalc]
    exact hderiv.symm
  · have htend : Tendsto S (𝓝 x) (𝓝 x.swap) := S.continuous.continuousAt
    filter_upwards [htend.eventually hnear] with y hy
    exact (congrArg (· = 0) (heval y)).to_iff.trans hy

end MinMax
