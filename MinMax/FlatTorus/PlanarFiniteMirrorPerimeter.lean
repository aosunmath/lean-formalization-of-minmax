import MinMax.FlatTorus.PlanarBoundaryMeasure
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Finite perimeter across planar mirror arrangements

This module isolates the analytic passage from distributional variation bounds
for tests supported away from a planar singular set to a full variation bound.
The input is a sequence of smooth cutoffs which vanish near the singular set,
converge almost everywhere to one, and have uniformly controlled derivative
errors.  A finite union of affine mirror lines is the intended application.

## Main results

* `planarVariationBound_of_away_cutoffs` extends an off-singular-set test bound
  to all compactly supported smooth tests.
* `exists_planarDensityBoundary_of_away_cutoffs` produces the resulting finite
  plane-valued boundary measure.
-/

namespace MinMax.FlatTorus

open Filter MeasureTheory Set Topology

/-- A scalar test vanishes near a set if it is eventually zero in the
neighbourhood filter of each point of the set. -/
def VanishesNearSet (f : Plane → ℝ) (s : Set Plane) : Prop :=
  ∀ x ∈ s, f =ᶠ[𝓝 x] fun _ => 0

/-- A planar variation bound tested only by compactly supported smooth
functions which vanish near a prescribed singular set. -/
def PlanarVariationBoundAway (u : Plane → ℝ) (s : Set Plane) (B : ℝ) : Prop :=
  ∀ ψ : Plane → ℝ, ContDiff ℝ 1 ψ → HasCompactSupport ψ → (∀ x, |ψ x| ≤ 1) →
    VanishesNearSet ψ s → ∀ v : Plane,
      |∫ x, u x * fderiv ℝ ψ x v| ≤ B * ‖v‖

/-- A finite product vanishes near the union of the sets near which its
individual factors vanish. -/
theorem vanishesNearSet_finset_prod {ι : Type*} [Fintype ι] [DecidableEq ι]
    (f : ι → Plane → ℝ) (s : ι → Set Plane)
    (hf : ∀ i, VanishesNearSet (f i) (s i)) :
    VanishesNearSet (fun x => ∏ i, f i x) (⋃ i, s i) := by
  intro x hx
  simp only [mem_iUnion] at hx
  obtain ⟨i, hi⟩ := hx
  filter_upwards [hf i x hi] with y hy
  exact Finset.prod_eq_zero (Finset.mem_univ i) hy

/-- Pointwise convergence of finitely many cutoff factors to one gives
pointwise convergence of their product to one. -/
theorem tendsto_finset_prod_one {ι : Type*} [Fintype ι]
    (f : ι → ℕ → Plane → ℝ) {x : Plane}
    (hf : ∀ i, Tendsto (fun n => f i n x) atTop (𝓝 1)) :
    Tendsto (fun n => ∏ i, f i n x) atTop (𝓝 1) := by
  simpa only [Finset.prod_const_one] using
    (tendsto_finsetProd (Finset.univ : Finset ι) fun i _ => hf i)

private theorem integrable_l1_mul_continuous_of_hasCompactSupport
    (u : Lp ℝ 1 (volume : Measure Plane)) {f : Plane → ℝ}
    (hf : Continuous f) (hfS : HasCompactSupport f) :
    Integrable (fun x => u x * f x) volume := by
  obtain ⟨C, hC⟩ := hfS.exists_bound_of_continuous hf
  exact (L1.integrable_coeFn u).mul_bdd hf.aestronglyMeasurable (Eventually.of_forall hC)

set_option maxHeartbeats 800000 in
/-- The derivative error of a product of finitely many `[0,1]`-bounded
cutoffs is bounded by the sum of the single-factor derivative errors. -/
theorem integral_fderiv_finset_prod_cutoff_le
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (u : Lp ℝ 1 (volume : Measure Plane)) (χ : ι → ℕ → Plane → ℝ)
    (E : ι → ℝ) (hχDiff : ∀ i n, ContDiff ℝ 1 (χ i n))
    (hχBound : ∀ i n x, |χ i n x| ≤ 1)
    (hError : ∀ i n (ψ : Plane → ℝ), ContDiff ℝ 1 ψ → HasCompactSupport ψ →
      (∀ x, |ψ x| ≤ 1) → ∀ v : Plane,
        |∫ x, u x * ψ x * fderiv ℝ (χ i n) x v| ≤ E i * ‖v‖)
    (n : ℕ) (ψ : Plane → ℝ) (hψ : ContDiff ℝ 1 ψ)
    (hψS : HasCompactSupport ψ) (hψBound : ∀ x, |ψ x| ≤ 1) (v : Plane) :
    |∫ x, u x * ψ x * fderiv ℝ (fun y => ∏ i, χ i n y) x v| ≤
      (∑ i, E i) * ‖v‖ := by
  let c (i : ι) (x : Plane) := ∏ j ∈ (Finset.univ.erase i), χ j n x
  let φ (i : ι) (x : Plane) := ψ x * c i x
  have hcDiff (i : ι) : ContDiff ℝ 1 (c i) := by
    exact contDiff_prod fun j hj => hχDiff j n
  have hφDiff (i : ι) : ContDiff ℝ 1 (φ i) := hψ.mul (hcDiff i)
  have hφS (i : ι) : HasCompactSupport (φ i) := hψS.mul_right
  have hcBound (i : ι) (x : Plane) : |c i x| ≤ 1 := by
    rw [← Real.norm_eq_abs]
    calc
      ‖∏ j ∈ (Finset.univ.erase i), χ j n x‖ ≤
          ∏ j ∈ (Finset.univ.erase i), ‖χ j n x‖ :=
        Finset.norm_prod_le _ _
      _ ≤ 1 := Finset.prod_le_one₀ (fun _ _ => norm_nonneg _)
        fun j _ => by simpa only [Real.norm_eq_abs] using hχBound j n x
  have hφBound (i : ι) (x : Plane) : |φ i x| ≤ 1 := by
    rw [abs_mul]
    exact (mul_le_mul (hψBound x) (hcBound i x) (abs_nonneg _) zero_le_one).trans_eq
      (mul_one 1)
  have hiBound (i : ι) :
      |∫ x, u x * (φ i x * fderiv ℝ (χ i n) x v)| ≤ E i * ‖v‖ := by
    simpa only [mul_assoc] using hError i n (φ i) (hφDiff i) (hφS i) (hφBound i) v
  have hiInt (i : ι) : Integrable
      (fun x => u x * (φ i x * fderiv ℝ (χ i n) x v)) volume := by
    exact integrable_l1_mul_continuous_of_hasCompactSupport u
      ((hφDiff i).continuous.mul
        (((hχDiff i n).continuous_fderiv one_ne_zero).clm_apply continuous_const))
      (hφS i).mul_right
  have hderiv (x : Plane) :
      fderiv ℝ (fun y => ∏ i, χ i n y) x v =
        ∑ i, c i x * fderiv ℝ (χ i n) x v := by
    have h := congrArg (fun L : Plane →L[ℝ] ℝ => L v)
      (fderiv_finsetProd (u := Finset.univ)
        (fun i _ => (hχDiff i n).differentiable one_ne_zero x))
    simpa [c] using h
  have hIntegral : (∫ x, u x * ψ x * fderiv ℝ (fun y => ∏ i, χ i n y) x v) =
      ∑ i, ∫ x, u x * (φ i x * fderiv ℝ (χ i n) x v) := by
    simp_rw [hderiv, Finset.mul_sum, φ, c, mul_assoc]
    exact integral_finsetSum _ fun i _ => by
      simpa only [φ, c, mul_assoc] using hiInt i
  rw [hIntegral]
  calc
    |∑ i, ∫ x, u x * (φ i x * fderiv ℝ (χ i n) x v)| ≤
        ∑ i, |∫ x, u x * (φ i x * fderiv ℝ (χ i n) x v)| := by
      simpa using (IsAbsoluteValue.abv_sum abs
        (fun i => ∫ x, u x * (φ i x * fderiv ℝ (χ i n) x v)) Finset.univ)
    _ ≤ ∑ i, E i * ‖v‖ := Finset.sum_le_sum fun i _ => hiBound i
    _ = (∑ i, E i) * ‖v‖ := by rw [Finset.sum_mul]

set_option maxHeartbeats 800000 in
/-- Uniformly controlled cutoff derivatives extend a variation bound away
from a singular set to a full planar variation bound.  The derivative error
need only be uniformly bounded; it is not required to converge to zero. -/
theorem planarVariationBound_of_away_cutoffs
    (u : Lp ℝ 1 (volume : Measure Plane)) (s : Set Plane) {B E : ℝ}
    (hAway : PlanarVariationBoundAway u s B) (χ : ℕ → Plane → ℝ)
    (hχDiff : ∀ n, ContDiff ℝ 1 (χ n))
    (hχBound : ∀ n x, |χ n x| ≤ 1)
    (hχZero : ∀ n, VanishesNearSet (χ n) s)
    (hχLim : ∀ᵐ x ∂(volume : Measure Plane), Tendsto (fun n => χ n x) atTop (𝓝 1))
    (hError : ∀ n (ψ : Plane → ℝ), ContDiff ℝ 1 ψ → HasCompactSupport ψ →
      (∀ x, |ψ x| ≤ 1) → ∀ v : Plane,
        |∫ x, u x * ψ x * fderiv ℝ (χ n) x v| ≤ E * ‖v‖) :
    PlanarVariationBound u (B + E) := by
  intro ψ hψ hψS hψBound v
  let d : Plane → ℝ := fun x => fderiv ℝ ψ x v
  have hd : Continuous d :=
    (hψ.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have hdS : HasCompactSupport d := hψS.fderiv_apply (𝕜 := ℝ) v
  obtain ⟨C, hC⟩ := hdS.exists_bound_of_continuous hd
  have hdom : Integrable (fun x => ‖u x‖ * C) volume :=
    (L1.integrable_coeFn u).norm.mul_const C
  have hlim : Tendsto (fun n => ∫ x, u x * (χ n x * d x)) atTop
      (𝓝 (∫ x, u x * d x)) := by
    apply tendsto_integral_of_dominated_convergence (fun x => ‖u x‖ * C)
    · intro n
      exact (L1.integrable_coeFn u).aestronglyMeasurable.mul
        ((hχDiff n).continuous.mul hd).aestronglyMeasurable
    · exact hdom
    · intro n
      filter_upwards with x
      rw [norm_mul, norm_mul, Real.norm_eq_abs]
      calc
        ‖u x‖ * (|χ n x| * |d x|) ≤ ‖u x‖ * (1 * C) := by
          gcongr
          · exact hχBound n x
          · simpa only [Real.norm_eq_abs] using hC x
        _ = ‖u x‖ * C := by ring
    · filter_upwards [hχLim] with x hx
      simpa only [one_mul, mul_assoc] using (hx.mul_const (d x)).const_mul (u x)
  have hcut (n : ℕ) :
      |∫ x, u x * (χ n x * d x)| ≤ (B + E) * ‖v‖ := by
    let φ : Plane → ℝ := fun x => ψ x * χ n x
    have hφDiff : ContDiff ℝ 1 φ := hψ.mul (hχDiff n)
    have hφS : HasCompactSupport φ := hψS.mul_right
    have hφBound (x : Plane) : |φ x| ≤ 1 := by
      rw [abs_mul]
      calc
        |ψ x| * |χ n x| ≤ 1 * 1 := mul_le_mul (hψBound x) (hχBound n x)
          (abs_nonneg _) zero_le_one
        _ = 1 := one_mul 1
    have hφZero : VanishesNearSet φ s := by
      intro x hx
      filter_upwards [hχZero n x hx] with y hy
      simp only [φ, hy, mul_zero]
    have hAway' := hAway φ hφDiff hφS hφBound hφZero v
    have hError' := hError n ψ hψ hψS hψBound v
    have hprod (x : Plane) :
        fderiv ℝ φ x v = ψ x * fderiv ℝ (χ n) x v + χ n x * d x := by
      rw [show φ = ψ * χ n from rfl,
        fderiv_mul (hψ.differentiable one_ne_zero x)
          ((hχDiff n).differentiable one_ne_zero x)]
      simp only [add_apply, smul_apply, smul_eq_mul, d]
    have hA : Integrable (fun x => u x * (χ n x * d x)) volume := by
      apply integrable_l1_mul_continuous_of_hasCompactSupport u
      · exact (hχDiff n).continuous.mul hd
      · exact hdS.mul_left
    have hD : Integrable (fun x => u x * (ψ x * fderiv ℝ (χ n) x v)) volume := by
      exact integrable_l1_mul_continuous_of_hasCompactSupport u
        (hψ.continuous.mul
          (((hχDiff n).continuous_fderiv one_ne_zero).clm_apply continuous_const))
        hψS.mul_right
    have hsum : (∫ x, u x * fderiv ℝ φ x v) =
        (∫ x, u x * (ψ x * fderiv ℝ (χ n) x v)) +
          ∫ x, u x * (χ n x * d x) := by
      simp_rw [hprod, mul_add]
      exact integral_add hD hA
    calc
      |∫ x, u x * (χ n x * d x)| =
          |(∫ x, u x * fderiv ℝ φ x v) -
            ∫ x, u x * (ψ x * fderiv ℝ (χ n) x v)| := by rw [hsum, add_sub_cancel_left]
      _ ≤ |∫ x, u x * fderiv ℝ φ x v| +
          |∫ x, u x * (ψ x * fderiv ℝ (χ n) x v)| := abs_sub _ _
      _ ≤ B * ‖v‖ + E * ‖v‖ := by
        apply add_le_add hAway'
        simpa only [mul_assoc] using hError'
      _ = (B + E) * ‖v‖ := by ring
  apply le_of_tendsto hlim.abs
  exact Eventually.of_forall hcut

/-- The cutoff extension theorem, followed by planar Riesz representation,
produces a finite vector-measure boundary on the whole plane. -/
theorem exists_planarDensityBoundary_of_away_cutoffs
    (u : Lp ℝ 1 (volume : Measure Plane)) (s : Set Plane) {B E : ℝ}
    (hAway : PlanarVariationBoundAway u s B) (χ : ℕ → Plane → ℝ)
    (hχDiff : ∀ n, ContDiff ℝ 1 (χ n))
    (hχBound : ∀ n x, |χ n x| ≤ 1)
    (hχZero : ∀ n, VanishesNearSet (χ n) s)
    (hχLim : ∀ᵐ x ∂(volume : Measure Plane), Tendsto (fun n => χ n x) atTop (𝓝 1))
    (hError : ∀ n (ψ : Plane → ℝ), ContDiff ℝ 1 ψ → HasCompactSupport ψ →
      (∀ x, |ψ x| ≤ 1) → ∀ v : Plane,
        |∫ x, u x * ψ x * fderiv ℝ (χ n) x v| ≤ E * ‖v‖) :
    ∃ U : VectorMeasure Plane Plane, IsFiniteMeasure U.variation ∧
      HasPlanarDensityBoundary u U :=
  exists_planarDensityBoundary_of_planarVariation u
    (planarVariationBound_of_away_cutoffs u s hAway χ hχDiff hχBound hχZero hχLim hError)

set_option maxHeartbeats 800000 in
/-- Single-mirror cutoff estimates combine additively to extend an off-mirror
variation bound across a finite union of singular sets. -/
theorem planarVariationBound_of_finite_away_cutoffs
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (u : Lp ℝ 1 (volume : Measure Plane)) (s : ι → Set Plane) {B : ℝ}
    (hAway : PlanarVariationBoundAway u (⋃ i, s i) B)
    (χ : ι → ℕ → Plane → ℝ) (E : ι → ℝ)
    (hχDiff : ∀ i n, ContDiff ℝ 1 (χ i n))
    (hχBound : ∀ i n x, |χ i n x| ≤ 1)
    (hχZero : ∀ i n, VanishesNearSet (χ i n) (s i))
    (hχLim : ∀ᵐ x ∂(volume : Measure Plane),
      ∀ i, Tendsto (fun n => χ i n x) atTop (𝓝 1))
    (hError : ∀ i n (ψ : Plane → ℝ), ContDiff ℝ 1 ψ → HasCompactSupport ψ →
      (∀ x, |ψ x| ≤ 1) → ∀ v : Plane,
        |∫ x, u x * ψ x * fderiv ℝ (χ i n) x v| ≤ E i * ‖v‖) :
    PlanarVariationBound u (B + ∑ i, E i) := by
  let χprod (n : ℕ) (x : Plane) := ∏ i, χ i n x
  apply planarVariationBound_of_away_cutoffs u (⋃ i, s i) hAway χprod
  · intro n
    exact contDiff_prod fun i _ => hχDiff i n
  · intro n x
    rw [← Real.norm_eq_abs]
    calc
      ‖∏ i, χ i n x‖ ≤ ∏ i, ‖χ i n x‖ := Finset.norm_prod_le _ _
      _ ≤ 1 := Finset.prod_le_one₀ (fun _ _ => norm_nonneg _)
        fun i _ => by simpa only [Real.norm_eq_abs] using hχBound i n x
  · intro n
    exact vanishesNearSet_finset_prod (fun i => χ i n) s fun i => hχZero i n
  · filter_upwards [hχLim] with x hx
    exact tendsto_finset_prod_one χ hx
  · intro n ψ hψ hψS hψBound v
    exact integral_fderiv_finset_prod_cutoff_le u χ E hχDiff hχBound hError
      n ψ hψ hψS hψBound v

/-- A finite family of single-mirror cutoff estimates yields a finite
plane-valued boundary measure across the entire mirror arrangement. -/
theorem exists_planarDensityBoundary_of_finite_away_cutoffs
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (u : Lp ℝ 1 (volume : Measure Plane)) (s : ι → Set Plane) {B : ℝ}
    (hAway : PlanarVariationBoundAway u (⋃ i, s i) B)
    (χ : ι → ℕ → Plane → ℝ) (E : ι → ℝ)
    (hχDiff : ∀ i n, ContDiff ℝ 1 (χ i n))
    (hχBound : ∀ i n x, |χ i n x| ≤ 1)
    (hχZero : ∀ i n, VanishesNearSet (χ i n) (s i))
    (hχLim : ∀ᵐ x ∂(volume : Measure Plane),
      ∀ i, Tendsto (fun n => χ i n x) atTop (𝓝 1))
    (hError : ∀ i n (ψ : Plane → ℝ), ContDiff ℝ 1 ψ → HasCompactSupport ψ →
      (∀ x, |ψ x| ≤ 1) → ∀ v : Plane,
        |∫ x, u x * ψ x * fderiv ℝ (χ i n) x v| ≤ E i * ‖v‖) :
    ∃ U : VectorMeasure Plane Plane, IsFiniteMeasure U.variation ∧
      HasPlanarDensityBoundary u U :=
  exists_planarDensityBoundary_of_planarVariation u
    (planarVariationBound_of_finite_away_cutoffs u s hAway χ E hχDiff hχBound
      hχZero hχLim hError)

end MinMax.FlatTorus
