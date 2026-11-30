import MinMax.FlatTorus.PlaneVectorMeasurePolar
import Mathlib.MeasureTheory.Measure.QuasiMeasurePreserving

/-!
# Splicing densities with a smooth cutoff sequence

An integrable splice uses one density on a measurable set and the
other on its complement. Smooth approximations to the indicator pass
to the limit in both integrals and vector-measure evaluations.
-/

namespace MinMax.FlatTorus

open Filter MeasureTheory Set Topology

/-- Pairing a covector with the quarter-turn of a unit covector is bounded
by twice the norm of the first covector. -/
theorem norm_covector_wedge_le_two_mul (a b : Plane →L[ℝ] ℝ) (hb : ‖b‖ ≤ 1) :
    ‖a (coordinateVector 0) * b (coordinateVector 1) -
      a (coordinateVector 1) * b (coordinateVector 0)‖ ≤ 2 * ‖a‖ := by
  have hVec (i : Fin 2) : ‖coordinateVector i‖ = 1 := by simp [coordinateVector, PiLp.norm_single]
  have hTerm (i j : Fin 2) :
      ‖a (coordinateVector i) * b (coordinateVector j)‖ ≤ ‖a‖ := by
    rw [norm_mul]
    have ha := a.le_opNorm (coordinateVector i)
    have hB := b.le_opNorm (coordinateVector j)
    rw [hVec, mul_one] at ha hB
    exact (mul_le_mul ha (hB.trans hb) (norm_nonneg _) (norm_nonneg _)).trans_eq (mul_one _)
  exact (norm_sub_le _ _).trans ((add_le_add (hTerm 0 1) (hTerm 1 0)).trans_eq (two_mul _).symm)

/-- Use the second density on the chosen set and the first density on its complement. -/
noncomputable def densitySplice {X : Type*} [MeasurableSpace X] {μ : Measure X}
    (S : Set X) (hS : MeasurableSet S) (u v : Lp ℝ 1 μ) : Lp ℝ 1 μ :=
  ((memLp_one_iff_integrable.mpr
    (((L1.integrable_coeFn u).indicator hS.compl).add ((L1.integrable_coeFn v).indicator hS)))).toLp
      (Sᶜ.indicator u + S.indicator v)

theorem coeFn_densitySplice {X : Type*} [MeasurableSpace X] {μ : Measure X}
    (S : Set X) (hS : MeasurableSet S) (u v : Lp ℝ 1 μ) :
    densitySplice S hS u v =ᵐ[μ] Sᶜ.indicator u + S.indicator v :=
  MemLp.coeFn_toLp _

/-- A splice of indicator densities is an indicator density. -/
theorem ae_densitySplice_eq_zero_or_one {X : Type*} [MeasurableSpace X] {μ : Measure X}
    (S : Set X) (hS : MeasurableSet S) (u v : Lp ℝ 1 μ)
    (hu : ∀ᵐ x ∂μ, u x = 0 ∨ u x = 1)
    (hv : ∀ᵐ x ∂μ, v x = 0 ∨ v x = 1) :
    ∀ᵐ x ∂μ, densitySplice S hS u v x = 0 ∨ densitySplice S hS u v x = 1 := by
  filter_upwards [coeFn_densitySplice S hS u v, hu, hv] with x hx hU hV
  rw [hx, Pi.add_apply]
  by_cases h : x ∈ S
  · rwa [indicator_of_mem h, indicator_of_notMem (show x ∉ Sᶜ from fun hc => hc h), zero_add]
  · rwa [indicator_of_notMem h, indicator_of_mem (show x ∈ Sᶜ from h), add_zero]

/-- Splicing preserves an almost-everywhere symmetry of both densities
when the cut region is invariant under the same map. -/
theorem ae_densitySplice_comp_eq {X : Type*} [MeasurableSpace X] {μ : Measure X}
    (S : Set X) (hS : MeasurableSet S) (u v : Lp ℝ 1 μ)
    (T : X → X) (hT : Measure.QuasiMeasurePreserving T μ μ)
    (hInv : ∀ x, T x ∈ S ↔ x ∈ S)
    (hu : ∀ᵐ x ∂μ, u (T x) = u x) (hv : ∀ᵐ x ∂μ, v (T x) = v x) :
    ∀ᵐ x ∂μ, densitySplice S hS u v (T x) = densitySplice S hS u v x := by
  have hSplice := coeFn_densitySplice S hS u v
  filter_upwards [hSplice, hT.ae hSplice, hu, hv] with x hx hTx hU hV
  rw [hx, hTx, Pi.add_apply, Pi.add_apply]
  by_cases h : x ∈ S
  · have h' := (hInv x).mpr h
    rw [indicator_of_mem h, indicator_of_mem h',
      indicator_of_notMem (show x ∉ Sᶜ from fun hc => hc h),
      indicator_of_notMem (show T x ∉ Sᶜ from fun hc => hc h'), hV]
  · have h' : T x ∉ S := fun hm => h ((hInv x).mp hm)
    rw [indicator_of_notMem h, indicator_of_notMem h',
      indicator_of_mem (show x ∈ Sᶜ from h), indicator_of_mem (show T x ∈ Sᶜ from h'), hU]

/-- Complementing both inputs complements their splice. -/
theorem densitySplice_const_sub_const_sub {X : Type*} [MeasurableSpace X] {μ : Measure X}
    [IsFiniteMeasure μ] (S : Set X) (hS : MeasurableSet S) (u v : Lp ℝ 1 μ) (c : ℝ) :
    densitySplice S hS (Lp.const 1 μ c - u) (Lp.const 1 μ c - v) =
      Lp.const 1 μ c - densitySplice S hS u v := by
  let C := Lp.const 1 μ c
  apply Lp.ext
  filter_upwards [coeFn_densitySplice S hS (C - u) (C - v), coeFn_densitySplice S hS u v,
    Lp.coeFn_sub C u, Lp.coeFn_sub C v, Lp.coeFn_sub C (densitySplice S hS u v)]
    with x hBoth hSplice hU hV hSub
  change densitySplice S hS (C - u) (C - v) x = (C - densitySplice S hS u v) x
  rw [hBoth, hSub, Pi.sub_apply, hSplice, Pi.add_apply, Pi.add_apply]
  by_cases h : x ∈ S
  · rw [indicator_of_mem h, indicator_of_mem h,
      indicator_of_notMem (show x ∉ Sᶜ from fun hc => hc h),
      indicator_of_notMem (show x ∉ Sᶜ from fun hc => hc h), zero_add, zero_add,
      hV, Pi.sub_apply]
  · rw [indicator_of_notMem h, indicator_of_notMem h,
      indicator_of_mem (show x ∈ Sᶜ from h), indicator_of_mem (show x ∈ Sᶜ from h), add_zero,
      add_zero, hU, Pi.sub_apply]

/-- Cutoff-weighted vector-measure evaluations converge to the evaluation
restricted to the region on which the cutoffs converge to one. -/
private theorem exists_limit_vectorMeasureOneFormEval_smul
    {X : Type*} [MeasurableSpace X]
    (U : VectorMeasure X Plane) [IsFiniteMeasure U.variation]
    (ω : X → Plane →L[ℝ] ℝ) (hω : Measurable ω) (hUnit : ∀ x, ‖ω x‖ ≤ 1)
    (S : Set X) (hS : MeasurableSet S)
    (χ : ℕ → X → ℝ) (hχ : ∀ n, Measurable (χ n))
    (hRange : ∀ n x, χ n x ∈ Icc (0 : ℝ) 1)
    (hLim : ∀ x, Tendsto (fun n => χ n x) atTop
      (𝓝 ((S.indicator fun _ => (1 : ℝ)) x))) :
    ∃ a : ℝ, ‖a‖ ≤ U.variation.real S ∧
      Tendsto (fun n => vectorMeasureOneFormEval U (fun x => χ n x • ω x)) atTop (𝓝 a) := by
  obtain ⟨p, hp, hpI, hU, hpNorm⟩ := exists_planeVectorMeasure_polar U
  let k (x : X) := ω x (p x)
  have hk : Measurable k := by
    exact (isBoundedBilinearMap_apply (𝕜 := ℝ) (E := Plane) (F := ℝ)).continuous.measurable.comp
      (hω.prodMk hp)
  have hkUnit : ∀ᵐ x ∂U.variation, ‖k x‖ ≤ 1 := hpNorm.mono fun x hx => by
    simpa only [k, hx, mul_one] using ((ω x).le_opNorm (p x)).trans
      (mul_le_mul_of_nonneg_right (hUnit x) (norm_nonneg _))
  let a := ∫ x in S, k x ∂U.variation
  refine ⟨a, ?_, ?_⟩
  · have ha := norm_integral_le_of_norm_le (μ := U.variation.restrict S) (integrable_const 1)
      (hkUnit.filter_mono (ae_mono Measure.restrict_le_self))
    simpa only [a, integral_const, smul_eq_mul, mul_one, Measure.real_def,
      Measure.restrict_apply_univ] using ha
  · have hEval (n : ℕ) :
        vectorMeasureOneFormEval U (fun x => χ n x • ω x) = ∫ x, χ n x * k x ∂U.variation := by
      apply vectorMeasureOneFormEval_eq_integral_of_density hp hpI hU ((hχ n).smul hω) (A := 1)
      intro x
      change ‖χ n x • ω x‖ ≤ 1
      rw [norm_smul, Real.norm_of_nonneg (hRange n x).1]
      exact (mul_le_of_le_one_left (norm_nonneg _) (hRange n x).2).trans (hUnit x)
    simp_rw [hEval]
    have hI : Tendsto (fun n => ∫ x, χ n x * k x ∂U.variation) atTop
        (𝓝 (∫ x, (S.indicator fun _ => (1 : ℝ)) x * k x ∂U.variation)) := by
      refine tendsto_integral_of_dominated_convergence (fun _ => (1 : ℝ))
        (fun n => ((hχ n).mul hk).aestronglyMeasurable) (integrable_const 1) ?_ ?_
      · intro n
        filter_upwards [hkUnit] with x hx
        rw [norm_mul, Real.norm_of_nonneg (hRange n x).1]
        exact (mul_le_of_le_one_left (norm_nonneg _) (hRange n x).2).trans hx
      · exact Eventually.of_forall fun x => (hLim x).mul_const (k x)
    have hTarget : (fun x => (S.indicator fun _ => (1 : ℝ)) x * k x) = S.indicator k := by
      funext x
      by_cases hx : x ∈ S <;> simp [hx]
    rwa [hTarget, integral_indicator hS] at hI

/-- A uniform bound for the error along a cutoff sequence gives a
bound by the two regional variations and that error in the hard splice. -/
theorem abs_integral_densitySplice_le_of_approximation
    {X : Type*} [MeasurableSpace X] {μ : Measure X}
    (S : Set X) (hS : MeasurableSet S) (u v : Lp ℝ 1 μ)
    (U V : VectorMeasure X Plane) [IsFiniteMeasure U.variation] [IsFiniteMeasure V.variation]
    (ω : X → Plane →L[ℝ] ℝ) (hω : Measurable ω) (hUnit : ∀ x, ‖ω x‖ ≤ 1)
    (D : X → ℝ) (hUI : Integrable (fun x => u x * D x) μ)
    (hVI : Integrable (fun x => v x * D x) μ)
    (χ : ℕ → X → ℝ) (hχ : ∀ n, Measurable (χ n)) (hRange : ∀ n x, χ n x ∈ Icc (0 : ℝ) 1)
    (hLim : ∀ x, Tendsto (fun n => χ n x) atTop (𝓝 ((S.indicator fun _ => (1 : ℝ)) x)))
    {J : ℝ}
    (hErr : ∃ᶠ n in atTop,
      |(∫ x, (1 - χ n x) * (u x * D x) + χ n x * (v x * D x) ∂μ) -
        (vectorMeasureOneFormEval U (fun x => (1 - χ n x) • ω x) +
          vectorMeasureOneFormEval V (fun x => χ n x • ω x))| ≤ J) :
    |∫ x, densitySplice S hS u v x * D x ∂μ| ≤ U.variation.real Sᶜ + V.variation.real S + J := by
  let φ (n : ℕ) (x : X) := 1 - χ n x
  let z (n : ℕ) (x : X) := φ n x * (u x * D x) + χ n x * (v x * D x)
  let y (x : X) := densitySplice S hS u v x * D x
  have hφ (n : ℕ) : Measurable (φ n) := measurable_const.sub (hχ n)
  have hRangeφ (n : ℕ) (x : X) : φ n x ∈ Icc (0 : ℝ) 1 :=
    ⟨sub_nonneg.mpr (hRange n x).2, sub_le_self _ (hRange n x).1⟩
  have hLimφ (x : X) : Tendsto (fun n => φ n x) atTop
      (𝓝 ((Sᶜ.indicator fun _ => (1 : ℝ)) x)) := by
    have h := (tendsto_const_nhds (x := (1 : ℝ))).sub (hLim x)
    by_cases hx : x ∈ S <;> simpa [φ, hx] using h
  obtain ⟨a, ha, hLa⟩ :=
    exists_limit_vectorMeasureOneFormEval_smul U ω hω hUnit Sᶜ hS.compl φ hφ hRangeφ hLimφ
  obtain ⟨b, hb, hLb⟩ :=
    exists_limit_vectorMeasureOneFormEval_smul V ω hω hUnit S hS χ hχ hRange hLim
  have hZLim : Tendsto (fun n => ∫ x, z n x ∂μ) atTop (𝓝 (∫ x, y x ∂μ)) := by
    apply tendsto_integral_of_dominated_convergence (fun x => ‖u x * D x‖ + ‖v x * D x‖)
    · intro n
      exact ((hφ n).aestronglyMeasurable.mul hUI.aestronglyMeasurable).add
        ((hχ n).aestronglyMeasurable.mul hVI.aestronglyMeasurable)
    · exact hUI.norm.add hVI.norm
    · intro n
      filter_upwards with x
      change ‖φ n x * (u x * D x) + χ n x * (v x * D x)‖ ≤ _
      refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
      · rw [norm_mul, Real.norm_of_nonneg (hRangeφ n x).1]
        exact mul_le_of_le_one_left (norm_nonneg _) (hRangeφ n x).2
      · rw [norm_mul, Real.norm_of_nonneg (hRange n x).1]
        exact mul_le_of_le_one_left (norm_nonneg _) (hRange n x).2
    · filter_upwards [coeFn_densitySplice S hS u v] with x hx
      have h := ((hLimφ x).mul_const (u x * D x)).add ((hLim x).mul_const (v x * D x))
      change Tendsto (fun n => z n x) atTop (𝓝 (densitySplice S hS u v x * D x))
      rw [hx, Pi.add_apply]
      by_cases hm : x ∈ S <;> simpa [z, hm] using h
  have hErrLim : |(∫ x, y x ∂μ) - (a + b)| ≤ J :=
    le_of_tendsto_of_frequently (hZLim.sub (hLa.add hLb)).abs hErr
  calc
    _ ≤ |(∫ x, y x ∂μ) - (a + b)| + |a + b| := by
      change |∫ x, y x ∂μ| ≤ _
      simpa only [sub_add_cancel] using abs_add_le ((∫ x, y x ∂μ) - (a + b)) (a + b)
    _ ≤ U.variation.real Sᶜ + V.variation.real S + J := by
      have hab := (abs_add_le a b).trans (add_le_add ha hb)
      linarith only [hErrLim, hab]

end MinMax.FlatTorus
