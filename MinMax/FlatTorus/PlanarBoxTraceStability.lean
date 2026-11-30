import MinMax.FlatTorus.PlanarBoxRestriction

/-!
# Stable traces on a fixed planar box

Restriction to a fixed open rectangle has boundary mass controlled by the
original variation and the `L¹` mass.  The key estimate compares each
concentrated transition derivative with one fixed transition profile; their
primitive difference is a uniformly bounded compactly supported test.
-/

namespace MinMax.FlatTorus

open Filter MeasureTheory Set
open scoped ENNReal Topology

private noncomputable abbrev planarTraceCoordinate (i : Fin 2) : Plane →L[ℝ] ℝ :=
  PiLp.proj _ _ i

/-- A finite planar density boundary controls all directional variation tests
by its total mass. -/
theorem planarVariationBound_of_hasPlanarDensityBoundary
    (u : Lp ℝ 1 (volume : Measure Plane)) (U : VectorMeasure Plane Plane)
    [IsFiniteMeasure U.variation] (hU : HasPlanarDensityBoundary u U) :
    PlanarVariationBound u (U.variation.real univ) := by
  apply planarVariationBound_of_planarCurl_bound
  intro ω hω hωC A hA
  rw [hU ω hω hωC]
  exact abs_vectorMeasureOneFormEval_le U hω.continuous.measurable hA

/-- A fixed smooth cutoff which is one on `[p,q]` and vanishes outside a
slightly larger interval. -/
private noncomputable def planarTraceIntervalCutoff (p q t : ℝ) : ℝ :=
  Real.smoothTransition (t - p + 1) * Real.smoothTransition (q + 1 - t)

private theorem contDiff_planarTraceIntervalCutoff (p q : ℝ) :
    ContDiff ℝ 1 (planarTraceIntervalCutoff p q) := by
  unfold planarTraceIntervalCutoff
  fun_prop

private theorem planarTraceIntervalCutoff_mem_Icc (p q t : ℝ) :
    planarTraceIntervalCutoff p q t ∈ Icc (0 : ℝ) 1 := by
  have h₁ : Real.smoothTransition (t - p + 1) ∈ Icc (0 : ℝ) 1 :=
    ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩
  have h₂ : Real.smoothTransition (q + 1 - t) ∈ Icc (0 : ℝ) 1 :=
    ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩
  refine ⟨mul_nonneg h₁.1 h₂.1, ?_⟩
  exact (mul_le_mul h₁.2 h₂.2 h₂.1 zero_le_one).trans_eq (one_mul 1)

private theorem planarTraceIntervalCutoff_eq_one {p q t : ℝ} (ht : t ∈ Icc p q) :
    planarTraceIntervalCutoff p q t = 1 := by
  rw [planarTraceIntervalCutoff,
    Real.smoothTransition.one_of_one_le (by linarith [ht.1]),
    Real.smoothTransition.one_of_one_le (by linarith [ht.2]), one_mul]

private theorem hasCompactSupport_planarTraceIntervalCutoff (p q : ℝ) :
    HasCompactSupport (planarTraceIntervalCutoff p q) := by
  apply HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := p - 1) (b := q + 1))
  intro t ht
  refine ⟨?_, ?_⟩
  · by_contra! h
    exact ht (by
      rw [planarTraceIntervalCutoff,
        Real.smoothTransition.zero_of_nonpos (by linarith), zero_mul])
  · by_contra! h
    exact ht (by
      have hz : Real.smoothTransition (q + 1 - t) = 0 :=
        Real.smoothTransition.zero_of_nonpos (by linarith)
      rw [planarTraceIntervalCutoff, hz, mul_zero])

/-- A product of one-variable tests in the two standard coordinates. -/
private noncomputable def planarTraceProduct (f g : ℝ → ℝ) (x : Plane) : ℝ :=
  f (x 0) * g (x 1)

private theorem contDiff_planarTraceProduct {f g : ℝ → ℝ}
    (hf : ContDiff ℝ 1 f) (hg : ContDiff ℝ 1 g) :
    ContDiff ℝ 1 (planarTraceProduct f g) := by
  exact (hf.comp (planarTraceCoordinate 0).contDiff).mul
    (hg.comp (planarTraceCoordinate 1).contDiff)

private theorem hasCompactSupport_planarTraceProduct {f g : ℝ → ℝ}
    (hf : HasCompactSupport f) (hg : HasCompactSupport g) :
    HasCompactSupport (planarTraceProduct f g) := by
  let K : Set Plane := {x | x 0 ∈ tsupport f ∧ x 1 ∈ tsupport g}
  let S : Fin 2 → Set ℝ := fun i => if i = 0 then tsupport f else tsupport g
  have hfc : IsCompact (tsupport f) := by simpa only [HasCompactSupport] using hf
  have hgc : IsCompact (tsupport g) := by simpa only [HasCompactSupport] using hg
  have hK : IsCompact K := by
    have hPi : IsCompact (Set.pi univ S) := by
      apply isCompact_univ_pi
      intro i
      fin_cases i
      · simpa [S] using hfc
      · simpa [S] using hgc
    let H := PiLp.homeomorph 2 (fun _ : Fin 2 => ℝ)
    have hEq : H ⁻¹' Set.pi univ S = K := by
      ext x
      simp only [mem_preimage, Set.mem_pi, mem_univ, true_implies, K, mem_ofPred_eq]
      constructor
      · intro hx
        have hx₀ := hx 0
        have hx₁ := hx 1
        change x 0 ∈ tsupport f at hx₀
        change x 1 ∈ tsupport g at hx₁
        exact ⟨hx₀, hx₁⟩
      · rintro ⟨hx₀, hx₁⟩ i
        fin_cases i
        · change x 0 ∈ tsupport f
          exact hx₀
        · change x 1 ∈ tsupport g
          exact hx₁
    rw [← hEq]
    exact H.isCompact_preimage.mpr hPi
  have hsupp : Function.support (planarTraceProduct f g) ⊆ K := by
    intro x hx
    have hfx : f (x 0) ≠ 0 := fun hz => hx (by simp [planarTraceProduct, hz])
    have hgx : g (x 1) ≠ 0 := fun hz => hx (by simp [planarTraceProduct, hz])
    exact ⟨subset_tsupport f hfx, subset_tsupport g hgx⟩
  exact hK.of_isClosed_subset isClosed_closure (closure_minimal hsupp hK.isClosed)

private theorem fderiv_planarTraceProduct_coordinate_zero {f g : ℝ → ℝ}
    (hf : ContDiff ℝ 1 f) (hg : ContDiff ℝ 1 g) (x : Plane) :
    fderiv ℝ (planarTraceProduct f g) x (coordinateVector 0) =
      deriv f (x 0) * g (x 1) := by
  have hx : HasFDerivAt (f ∘ planarTraceCoordinate 0)
      ((fderiv ℝ f (x 0)).comp (planarTraceCoordinate 0)) x :=
    (hf.differentiable one_ne_zero (x 0)).hasFDerivAt.comp x
      (planarTraceCoordinate 0).hasFDerivAt
  have hy : HasFDerivAt (g ∘ planarTraceCoordinate 1)
      ((fderiv ℝ g (x 1)).comp (planarTraceCoordinate 1)) x :=
    (hg.differentiable one_ne_zero (x 1)).hasFDerivAt.comp x
      (planarTraceCoordinate 1).hasFDerivAt
  have h := congrArg (fun L : Plane →L[ℝ] ℝ => L (coordinateVector 0)) (hx.mul hy).fderiv
  rw [show planarTraceProduct f g =
    (f ∘ planarTraceCoordinate 0) * (g ∘ planarTraceCoordinate 1) from rfl]
  simpa [planarTraceProduct, planarTraceCoordinate, coordinateVector,
    fderiv_apply_one_eq_deriv, mul_comm] using h

private theorem fderiv_planarTraceProduct_coordinate_one {f g : ℝ → ℝ}
    (hf : ContDiff ℝ 1 f) (hg : ContDiff ℝ 1 g) (x : Plane) :
    fderiv ℝ (planarTraceProduct f g) x (coordinateVector 1) =
      f (x 0) * deriv g (x 1) := by
  have hx : HasFDerivAt (f ∘ planarTraceCoordinate 0)
      ((fderiv ℝ f (x 0)).comp (planarTraceCoordinate 0)) x :=
    (hf.differentiable one_ne_zero (x 0)).hasFDerivAt.comp x
      (planarTraceCoordinate 0).hasFDerivAt
  have hy : HasFDerivAt (g ∘ planarTraceCoordinate 1)
      ((fderiv ℝ g (x 1)).comp (planarTraceCoordinate 1)) x :=
    (hg.differentiable one_ne_zero (x 1)).hasFDerivAt.comp x
      (planarTraceCoordinate 1).hasFDerivAt
  have h := congrArg (fun L : Plane →L[ℝ] ℝ => L (coordinateVector 1)) (hx.mul hy).fderiv
  rw [show planarTraceProduct f g =
    (f ∘ planarTraceCoordinate 0) * (g ∘ planarTraceCoordinate 1) from rfl]
  simpa [planarTraceProduct, planarTraceCoordinate, coordinateVector,
    fderiv_apply_one_eq_deriv, mul_comm] using h

private noncomputable def lowerTracePrimitive (t : ℝ) (n : ℕ) (s : ℝ) : ℝ :=
  Real.smoothTransition (((n : ℝ) + 1) * (s - t)) - Real.smoothTransition (s - t)

private noncomputable def upperTracePrimitive (t : ℝ) (n : ℕ) (s : ℝ) : ℝ :=
  Real.smoothTransition (((n : ℝ) + 1) * (t - s)) - Real.smoothTransition (t - s)

private theorem contDiff_lowerTracePrimitive (t : ℝ) (n : ℕ) :
    ContDiff ℝ 1 (lowerTracePrimitive t n) := by
  unfold lowerTracePrimitive
  fun_prop

private theorem contDiff_upperTracePrimitive (t : ℝ) (n : ℕ) :
    ContDiff ℝ 1 (upperTracePrimitive t n) := by
  unfold upperTracePrimitive
  fun_prop

private theorem abs_lowerTracePrimitive_le_one (t : ℝ) (n : ℕ) (s : ℝ) :
    |lowerTracePrimitive t n s| ≤ 1 := by
  rw [abs_le]
  constructor <;> dsimp [lowerTracePrimitive] <;>
    linarith [Real.smoothTransition.nonneg (((n : ℝ) + 1) * (s - t)),
      Real.smoothTransition.le_one (((n : ℝ) + 1) * (s - t)),
      Real.smoothTransition.nonneg (s - t), Real.smoothTransition.le_one (s - t)]

private theorem abs_upperTracePrimitive_le_one (t : ℝ) (n : ℕ) (s : ℝ) :
    |upperTracePrimitive t n s| ≤ 1 := by
  rw [abs_le]
  constructor <;> dsimp [upperTracePrimitive] <;>
    linarith [Real.smoothTransition.nonneg (((n : ℝ) + 1) * (t - s)),
      Real.smoothTransition.le_one (((n : ℝ) + 1) * (t - s)),
      Real.smoothTransition.nonneg (t - s), Real.smoothTransition.le_one (t - s)]

private theorem hasCompactSupport_lowerTracePrimitive (t : ℝ) (n : ℕ) :
    HasCompactSupport (lowerTracePrimitive t n) := by
  apply HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := t) (b := t + 1))
  intro s hs
  refine ⟨?_, ?_⟩
  · by_contra! h
    exact hs (by
      rw [lowerTracePrimitive,
        Real.smoothTransition.zero_of_nonpos (mul_nonpos_of_nonneg_of_nonpos (by positivity) (by linarith)),
        Real.smoothTransition.zero_of_nonpos (by linarith), sub_self])
  · by_contra! h
    exact hs (by
      rw [lowerTracePrimitive,
        Real.smoothTransition.one_of_one_le (by nlinarith : 1 ≤ ((n : ℝ) + 1) * (s - t)),
        Real.smoothTransition.one_of_one_le (by linarith), sub_self])

private theorem hasCompactSupport_upperTracePrimitive (t : ℝ) (n : ℕ) :
    HasCompactSupport (upperTracePrimitive t n) := by
  apply HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := t - 1) (b := t))
  intro s hs
  refine ⟨?_, ?_⟩
  · by_contra! h
    exact hs (by
      rw [upperTracePrimitive,
        Real.smoothTransition.one_of_one_le (by nlinarith : 1 ≤ ((n : ℝ) + 1) * (t - s)),
        Real.smoothTransition.one_of_one_le (by linarith), sub_self])
  · by_contra! h
    exact hs (by
      rw [upperTracePrimitive,
        Real.smoothTransition.zero_of_nonpos (mul_nonpos_of_nonneg_of_nonpos (by positivity) (by linarith)),
        Real.smoothTransition.zero_of_nonpos (by linarith), sub_self])

private theorem deriv_lowerTracePrimitive (t : ℝ) (n : ℕ) (s : ℝ) :
    deriv (lowerTracePrimitive t n) s =
      ((n : ℝ) + 1) * deriv Real.smoothTransition (((n : ℝ) + 1) * (s - t)) -
        deriv Real.smoothTransition (s - t) := by
  let k : ℝ := (n : ℝ) + 1
  have h₁ : HasDerivAt (fun r : ℝ => k * (r - t)) k s := by
    simpa only [id_eq, mul_one] using ((hasDerivAt_id s).sub_const t).const_mul k
  have h₀ : HasDerivAt (fun r : ℝ => r - t) 1 s := (hasDerivAt_id s).sub_const t
  have hs₁ := (Real.smoothTransition.contDiff.differentiable one_ne_zero (k * (s - t))).hasDerivAt
  have hs₀ := (Real.smoothTransition.contDiff.differentiable one_ne_zero (s - t)).hasDerivAt
  have h := ((hs₁.comp s h₁).sub (hs₀.comp s h₀)).deriv
  change deriv (fun r : ℝ =>
    Real.smoothTransition (((n : ℝ) + 1) * (r - t)) - Real.smoothTransition (r - t)) s = _
  rw [show (fun r : ℝ =>
    Real.smoothTransition (((n : ℝ) + 1) * (r - t)) - Real.smoothTransition (r - t)) =
      (Real.smoothTransition ∘ fun r : ℝ => k * (r - t)) -
        (Real.smoothTransition ∘ fun r : ℝ => r - t) by rfl]
  simpa [k, mul_comm] using h

private theorem deriv_upperTracePrimitive (t : ℝ) (n : ℕ) (s : ℝ) :
    deriv (upperTracePrimitive t n) s =
      -((n : ℝ) + 1) * deriv Real.smoothTransition (((n : ℝ) + 1) * (t - s)) +
        deriv Real.smoothTransition (t - s) := by
  let k : ℝ := (n : ℝ) + 1
  have h₁ : HasDerivAt (fun r : ℝ => k * (t - r)) (-k) s := by
    simpa only [id_eq, mul_neg, mul_one] using ((hasDerivAt_id s).const_sub t).const_mul k
  have h₀ : HasDerivAt (fun r : ℝ => t - r) (-1) s := (hasDerivAt_id s).const_sub t
  have hs₁ := (Real.smoothTransition.contDiff.differentiable one_ne_zero (k * (t - s))).hasDerivAt
  have hs₀ := (Real.smoothTransition.contDiff.differentiable one_ne_zero (t - s)).hasDerivAt
  have h := ((hs₁.comp s h₁).sub (hs₀.comp s h₀)).deriv
  change deriv (fun r : ℝ =>
    Real.smoothTransition (((n : ℝ) + 1) * (t - r)) - Real.smoothTransition (t - r)) s = _
  rw [show (fun r : ℝ =>
    Real.smoothTransition (((n : ℝ) + 1) * (t - r)) - Real.smoothTransition (t - r)) =
      (Real.smoothTransition ∘ fun r : ℝ => k * (t - r)) -
        (Real.smoothTransition ∘ fun r : ℝ => t - r) by rfl]
  simpa [k, mul_comm] using h

private theorem integral_mul_traceKernel_coordinate_zero_le
    (u : Lp ℝ 1 (volume : Measure Plane)) (U : VectorMeasure Plane Plane)
    [IsFiniteMeasure U.variation] (hU : HasPlanarDensityBoundary u U)
    (hu : ∀ᵐ x ∂(volume : Measure Plane), 0 ≤ u x)
    (A η q r : ℝ → ℝ) (hA : ContDiff ℝ 1 A) (hAC : HasCompactSupport A)
    (hA₁ : ∀ s, |A s| ≤ 1) (hη : ContDiff ℝ 1 η) (hηC : HasCompactSupport η)
    (hη₀ : ∀ s, 0 ≤ η s) (hη₁ : ∀ s, η s ≤ 1) (hr : ContDiff ℝ 1 r)
    {M : ℝ} (hM : 0 ≤ M) (hr₀ : ∀ s, 0 ≤ r s) (hrM : ∀ s, r s ≤ M)
    (hDeriv : ∀ s, deriv A s = q s - r s) :
    (∫ x, u x * q (x 0) * η (x 1)) ≤ U.variation.real univ + M * ‖u‖ := by
  let ψ := planarTraceProduct A η
  have hψ : ContDiff ℝ 1 ψ := contDiff_planarTraceProduct hA hη
  have hψC : HasCompactSupport ψ := hasCompactSupport_planarTraceProduct hAC hηC
  have hψ₁ (x : Plane) : |ψ x| ≤ 1 := by
    change |A (x 0) * η (x 1)| ≤ 1
    rw [abs_mul, abs_of_nonneg (hη₀ _)]
    exact (mul_le_mul (hA₁ _) (hη₁ _) (hη₀ _) zero_le_one).trans_eq (one_mul 1)
  have hCoord : ‖coordinateVector (0 : Fin 2)‖ = 1 := by simp [coordinateVector, PiLp.norm_single]
  have hVar : |∫ x, u x * fderiv ℝ ψ x (coordinateVector 0)| ≤ U.variation.real univ := by
    have h := (planarVariationBound_of_hasPlanarDensityBoundary u U hU) ψ hψ hψC hψ₁
      (coordinateVector 0)
    simpa only [hCoord, mul_one] using h
  let D (x : Plane) := u x * fderiv ℝ ψ x (coordinateVector 0)
  let R (x : Plane) := u x * (r (x 0) * η (x 1))
  have hDI : Integrable D volume := by
    have hDc : Continuous (fun x : Plane => fderiv ℝ ψ x (coordinateVector 0)) :=
      (hψ.continuous_fderiv one_ne_zero).clm_apply continuous_const
    obtain ⟨C, hC⟩ := (hψC.fderiv_apply (𝕜 := ℝ) (coordinateVector 0)).exists_bound_of_continuous hDc
    exact (L1.integrable_coeFn u).mul_bdd hDc.aestronglyMeasurable (Eventually.of_forall hC)
  have hRI : Integrable R volume := by
    have hRc : Continuous (fun x : Plane => r (x 0) * η (x 1)) :=
      ((hr.continuous.comp (planarTraceCoordinate 0).continuous).mul
        (hη.continuous.comp (planarTraceCoordinate 1).continuous))
    apply (L1.integrable_coeFn u).mul_bdd hRc.aestronglyMeasurable
    filter_upwards with x
    rw [Real.norm_of_nonneg (mul_nonneg (hr₀ _) (hη₀ _))]
    exact (mul_le_mul (hrM _) (hη₁ _) (hη₀ _) hM).trans_eq (mul_one M)
  have hEq : (∫ x, u x * q (x 0) * η (x 1)) = (∫ x, D x) + ∫ x, R x := by
    rw [← integral_add hDI hRI]
    apply integral_congr_ae
    filter_upwards with x
    dsimp only [D, R, ψ]
    rw [fderiv_planarTraceProduct_coordinate_zero hA hη, hDeriv]
    ring
  have hRBound : (∫ x, R x) ≤ M * ‖u‖ := by
    calc
      _ ≤ ∫ x, M * |u x| := by
        apply integral_mono_ae hRI ((L1.integrable_coeFn u).abs.const_mul M)
        filter_upwards [hu] with x hux
        dsimp only [R]
        rw [abs_of_nonneg hux]
        calc
          u x * (r (x 0) * η (x 1)) ≤ u x * (M * 1) := by
            apply mul_le_mul_of_nonneg_left _ hux
            exact mul_le_mul (hrM _) (hη₁ _) (hη₀ _) hM
          _ = M * u x := by ring
      _ = M * ‖u‖ := by
        rw [integral_const_mul, L1.norm_eq_integral_norm]
        simp only [Real.norm_eq_abs]
  rw [hEq]
  calc
    (∫ x, D x) + ∫ x, R x ≤ |(∫ x, D x)| + ∫ x, R x :=
      add_le_add (le_abs_self _) le_rfl
    _ ≤ U.variation.real univ + M * ‖u‖ := add_le_add hVar hRBound

private theorem integral_mul_traceKernel_coordinate_one_le
    (u : Lp ℝ 1 (volume : Measure Plane)) (U : VectorMeasure Plane Plane)
    [IsFiniteMeasure U.variation] (hU : HasPlanarDensityBoundary u U)
    (hu : ∀ᵐ x ∂(volume : Measure Plane), 0 ≤ u x)
    (A η q r : ℝ → ℝ) (hA : ContDiff ℝ 1 A) (hAC : HasCompactSupport A)
    (hA₁ : ∀ s, |A s| ≤ 1) (hη : ContDiff ℝ 1 η) (hηC : HasCompactSupport η)
    (hη₀ : ∀ s, 0 ≤ η s) (hη₁ : ∀ s, η s ≤ 1) (hr : ContDiff ℝ 1 r)
    {M : ℝ} (hr₀ : ∀ s, 0 ≤ r s) (hrM : ∀ s, r s ≤ M)
    (hDeriv : ∀ s, deriv A s = q s - r s) :
    (∫ x, u x * η (x 0) * q (x 1)) ≤ U.variation.real univ + M * ‖u‖ := by
  let ψ := planarTraceProduct η A
  have hψ : ContDiff ℝ 1 ψ := contDiff_planarTraceProduct hη hA
  have hψC : HasCompactSupport ψ := hasCompactSupport_planarTraceProduct hηC hAC
  have hψ₁ (x : Plane) : |ψ x| ≤ 1 := by
    change |η (x 0) * A (x 1)| ≤ 1
    rw [abs_mul, abs_of_nonneg (hη₀ _)]
    exact (mul_le_mul (hη₁ _) (hA₁ _) (abs_nonneg _) zero_le_one).trans_eq (one_mul 1)
  have hCoord : ‖coordinateVector (1 : Fin 2)‖ = 1 := by simp [coordinateVector, PiLp.norm_single]
  have hVar : |∫ x, u x * fderiv ℝ ψ x (coordinateVector 1)| ≤ U.variation.real univ := by
    have h := (planarVariationBound_of_hasPlanarDensityBoundary u U hU) ψ hψ hψC hψ₁
      (coordinateVector 1)
    simpa only [hCoord, mul_one] using h
  let D (x : Plane) := u x * fderiv ℝ ψ x (coordinateVector 1)
  let R (x : Plane) := u x * (η (x 0) * r (x 1))
  have hDI : Integrable D volume := by
    have hDc : Continuous (fun x : Plane => fderiv ℝ ψ x (coordinateVector 1)) :=
      (hψ.continuous_fderiv one_ne_zero).clm_apply continuous_const
    obtain ⟨C, hC⟩ := (hψC.fderiv_apply (𝕜 := ℝ) (coordinateVector 1)).exists_bound_of_continuous hDc
    exact (L1.integrable_coeFn u).mul_bdd hDc.aestronglyMeasurable (Eventually.of_forall hC)
  have hRI : Integrable R volume := by
    have hRc : Continuous (fun x : Plane => η (x 0) * r (x 1)) :=
      ((hη.continuous.comp (planarTraceCoordinate 0).continuous).mul
        (hr.continuous.comp (planarTraceCoordinate 1).continuous))
    apply (L1.integrable_coeFn u).mul_bdd hRc.aestronglyMeasurable
    filter_upwards with x
    rw [Real.norm_of_nonneg (mul_nonneg (hη₀ _) (hr₀ _))]
    exact (mul_le_mul (hη₁ _) (hrM _) (hr₀ _) zero_le_one).trans_eq (one_mul M)
  have hEq : (∫ x, u x * η (x 0) * q (x 1)) = (∫ x, D x) + ∫ x, R x := by
    rw [← integral_add hDI hRI]
    apply integral_congr_ae
    filter_upwards with x
    dsimp only [D, R, ψ]
    rw [fderiv_planarTraceProduct_coordinate_one hη hA, hDeriv]
    ring
  have hRBound : (∫ x, R x) ≤ M * ‖u‖ := by
    calc
      _ ≤ ∫ x, M * |u x| := by
        apply integral_mono_ae hRI ((L1.integrable_coeFn u).abs.const_mul M)
        filter_upwards [hu] with x hux
        dsimp only [R]
        rw [abs_of_nonneg hux]
        calc
          u x * (η (x 0) * r (x 1)) ≤ u x * (1 * M) := by
            apply mul_le_mul_of_nonneg_left _ hux
            exact mul_le_mul (hη₁ _) (hrM _) (hr₀ _) zero_le_one
          _ = M * u x := by ring
      _ = M * ‖u‖ := by
        rw [integral_const_mul, L1.norm_eq_integral_norm]
        simp only [Real.norm_eq_abs]
  rw [hEq]
  calc
    (∫ x, D x) + ∫ x, R x ≤ |(∫ x, D x)| + ∫ x, R x :=
      add_le_add (le_abs_self _) le_rfl
    _ ≤ U.variation.real univ + M * ‖u‖ := add_le_add hVar hRBound

private noncomputable def lowerTraceKernel (t : ℝ) (n : ℕ) (s : ℝ) : ℝ :=
  ((n : ℝ) + 1) * deriv Real.smoothTransition (((n : ℝ) + 1) * (s - t))

private noncomputable def upperTraceKernel (t : ℝ) (n : ℕ) (s : ℝ) : ℝ :=
  ((n : ℝ) + 1) * deriv Real.smoothTransition (((n : ℝ) + 1) * (t - s))

private noncomputable def lowerFixedTraceKernel (t s : ℝ) : ℝ :=
  deriv Real.smoothTransition (s - t)

private noncomputable def upperFixedTraceKernel (t s : ℝ) : ℝ :=
  deriv Real.smoothTransition (t - s)

private theorem lowerTraceKernel_nonneg (t : ℝ) (n : ℕ) (s : ℝ) :
    0 ≤ lowerTraceKernel t n s :=
  mul_nonneg (by positivity) Real.smoothTransition.monotone.deriv_nonneg

private theorem upperTraceKernel_nonneg (t : ℝ) (n : ℕ) (s : ℝ) :
    0 ≤ upperTraceKernel t n s :=
  mul_nonneg (by positivity) Real.smoothTransition.monotone.deriv_nonneg

private theorem continuous_lowerTraceKernel (t : ℝ) (n : ℕ) :
    Continuous (lowerTraceKernel t n) := by
  exact continuous_const.mul ((Real.smoothTransition.contDiff.continuous_deriv le_rfl).comp
    (continuous_const.mul (continuous_id.sub continuous_const)))

private theorem continuous_upperTraceKernel (t : ℝ) (n : ℕ) :
    Continuous (upperTraceKernel t n) := by
  exact continuous_const.mul ((Real.smoothTransition.contDiff.continuous_deriv le_rfl).comp
    (continuous_const.mul (continuous_const.sub continuous_id)))

private theorem lowerTraceKernel_le (t : ℝ) (n : ℕ) (s : ℝ) :
    lowerTraceKernel t n s ≤ ((n : ℝ) + 1) * planarBoxTransitionDerivBound := by
  unfold lowerTraceKernel
  exact mul_le_mul_of_nonneg_left
    ((le_abs_self _).trans (abs_deriv_smoothTransition_le_planarBoxTransitionDerivBound _))
    (by positivity)

private theorem upperTraceKernel_le (t : ℝ) (n : ℕ) (s : ℝ) :
    upperTraceKernel t n s ≤ ((n : ℝ) + 1) * planarBoxTransitionDerivBound := by
  unfold upperTraceKernel
  exact mul_le_mul_of_nonneg_left
    ((le_abs_self _).trans (abs_deriv_smoothTransition_le_planarBoxTransitionDerivBound _))
    (by positivity)

private noncomputable def stableLowerBoxTransition
    (i : Fin 2) (t : ℝ) (n : ℕ) (x : Plane) : ℝ :=
  Real.smoothTransition (((n : ℝ) + 1) * (x i - t))

private noncomputable def stableUpperBoxTransition
    (i : Fin 2) (t : ℝ) (n : ℕ) (x : Plane) : ℝ :=
  Real.smoothTransition (((n : ℝ) + 1) * (t - x i))

private theorem planarBoxCutoff_eq_stableTransitions (a b c d : ℝ) (n : ℕ) :
    planarBoxCutoff a b c d n = fun x =>
      stableLowerBoxTransition 0 a n x * stableUpperBoxTransition 0 b n x *
        (stableLowerBoxTransition 1 c n x * stableUpperBoxTransition 1 d n x) := by
  rfl

private theorem contDiff_stableLowerBoxTransition (i : Fin 2) (t : ℝ) (n : ℕ) :
    ContDiff ℝ 1 (stableLowerBoxTransition i t n) := by
  unfold stableLowerBoxTransition
  fun_prop

private theorem contDiff_stableUpperBoxTransition (i : Fin 2) (t : ℝ) (n : ℕ) :
    ContDiff ℝ 1 (stableUpperBoxTransition i t n) := by
  unfold stableUpperBoxTransition
  fun_prop

private theorem stableLowerBoxTransition_mem_Icc (i : Fin 2) (t : ℝ) (n : ℕ) (x : Plane) :
    stableLowerBoxTransition i t n x ∈ Icc (0 : ℝ) 1 :=
  ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩

private theorem stableUpperBoxTransition_mem_Icc (i : Fin 2) (t : ℝ) (n : ℕ) (x : Plane) :
    stableUpperBoxTransition i t n x ∈ Icc (0 : ℝ) 1 :=
  ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩

private theorem stableLowerBoxTransition_eq_zero_of_le (i : Fin 2) (t : ℝ) (n : ℕ)
    {x : Plane} (hx : x i ≤ t) : stableLowerBoxTransition i t n x = 0 := by
  exact Real.smoothTransition.zero_of_nonpos
    (mul_nonpos_of_nonneg_of_nonpos (by positivity) (sub_nonpos.mpr hx))

private theorem stableUpperBoxTransition_eq_zero_of_le (i : Fin 2) (t : ℝ) (n : ℕ)
    {x : Plane} (hx : t ≤ x i) : stableUpperBoxTransition i t n x = 0 := by
  exact Real.smoothTransition.zero_of_nonpos
    (mul_nonpos_of_nonneg_of_nonpos (by positivity) (sub_nonpos.mpr hx))

private theorem fderiv_stableLowerBoxTransition (i : Fin 2) (t : ℝ) (n : ℕ) (x : Plane) :
    fderiv ℝ (stableLowerBoxTransition i t n) x =
      lowerTraceKernel t n (x i) • (PiLp.proj 2 (fun _ : Fin 2 => ℝ) i : Plane →L[ℝ] ℝ) := by
  let k : ℝ := (n : ℝ) + 1
  let π : Plane →L[ℝ] ℝ := PiLp.proj 2 (fun _ : Fin 2 => ℝ) i
  have h : HasFDerivAt (fun p : Plane => k * (π p - t)) (k • π) x :=
    (π.hasFDerivAt.sub_const t).const_smul k
  have hs := (Real.smoothTransition.contDiff.differentiable one_ne_zero
    (k * (π x - t))).hasDerivAt
  change fderiv ℝ (Real.smoothTransition ∘ fun p : Plane => k * (π p - t)) x = _
  simpa [lowerTraceKernel, k, π, smul_smul, mul_comm] using (hs.comp_hasFDerivAt x h).fderiv

private theorem fderiv_stableUpperBoxTransition (i : Fin 2) (t : ℝ) (n : ℕ) (x : Plane) :
    fderiv ℝ (stableUpperBoxTransition i t n) x =
      (-upperTraceKernel t n (x i)) • (PiLp.proj 2 (fun _ : Fin 2 => ℝ) i : Plane →L[ℝ] ℝ) := by
  let k : ℝ := (n : ℝ) + 1
  let π : Plane →L[ℝ] ℝ := PiLp.proj 2 (fun _ : Fin 2 => ℝ) i
  have h : HasFDerivAt (fun p : Plane => k * (t - π p)) (k • (-π)) x :=
    (π.hasFDerivAt.const_sub t).const_smul k
  have hs := (Real.smoothTransition.contDiff.differentiable one_ne_zero
    (k * (t - π x))).hasDerivAt
  change fderiv ℝ (Real.smoothTransition ∘ fun p : Plane => k * (t - π p)) x = _
  have he := (hs.comp_hasFDerivAt x h).fderiv
  rw [he]
  simp only [smul_neg, smul_smul]
  rw [← neg_smul]
  unfold upperTraceKernel
  apply congrArg (fun r : ℝ => r • π)
  dsimp [k, π]
  ring_nf

private theorem norm_planarTraceCoordinate_le_one (i : Fin 2) :
    ‖(PiLp.proj 2 (fun _ : Fin 2 => ℝ) i : Plane →L[ℝ] ℝ)‖ ≤ 1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro x
  change ‖x i‖ ≤ 1 * ‖x‖
  simpa only [one_mul] using PiLp.norm_apply_le x i

private theorem norm_fderiv_stableLowerBoxTransition_le
    (i : Fin 2) (t : ℝ) (n : ℕ) (x : Plane) :
    ‖fderiv ℝ (stableLowerBoxTransition i t n) x‖ ≤ lowerTraceKernel t n (x i) := by
  rw [fderiv_stableLowerBoxTransition, norm_smul, Real.norm_of_nonneg (lowerTraceKernel_nonneg t n (x i))]
  exact mul_le_of_le_one_right (lowerTraceKernel_nonneg t n (x i)) (norm_planarTraceCoordinate_le_one i)

private theorem norm_fderiv_stableUpperBoxTransition_le
    (i : Fin 2) (t : ℝ) (n : ℕ) (x : Plane) :
    ‖fderiv ℝ (stableUpperBoxTransition i t n) x‖ ≤ upperTraceKernel t n (x i) := by
  rw [fderiv_stableUpperBoxTransition, norm_smul, Real.norm_eq_abs, abs_neg,
    abs_of_nonneg (upperTraceKernel_nonneg t n (x i))]
  exact mul_le_of_le_one_right (upperTraceKernel_nonneg t n (x i)) (norm_planarTraceCoordinate_le_one i)

private theorem stableTransition_product_le_intervalCutoff
    (i : Fin 2) (p q : ℝ) (n : ℕ) (x : Plane) :
    stableLowerBoxTransition i p n x * stableUpperBoxTransition i q n x ≤
      planarTraceIntervalCutoff p q (x i) := by
  by_cases hx : x i ∈ Icc p q
  · rw [planarTraceIntervalCutoff_eq_one hx]
    exact (mul_le_mul (stableLowerBoxTransition_mem_Icc i p n x).2
      (stableUpperBoxTransition_mem_Icc i q n x).2
      (stableUpperBoxTransition_mem_Icc i q n x).1 zero_le_one).trans_eq (one_mul 1)
  · simp only [mem_Icc, not_and_or] at hx
    rcases hx with hx | hx
    · rw [stableLowerBoxTransition_eq_zero_of_le i p n (le_of_not_ge hx), zero_mul]
      exact (planarTraceIntervalCutoff_mem_Icc p q (x i)).1
    · rw [stableUpperBoxTransition_eq_zero_of_le i q n (le_of_not_ge hx), mul_zero]
      exact (planarTraceIntervalCutoff_mem_Icc p q (x i)).1

private theorem norm_fderiv_planarBoxCutoff_le_traceKernels
    (a b c d : ℝ) (n : ℕ) (x : Plane) :
    ‖fderiv ℝ (planarBoxCutoff a b c d n) x‖ ≤
      lowerTraceKernel a n (x 0) * planarTraceIntervalCutoff c d (x 1) +
      upperTraceKernel b n (x 0) * planarTraceIntervalCutoff c d (x 1) +
      planarTraceIntervalCutoff a b (x 0) * lowerTraceKernel c n (x 1) +
      planarTraceIntervalCutoff a b (x 0) * upperTraceKernel d n (x 1) := by
  let L := stableLowerBoxTransition 0 a n
  let R := stableUpperBoxTransition 0 b n
  let B := stableLowerBoxTransition 1 c n
  let T := stableUpperBoxTransition 1 d n
  have hL := (contDiff_stableLowerBoxTransition 0 a n).differentiable one_ne_zero x
  have hR := (contDiff_stableUpperBoxTransition 0 b n).differentiable one_ne_zero x
  have hB := (contDiff_stableLowerBoxTransition 1 c n).differentiable one_ne_zero x
  have hT := (contDiff_stableUpperBoxTransition 1 d n).differentiable one_ne_zero x
  have hBase : ‖fderiv ℝ (planarBoxCutoff a b c d n) x‖ ≤
      |R x * (B x * T x)| * ‖fderiv ℝ L x‖ +
      |L x * (B x * T x)| * ‖fderiv ℝ R x‖ +
      |L x * R x * T x| * ‖fderiv ℝ B x‖ +
      |L x * R x * B x| * ‖fderiv ℝ T x‖ := by
    rw [planarBoxCutoff_eq_stableTransitions]
    change ‖fderiv ℝ ((L * R) * (B * T)) x‖ ≤ _
    rw [fderiv_mul (hL.mul hR) (hB.mul hT), fderiv_mul hL hR, fderiv_mul hB hT]
    calc
      _ ≤ ‖(L * R) x • (B x • fderiv ℝ T x + T x • fderiv ℝ B x)‖ +
          ‖(B * T) x • (L x • fderiv ℝ R x + R x • fderiv ℝ L x)‖ := norm_add_le _ _
      _ ≤ |(L * R) x| * ‖B x • fderiv ℝ T x + T x • fderiv ℝ B x‖ +
          |(B * T) x| * ‖L x • fderiv ℝ R x + R x • fderiv ℝ L x‖ := by
        exact add_le_add
          (by simpa only [Real.norm_eq_abs] using
            norm_smul_le ((L * R) x) (B x • fderiv ℝ T x + T x • fderiv ℝ B x))
          (by simpa only [Real.norm_eq_abs] using
            norm_smul_le ((B * T) x) (L x • fderiv ℝ R x + R x • fderiv ℝ L x))
      _ ≤ |(L * R) x| * (‖B x • fderiv ℝ T x‖ + ‖T x • fderiv ℝ B x‖) +
          |(B * T) x| * (‖L x • fderiv ℝ R x‖ + ‖R x • fderiv ℝ L x‖) := by
        gcongr <;> exact norm_add_le _ _
      _ ≤ |(L * R) x| * (|B x| * ‖fderiv ℝ T x‖ + |T x| * ‖fderiv ℝ B x‖) +
          |(B * T) x| * (|L x| * ‖fderiv ℝ R x‖ + |R x| * ‖fderiv ℝ L x‖) := by
        gcongr
        · simpa only [Real.norm_eq_abs] using norm_smul_le (B x) (fderiv ℝ T x)
        · simpa only [Real.norm_eq_abs] using norm_smul_le (T x) (fderiv ℝ B x)
        · simpa only [Real.norm_eq_abs] using norm_smul_le (L x) (fderiv ℝ R x)
        · simpa only [Real.norm_eq_abs] using norm_smul_le (R x) (fderiv ℝ L x)
      _ = _ := by simp only [Pi.mul_apply, abs_mul]; ring
  have hLR : L x * R x ≤ planarTraceIntervalCutoff a b (x 0) :=
    stableTransition_product_le_intervalCutoff 0 a b n x
  have hBT : B x * T x ≤ planarTraceIntervalCutoff c d (x 1) :=
    stableTransition_product_le_intervalCutoff 1 c d n x
  have hnonneg : 0 ≤ L x ∧ 0 ≤ R x ∧ 0 ≤ B x ∧ 0 ≤ T x :=
    ⟨(stableLowerBoxTransition_mem_Icc 0 a n x).1,
      (stableUpperBoxTransition_mem_Icc 0 b n x).1,
      (stableLowerBoxTransition_mem_Icc 1 c n x).1,
      (stableUpperBoxTransition_mem_Icc 1 d n x).1⟩
  have hL₁ := (stableLowerBoxTransition_mem_Icc 0 a n x).2
  have hR₁ := (stableUpperBoxTransition_mem_Icc 0 b n x).2
  have hB₁ := (stableLowerBoxTransition_mem_Icc 1 c n x).2
  have hT₁ := (stableUpperBoxTransition_mem_Icc 1 d n x).2
  have hEtaAB₀ := (planarTraceIntervalCutoff_mem_Icc a b (x 0)).1
  have hEtaCD₀ := (planarTraceIntervalCutoff_mem_Icc c d (x 1)).1
  have hCoeff₁ : R x * (B x * T x) ≤ planarTraceIntervalCutoff c d (x 1) := by
    exact (mul_le_mul hR₁ hBT (mul_nonneg hnonneg.2.2.1 hnonneg.2.2.2) zero_le_one).trans_eq
      (one_mul _)
  have hCoeff₂ : L x * (B x * T x) ≤ planarTraceIntervalCutoff c d (x 1) := by
    exact (mul_le_mul hL₁ hBT (mul_nonneg hnonneg.2.2.1 hnonneg.2.2.2) zero_le_one).trans_eq
      (one_mul _)
  have hCoeff₃ : L x * R x * T x ≤ planarTraceIntervalCutoff a b (x 0) := by
    exact (mul_le_mul hLR hT₁ hnonneg.2.2.2 hEtaAB₀).trans_eq (mul_one _)
  have hCoeff₄ : L x * R x * B x ≤ planarTraceIntervalCutoff a b (x 0) := by
    exact (mul_le_mul hLR hB₁ hnonneg.2.2.1 hEtaAB₀).trans_eq (mul_one _)
  have hTerm₁ : |R x * (B x * T x)| * ‖fderiv ℝ L x‖ ≤
      lowerTraceKernel a n (x 0) * planarTraceIntervalCutoff c d (x 1) := by
    rw [abs_of_nonneg (mul_nonneg hnonneg.2.1 (mul_nonneg hnonneg.2.2.1 hnonneg.2.2.2))]
    have h := mul_le_mul hCoeff₁ (norm_fderiv_stableLowerBoxTransition_le 0 a n x)
      (norm_nonneg _) hEtaCD₀
    simpa only [mul_comm] using h
  have hTerm₂ : |L x * (B x * T x)| * ‖fderiv ℝ R x‖ ≤
      upperTraceKernel b n (x 0) * planarTraceIntervalCutoff c d (x 1) := by
    rw [abs_of_nonneg (mul_nonneg hnonneg.1 (mul_nonneg hnonneg.2.2.1 hnonneg.2.2.2))]
    have h := mul_le_mul hCoeff₂ (norm_fderiv_stableUpperBoxTransition_le 0 b n x)
      (norm_nonneg _) hEtaCD₀
    simpa only [mul_comm] using h
  have hTerm₃ : |L x * R x * T x| * ‖fderiv ℝ B x‖ ≤
      planarTraceIntervalCutoff a b (x 0) * lowerTraceKernel c n (x 1) := by
    rw [abs_of_nonneg (mul_nonneg (mul_nonneg hnonneg.1 hnonneg.2.1) hnonneg.2.2.2)]
    exact mul_le_mul hCoeff₃ (norm_fderiv_stableLowerBoxTransition_le 1 c n x)
      (norm_nonneg _) hEtaAB₀
  have hTerm₄ : |L x * R x * B x| * ‖fderiv ℝ T x‖ ≤
      planarTraceIntervalCutoff a b (x 0) * upperTraceKernel d n (x 1) := by
    rw [abs_of_nonneg (mul_nonneg (mul_nonneg hnonneg.1 hnonneg.2.1) hnonneg.2.2.1)]
    exact mul_le_mul hCoeff₄ (norm_fderiv_stableUpperBoxTransition_le 1 d n x)
      (norm_nonneg _) hEtaAB₀
  calc
    _ ≤ _ := hBase
    _ ≤ _ := add_le_add (add_le_add (add_le_add hTerm₁ hTerm₂) hTerm₃) hTerm₄

private theorem contDiff_lowerFixedTraceKernel (t : ℝ) :
    ContDiff ℝ 1 (lowerFixedTraceKernel t) := by
  exact Real.smoothTransition.contDiff.deriv'.comp (contDiff_id.sub contDiff_const)

private theorem contDiff_upperFixedTraceKernel (t : ℝ) :
    ContDiff ℝ 1 (upperFixedTraceKernel t) := by
  exact Real.smoothTransition.contDiff.deriv'.comp (contDiff_const.sub contDiff_id)

private theorem lowerFixedTraceKernel_nonneg (t s : ℝ) :
    0 ≤ lowerFixedTraceKernel t s := Real.smoothTransition.monotone.deriv_nonneg

private theorem upperFixedTraceKernel_nonneg (t s : ℝ) :
    0 ≤ upperFixedTraceKernel t s := Real.smoothTransition.monotone.deriv_nonneg

private theorem lowerFixedTraceKernel_le (t s : ℝ) :
    lowerFixedTraceKernel t s ≤ planarBoxTransitionDerivBound :=
  (le_abs_self _).trans (abs_deriv_smoothTransition_le_planarBoxTransitionDerivBound _)

private theorem upperFixedTraceKernel_le (t s : ℝ) :
    upperFixedTraceKernel t s ≤ planarBoxTransitionDerivBound :=
  (le_abs_self _).trans (abs_deriv_smoothTransition_le_planarBoxTransitionDerivBound _)

private theorem deriv_lowerTracePrimitive_eq_kernel_sub (t : ℝ) (n : ℕ) (s : ℝ) :
    deriv (lowerTracePrimitive t n) s =
      lowerTraceKernel t n s - lowerFixedTraceKernel t s := by
  exact deriv_lowerTracePrimitive t n s

private theorem deriv_neg_upperTracePrimitive_eq_kernel_sub (t : ℝ) (n : ℕ) (s : ℝ) :
    deriv (fun r => -upperTracePrimitive t n r) s =
      upperTraceKernel t n s - upperFixedTraceKernel t s := by
  have hneg := ((contDiff_upperTracePrimitive t n).differentiable one_ne_zero s).hasDerivAt.neg.deriv
  rw [show (fun r => -upperTracePrimitive t n r) = -upperTracePrimitive t n from rfl,
    hneg, deriv_upperTracePrimitive]
  unfold upperTraceKernel upperFixedTraceKernel
  ring

private theorem integral_mul_lowerTraceKernel_coordinate_zero_le
    (u : Lp ℝ 1 (volume : Measure Plane)) (U : VectorMeasure Plane Plane)
    [IsFiniteMeasure U.variation] (hU : HasPlanarDensityBoundary u U)
    (hu : ∀ᵐ x ∂(volume : Measure Plane), 0 ≤ u x)
    (p q t : ℝ) (n : ℕ) :
    (∫ x, u x * lowerTraceKernel t n (x 0) * planarTraceIntervalCutoff p q (x 1)) ≤
      U.variation.real univ + planarBoxTransitionDerivBound * ‖u‖ := by
  exact integral_mul_traceKernel_coordinate_zero_le u U hU hu
    (lowerTracePrimitive t n) (planarTraceIntervalCutoff p q)
    (lowerTraceKernel t n) (lowerFixedTraceKernel t)
    (contDiff_lowerTracePrimitive t n) (hasCompactSupport_lowerTracePrimitive t n)
    (abs_lowerTracePrimitive_le_one t n)
    (contDiff_planarTraceIntervalCutoff p q) (hasCompactSupport_planarTraceIntervalCutoff p q)
    (fun s => (planarTraceIntervalCutoff_mem_Icc p q s).1)
    (fun s => (planarTraceIntervalCutoff_mem_Icc p q s).2)
    (contDiff_lowerFixedTraceKernel t) planarBoxTransitionDerivBound_nonneg
    (lowerFixedTraceKernel_nonneg t) (lowerFixedTraceKernel_le t)
    (deriv_lowerTracePrimitive_eq_kernel_sub t n)

private theorem integral_mul_upperTraceKernel_coordinate_zero_le
    (u : Lp ℝ 1 (volume : Measure Plane)) (U : VectorMeasure Plane Plane)
    [IsFiniteMeasure U.variation] (hU : HasPlanarDensityBoundary u U)
    (hu : ∀ᵐ x ∂(volume : Measure Plane), 0 ≤ u x)
    (p q t : ℝ) (n : ℕ) :
    (∫ x, u x * upperTraceKernel t n (x 0) * planarTraceIntervalCutoff p q (x 1)) ≤
      U.variation.real univ + planarBoxTransitionDerivBound * ‖u‖ := by
  exact integral_mul_traceKernel_coordinate_zero_le u U hU hu
    (fun s => -upperTracePrimitive t n s) (planarTraceIntervalCutoff p q)
    (upperTraceKernel t n) (upperFixedTraceKernel t)
    (contDiff_upperTracePrimitive t n).neg (hasCompactSupport_upperTracePrimitive t n).neg
    (fun s => by simpa only [abs_neg] using abs_upperTracePrimitive_le_one t n s)
    (contDiff_planarTraceIntervalCutoff p q) (hasCompactSupport_planarTraceIntervalCutoff p q)
    (fun s => (planarTraceIntervalCutoff_mem_Icc p q s).1)
    (fun s => (planarTraceIntervalCutoff_mem_Icc p q s).2)
    (contDiff_upperFixedTraceKernel t) planarBoxTransitionDerivBound_nonneg
    (upperFixedTraceKernel_nonneg t) (upperFixedTraceKernel_le t)
    (deriv_neg_upperTracePrimitive_eq_kernel_sub t n)

private theorem integral_mul_lowerTraceKernel_coordinate_one_le
    (u : Lp ℝ 1 (volume : Measure Plane)) (U : VectorMeasure Plane Plane)
    [IsFiniteMeasure U.variation] (hU : HasPlanarDensityBoundary u U)
    (hu : ∀ᵐ x ∂(volume : Measure Plane), 0 ≤ u x)
    (p q t : ℝ) (n : ℕ) :
    (∫ x, u x * planarTraceIntervalCutoff p q (x 0) * lowerTraceKernel t n (x 1)) ≤
      U.variation.real univ + planarBoxTransitionDerivBound * ‖u‖ := by
  exact integral_mul_traceKernel_coordinate_one_le u U hU hu
    (lowerTracePrimitive t n) (planarTraceIntervalCutoff p q)
    (lowerTraceKernel t n) (lowerFixedTraceKernel t)
    (contDiff_lowerTracePrimitive t n) (hasCompactSupport_lowerTracePrimitive t n)
    (abs_lowerTracePrimitive_le_one t n)
    (contDiff_planarTraceIntervalCutoff p q) (hasCompactSupport_planarTraceIntervalCutoff p q)
    (fun s => (planarTraceIntervalCutoff_mem_Icc p q s).1)
    (fun s => (planarTraceIntervalCutoff_mem_Icc p q s).2)
    (contDiff_lowerFixedTraceKernel t)
    (lowerFixedTraceKernel_nonneg t) (lowerFixedTraceKernel_le t)
    (deriv_lowerTracePrimitive_eq_kernel_sub t n)

private theorem integral_mul_upperTraceKernel_coordinate_one_le
    (u : Lp ℝ 1 (volume : Measure Plane)) (U : VectorMeasure Plane Plane)
    [IsFiniteMeasure U.variation] (hU : HasPlanarDensityBoundary u U)
    (hu : ∀ᵐ x ∂(volume : Measure Plane), 0 ≤ u x)
    (p q t : ℝ) (n : ℕ) :
    (∫ x, u x * planarTraceIntervalCutoff p q (x 0) * upperTraceKernel t n (x 1)) ≤
      U.variation.real univ + planarBoxTransitionDerivBound * ‖u‖ := by
  exact integral_mul_traceKernel_coordinate_one_le u U hU hu
    (fun s => -upperTracePrimitive t n s) (planarTraceIntervalCutoff p q)
    (upperTraceKernel t n) (upperFixedTraceKernel t)
    (contDiff_upperTracePrimitive t n).neg (hasCompactSupport_upperTracePrimitive t n).neg
    (fun s => by simpa only [abs_neg] using abs_upperTracePrimitive_le_one t n s)
    (contDiff_planarTraceIntervalCutoff p q) (hasCompactSupport_planarTraceIntervalCutoff p q)
    (fun s => (planarTraceIntervalCutoff_mem_Icc p q s).1)
    (fun s => (planarTraceIntervalCutoff_mem_Icc p q s).2)
    (contDiff_upperFixedTraceKernel t)
    (upperFixedTraceKernel_nonneg t) (upperFixedTraceKernel_le t)
    (deriv_neg_upperTracePrimitive_eq_kernel_sub t n)

set_option maxHeartbeats 1000000 in
/-- For a nonnegative density, the four transition layers of a fixed box cost
at most four copies of the total variation plus four fixed-profile `L¹` terms. -/
theorem integral_mul_norm_fderiv_planarBoxCutoff_le_variation_add_norm
    (u : Lp ℝ 1 (volume : Measure Plane)) (U : VectorMeasure Plane Plane)
    [IsFiniteMeasure U.variation] (hU : HasPlanarDensityBoundary u U)
    (hu : ∀ᵐ x ∂(volume : Measure Plane), 0 ≤ u x)
    (a b c d : ℝ) (n : ℕ) :
    (∫ x, u x * ‖fderiv ℝ (planarBoxCutoff a b c d n) x‖) ≤
      4 * U.variation.real univ + 4 * planarBoxTransitionDerivBound * ‖u‖ := by
  let η₀ := planarTraceIntervalCutoff a b
  let η₁ := planarTraceIntervalCutoff c d
  let F₁ (x : Plane) := u x * lowerTraceKernel a n (x 0) * η₁ (x 1)
  let F₂ (x : Plane) := u x * upperTraceKernel b n (x 0) * η₁ (x 1)
  let F₃ (x : Plane) := u x * η₀ (x 0) * lowerTraceKernel c n (x 1)
  let F₄ (x : Plane) := u x * η₀ (x 0) * upperTraceKernel d n (x 1)
  have hInt₀ (q : ℝ → ℝ) (hqC : Continuous q) (hq₀ : ∀ s, 0 ≤ q s)
      (hqB : ∀ s, q s ≤ ((n : ℝ) + 1) * planarBoxTransitionDerivBound)
      (p r : ℝ) : Integrable (fun x : Plane => u x * q (x 0) * planarTraceIntervalCutoff p r (x 1)) volume := by
    have hC : Continuous (fun x : Plane => q (x 0) * planarTraceIntervalCutoff p r (x 1)) :=
      (hqC.comp (planarTraceCoordinate 0).continuous).mul
        ((contDiff_planarTraceIntervalCutoff p r).continuous.comp (planarTraceCoordinate 1).continuous)
    have hBound (x : Plane) :
        ‖q (x 0) * planarTraceIntervalCutoff p r (x 1)‖ ≤
          ((n : ℝ) + 1) * planarBoxTransitionDerivBound := by
      rw [Real.norm_of_nonneg (mul_nonneg (hq₀ _) (planarTraceIntervalCutoff_mem_Icc p r _).1)]
      exact (mul_le_mul (hqB _) (planarTraceIntervalCutoff_mem_Icc p r _).2
        (planarTraceIntervalCutoff_mem_Icc p r _).1
        (mul_nonneg (by positivity) planarBoxTransitionDerivBound_nonneg)).trans_eq (mul_one _)
    simpa only [mul_assoc] using
      (L1.integrable_coeFn u).mul_bdd hC.aestronglyMeasurable (Eventually.of_forall hBound)
  have hInt₁ (q : ℝ → ℝ) (hqC : Continuous q) (hq₀ : ∀ s, 0 ≤ q s)
      (hqB : ∀ s, q s ≤ ((n : ℝ) + 1) * planarBoxTransitionDerivBound)
      (p r : ℝ) : Integrable (fun x : Plane => u x * planarTraceIntervalCutoff p r (x 0) * q (x 1)) volume := by
    have hC : Continuous (fun x : Plane => planarTraceIntervalCutoff p r (x 0) * q (x 1)) :=
      ((contDiff_planarTraceIntervalCutoff p r).continuous.comp (planarTraceCoordinate 0).continuous).mul
        (hqC.comp (planarTraceCoordinate 1).continuous)
    have hBound (x : Plane) :
        ‖planarTraceIntervalCutoff p r (x 0) * q (x 1)‖ ≤
          ((n : ℝ) + 1) * planarBoxTransitionDerivBound := by
      rw [Real.norm_of_nonneg (mul_nonneg (planarTraceIntervalCutoff_mem_Icc p r _).1 (hq₀ _))]
      exact (mul_le_mul (planarTraceIntervalCutoff_mem_Icc p r _).2 (hqB _) (hq₀ _) zero_le_one).trans_eq
        (one_mul _)
    simpa only [mul_assoc] using
      (L1.integrable_coeFn u).mul_bdd hC.aestronglyMeasurable (Eventually.of_forall hBound)
  have hF₁ : Integrable F₁ volume :=
    hInt₀ (lowerTraceKernel a n) (continuous_lowerTraceKernel a n)
      (lowerTraceKernel_nonneg a n) (lowerTraceKernel_le a n) c d
  have hF₂ : Integrable F₂ volume :=
    hInt₀ (upperTraceKernel b n) (continuous_upperTraceKernel b n)
      (upperTraceKernel_nonneg b n) (upperTraceKernel_le b n) c d
  have hF₃ : Integrable F₃ volume :=
    hInt₁ (lowerTraceKernel c n) (continuous_lowerTraceKernel c n)
      (lowerTraceKernel_nonneg c n) (lowerTraceKernel_le c n) a b
  have hF₄ : Integrable F₄ volume :=
    hInt₁ (upperTraceKernel d n) (continuous_upperTraceKernel d n)
      (upperTraceKernel_nonneg d n) (upperTraceKernel_le d n) a b
  have hSum : Integrable (fun x => ((F₁ x + F₂ x) + F₃ x) + F₄ x) volume :=
    ((hF₁.add hF₂).add hF₃).add hF₄
  have hMain : Integrable (fun x => u x * ‖fderiv ℝ (planarBoxCutoff a b c d n) x‖) volume := by
    apply hSum.mono'
    · exact (L1.integrable_coeFn u).aestronglyMeasurable.mul
        ((contDiff_planarBoxCutoff a b c d n).continuous_fderiv one_ne_zero).norm.aestronglyMeasurable
    · filter_upwards [hu] with x hux
      rw [Real.norm_of_nonneg (mul_nonneg hux (norm_nonneg _))]
      have h := mul_le_mul_of_nonneg_left
        (norm_fderiv_planarBoxCutoff_le_traceKernels a b c d n x) hux
      simpa only [F₁, F₂, F₃, F₄, η₀, η₁, mul_add, mul_assoc] using h
  calc
    _ ≤ ∫ x, ((F₁ x + F₂ x) + F₃ x) + F₄ x := by
      apply integral_mono_ae hMain hSum
      filter_upwards [hu] with x hux
      have h := mul_le_mul_of_nonneg_left
        (norm_fderiv_planarBoxCutoff_le_traceKernels a b c d n x) hux
      simpa only [F₁, F₂, F₃, F₄, η₀, η₁, mul_add, mul_assoc] using h
    _ = (((∫ x, F₁ x) + ∫ x, F₂ x) + ∫ x, F₃ x) + ∫ x, F₄ x := by
      have h₁₂₃₄ := integral_add ((hF₁.add hF₂).add hF₃) hF₄
      have h₁₂₃ := integral_add (hF₁.add hF₂) hF₃
      have h₁₂ := integral_add hF₁ hF₂
      calc
        _ = (∫ x, ((F₁ + F₂) + F₃) x) + ∫ x, F₄ x := by
          simpa only [Pi.add_apply] using h₁₂₃₄
        _ = ((∫ x, (F₁ + F₂) x) + ∫ x, F₃ x) + ∫ x, F₄ x := by
          simpa only [Pi.add_apply] using congrArg (fun z : ℝ => z + ∫ x, F₄ x) h₁₂₃
        _ = _ := by
          simpa only [Pi.add_apply] using congrArg
            (fun z : ℝ => (z + ∫ x, F₃ x) + ∫ x, F₄ x) h₁₂
    _ ≤ ((U.variation.real univ + planarBoxTransitionDerivBound * ‖u‖) +
          (U.variation.real univ + planarBoxTransitionDerivBound * ‖u‖)) +
        (U.variation.real univ + planarBoxTransitionDerivBound * ‖u‖) +
        (U.variation.real univ + planarBoxTransitionDerivBound * ‖u‖) := by
      exact add_le_add
        (add_le_add
          (add_le_add
            (integral_mul_lowerTraceKernel_coordinate_zero_le u U hU hu c d a n)
            (integral_mul_upperTraceKernel_coordinate_zero_le u U hU hu c d b n))
          (integral_mul_lowerTraceKernel_coordinate_one_le u U hU hu a b c n))
        (integral_mul_upperTraceKernel_coordinate_one_le u U hU hu a b d n)
    _ = _ := by ring

set_option maxHeartbeats 1000000 in
/-- Restriction of a nonnegative planar density to a fixed open rectangle has
boundary mass controlled linearly by the original variation and `L¹` mass. -/
theorem exists_planarBoxRestrict_boundary_mass_le_variation_add_norm
    (u : Lp ℝ 1 (volume : Measure Plane)) (U : VectorMeasure Plane Plane)
    [IsFiniteMeasure U.variation] (hU : HasPlanarDensityBoundary u U)
    {a b c d : ℝ} (_hab : a < b) (_hcd : c < d)
    (hu : ∀ᵐ x ∂(volume : Measure Plane), 0 ≤ u x) :
    ∃ W : VectorMeasure Plane Plane, IsFiniteMeasure W.variation ∧
      HasPlanarDensityBoundary
        (planarDensitySplice (planarOpenBox a b c d)
          (measurableSet_planarOpenBox a b c d) 0 u) W ∧
      W.variation.real univ ≤
        9 * U.variation.real univ + 8 * planarBoxTransitionDerivBound * ‖u‖ := by
  let S := planarOpenBox a b c d
  let hS := measurableSet_planarOpenBox a b c d
  let Z : VectorMeasure Plane Plane := 0
  let : IsFiniteMeasure Z.variation := by
    change IsFiniteMeasure (0 : VectorMeasure Plane Plane).variation
    rw [VectorMeasure.variation_zero]
    infer_instance
  have hZ : HasPlanarDensityBoundary (0 : Lp ℝ 1 (volume : Measure Plane)) Z := by
    intro ω _ _
    simp [Z, vectorMeasureOneFormEval_zero]
  have hDeriv (n : ℕ) : ∃ C : ℝ, ∀ x, ‖fderiv ℝ (planarBoxCutoff a b c d n) x‖ ≤ C := by
    refine ⟨4 * (((n : ℝ) + 1) * planarBoxTransitionDerivBound), fun x => ?_⟩
    apply (norm_fderiv_planarBoxCutoff_le_traceKernels a b c d n x).trans
    have hTerm (q η : ℝ) (hq₀ : 0 ≤ q)
        (hq : q ≤ ((n : ℝ) + 1) * planarBoxTransitionDerivBound)
        (hη₀ : 0 ≤ η) (hη : η ≤ 1) :
        q * η ≤ ((n : ℝ) + 1) * planarBoxTransitionDerivBound :=
      (mul_le_mul hq hη hη₀
        (mul_nonneg (by positivity) planarBoxTransitionDerivBound_nonneg)).trans_eq (mul_one _)
    have h₁ := hTerm _ _ (lowerTraceKernel_nonneg a n (x 0)) (lowerTraceKernel_le a n (x 0))
      (planarTraceIntervalCutoff_mem_Icc c d (x 1)).1 (planarTraceIntervalCutoff_mem_Icc c d (x 1)).2
    have h₂ := hTerm _ _ (upperTraceKernel_nonneg b n (x 0)) (upperTraceKernel_le b n (x 0))
      (planarTraceIntervalCutoff_mem_Icc c d (x 1)).1 (planarTraceIntervalCutoff_mem_Icc c d (x 1)).2
    have h₃' := hTerm _ _ (lowerTraceKernel_nonneg c n (x 1)) (lowerTraceKernel_le c n (x 1))
      (planarTraceIntervalCutoff_mem_Icc a b (x 0)).1 (planarTraceIntervalCutoff_mem_Icc a b (x 0)).2
    have h₃ : planarTraceIntervalCutoff a b (x 0) * lowerTraceKernel c n (x 1) ≤
        ((n : ℝ) + 1) * planarBoxTransitionDerivBound := by simpa only [mul_comm] using h₃'
    have h₄' := hTerm _ _ (upperTraceKernel_nonneg d n (x 1)) (upperTraceKernel_le d n (x 1))
      (planarTraceIntervalCutoff_mem_Icc a b (x 0)).1 (planarTraceIntervalCutoff_mem_Icc a b (x 0)).2
    have h₄ : planarTraceIntervalCutoff a b (x 0) * upperTraceKernel d n (x 1) ≤
        ((n : ℝ) + 1) * planarBoxTransitionDerivBound := by simpa only [mul_comm] using h₄'
    linarith
  let J := 4 * U.variation.real univ + 4 * planarBoxTransitionDerivBound * ‖u‖
  have hErr (n : ℕ) :
      (∫ x, |u x - (0 : Lp ℝ 1 (volume : Measure Plane)) x| *
        ‖fderiv ℝ (planarBoxCutoff a b c d n) x‖) ≤ J := by
    calc
      _ = ∫ x, u x * ‖fderiv ℝ (planarBoxCutoff a b c d n) x‖ := by
        apply integral_congr_ae
        filter_upwards [Lp.coeFn_zero (E := ℝ) (p := 1) (μ := (volume : Measure Plane)), hu] with x hx hux
        have hx' : (0 : Lp ℝ 1 (volume : Measure Plane)) x = (0 : ℝ) := hx
        rw [hx', sub_zero, abs_of_nonneg hux]
      _ ≤ _ := integral_mul_norm_fderiv_planarBoxCutoff_le_variation_add_norm u U hU hu a b c d n
  obtain ⟨W, hWfin, hW, hMass⟩ := exists_planarDensitySplice_boundary_mass_le
    (0 : Lp ℝ 1 (volume : Measure Plane)) u Z U hZ hU S hS
    (planarBoxCutoff a b c d) (contDiff_planarBoxCutoff a b c d)
    (planarBoxCutoff_mem_Icc a b c d) hDeriv (tendsto_planarBoxCutoff a b c d)
    (J := J) (Filter.Frequently.of_forall hErr)
  refine ⟨W, hWfin, hW, hMass.trans ?_⟩
  have hZero : Z.variation.real Sᶜ = 0 := by
    simp [Z, VectorMeasure.variation_zero, Measure.real_def]
  have hRegion : U.variation.real S ≤ U.variation.real univ := measureReal_mono (subset_univ _)
  rw [hZero, zero_add]
  dsimp only [J]
  linarith

end MinMax.FlatTorus
