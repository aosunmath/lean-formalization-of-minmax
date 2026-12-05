import MinMax.FlatTorus.MetricCurrentL1CoordinateContinuity
import Mathlib.MeasureTheory.Function.Holder

/-!
# Borel restriction of metric one-currents

The coefficient action extended to the control `L¹` space packages a Borel
restriction as an actual metric one-current.  Locality is recovered by viewing
multiplication by a fixed Lipschitz coefficient as a bounded map on `L¹` and
using density of Lipschitz coefficients.
-/

namespace MinMax.MetricCurrent

open Filter Function MeasureTheory Set Topology
open scoped ENNReal NNReal

variable {X : Type*} [MetricSpace X] [CompactSpace X]
  [MeasurableSpace X] [BorelSpace X]

namespace LipschitzTest

/-- The product of two real Lipschitz tests on a compact metric space. -/
noncomputable def mul (f g : LipschitzTest X) : LipschitzTest X := by
  let fb : BoundedContinuousFunction X ℝ := BoundedContinuousFunction.mkOfCompact
    ⟨f, f.lipschitzWith.continuous⟩
  let gb : BoundedContinuousFunction X ℝ := BoundedContinuousFunction.mkOfCompact
    ⟨g, g.lipschitzWith.continuous⟩
  refine ⟨fun x => f x * g x,
    ‖fb‖₊ * g.lipschitzConstant + ‖gb‖₊ * f.lipschitzConstant, ?_⟩
  apply LipschitzWith.of_dist_le_mul
  intro x y
  have hfx : |f x| ≤ ‖fb‖ := by
    change |fb x| ≤ ‖fb‖
    simpa only [Real.norm_eq_abs] using fb.norm_coe_le_norm x
  have hgy : |g y| ≤ ‖gb‖ := by
    change |gb y| ≤ ‖gb‖
    simpa only [Real.norm_eq_abs] using gb.norm_coe_le_norm y
  have hg := g.lipschitzWith.dist_le_mul x y
  have hf := f.lipschitzWith.dist_le_mul x y
  rw [Real.dist_eq] at hg hf ⊢
  calc
    |f x * g x - f y * g y| =
        |f x * (g x - g y) + g y * (f x - f y)| := by ring_nf
    _ ≤ |f x| * |g x - g y| + |g y| * |f x - f y| := by
      simpa only [abs_mul] using abs_add_le (f x * (g x - g y)) (g y * (f x - f y))
    _ ≤ ‖fb‖ * ((g.lipschitzConstant : ℝ) * dist x y) +
        ‖gb‖ * ((f.lipschitzConstant : ℝ) * dist x y) := by
      exact add_le_add
        (mul_le_mul hfx hg (abs_nonneg _) (norm_nonneg _))
        (mul_le_mul hgy hf (abs_nonneg _) (norm_nonneg _))
    _ = ((‖fb‖₊ * g.lipschitzConstant +
        ‖gb‖₊ * f.lipschitzConstant : ℝ≥0) : ℝ) * dist x y := by
      simp only [NNReal.coe_add, NNReal.coe_mul, coe_nnnorm]
      ring

omit [MeasurableSpace X] [BorelSpace X] in
@[simp] theorem coe_mul (f g : LipschitzTest X) :
    ⇑(f.mul g) = fun x => f x * g x := by
  funext x
  rfl

end LipschitzTest

namespace MetricOneCurrent

private theorem integrable_lipschitzTest (μ : FiniteMeasure X)
    (f : LipschitzTest X) : Integrable f (μ : Measure X) := by
  let g : C(X, ℝ) := ⟨f, f.lipschitzWith.continuous⟩
  exact (BoundedContinuousFunction.mkOfCompact g).integrable (μ := (μ : Measure X))

private theorem lipschitzToL1_eq_continuousToLp (μ : FiniteMeasure X)
    (f : LipschitzTest X) :
    lipschitzToL1 μ f =
      ContinuousMap.toLp 1 (μ : Measure X) ℝ ⟨f, f.lipschitzWith.continuous⟩ := by
  apply Lp.ext
  exact (Integrable.coeFn_toL1 (integrable_lipschitzTest μ f)).trans
    (ContinuousMap.coeFn_toLp (p := 1) (𝕜 := ℝ) (μ : Measure X)
      (⟨f, f.lipschitzWith.continuous⟩ : C(X, ℝ))).symm

/-- A Lipschitz coefficient regarded as an `L∞` class. -/
private noncomputable def lipschitzToLpTop (μ : FiniteMeasure X)
    (f : LipschitzTest X) : Lp ℝ ∞ (μ : Measure X) :=
  ContinuousMap.toLp ∞ (μ : Measure X) ℝ ⟨f, f.lipschitzWith.continuous⟩

/-- Multiplication by a fixed Lipschitz coefficient as a bounded operator on
the control `L¹` space. -/
private noncomputable def l1Multiplier (μ : FiniteMeasure X)
    (f : LipschitzTest X) :
    (X →₁[(μ : Measure X)] ℝ) →L[ℝ] (X →₁[(μ : Measure X)] ℝ) :=
  ((ContinuousLinearMap.mul ℝ ℝ).holderL (μ : Measure X) ∞ 1 1)
    (lipschitzToLpTop μ f)

private theorem l1Multiplier_coeFn (μ : FiniteMeasure X)
    (f : LipschitzTest X) (u : X →₁[(μ : Measure X)] ℝ) :
    (fun x => l1Multiplier μ f u x) =ᵐ[(μ : Measure X)]
      fun x => f x * u x := by
  have hHolder := (ContinuousLinearMap.mul ℝ ℝ).coeFn_holder
    (r := (1 : ℝ≥0∞)) (lipschitzToLpTop μ f) u
  have hTop := ContinuousMap.coeFn_toLp (p := ∞) (𝕜 := ℝ)
    (μ : Measure X) (⟨f, f.lipschitzWith.continuous⟩ : C(X, ℝ))
  filter_upwards [hHolder, hTop] with x hx hfx
  change lipschitzToLpTop μ f x = f x at hfx
  rw [show l1Multiplier μ f u =
      (ContinuousLinearMap.mul ℝ ℝ).holder 1 (lipschitzToLpTop μ f) u by
        exact ContinuousLinearMap.holderL_apply_apply _ _ _ _ _ _ _, hx, hfx]
  rfl

private theorem l1Multiplier_lipschitz (μ : FiniteMeasure X)
    (f g : LipschitzTest X) :
    l1Multiplier μ f (lipschitzToL1 μ g) = lipschitzToL1 μ (f.mul g) := by
  apply Lp.ext
  filter_upwards [l1Multiplier_coeFn μ f (lipschitzToL1 μ g),
    Integrable.coeFn_toL1 (integrable_lipschitzTest μ g),
    Integrable.coeFn_toL1 (integrable_lipschitzTest μ (f.mul g))]
      with x hMul hg hfg
  change lipschitzToL1 μ g x = g x at hg
  change lipschitzToL1 μ (f.mul g) x = (f.mul g) x at hfg
  rw [hMul, hg, hfg]
  rfl

private theorem l1Multiplier_indicator (μ : FiniteMeasure X)
    (f : LipschitzTest X) (A : Set X) (hA : MeasurableSet A) :
    l1Multiplier μ f
        (indicatorConstLp (μ := (μ : Measure X)) 1 hA (by finiteness) (1 : ℝ)) =
      l1Restriction (μ : Measure X) A hA (lipschitzToL1 μ f) := by
  apply Lp.ext
  filter_upwards [l1Multiplier_coeFn μ f
      (indicatorConstLp (μ := (μ : Measure X)) 1 hA (by finiteness) (1 : ℝ)),
    indicatorConstLp_coeFn (p := (1 : ℝ≥0∞)) (μ := (μ : Measure X))
      (hs := hA) (hμs := by finiteness) (c := (1 : ℝ)),
    l1Restriction_coeFn (μ : Measure X) A hA (lipschitzToL1 μ f),
    Integrable.coeFn_toL1 (integrable_lipschitzTest μ f)]
      with x hMul hOne hRestrict hf
  change lipschitzToL1 μ f x = f x at hf
  rw [hMul, hOne, hRestrict]
  by_cases hx : x ∈ A <;> simp [hx, hf]

/-- The `L¹` coefficient action is homogeneous in the coordinate variable. -/
theorem l1CoefficientAction_smul_coordinate (T : MetricOneCurrent X)
    [(T.control : Measure X).WeaklyRegular] (c : ℝ) (π : LipschitzTest X) :
    T.l1CoefficientAction (π.smul c) = c • T.l1CoefficientAction π := by
  symm
  apply T.l1CoefficientAction_unique
  intro f
  simp only [smul_apply, T.l1CoefficientAction_lipschitz,
    T.smul_right, smul_eq_mul]

/-- Restricting a Lipschitz coefficient to a Borel set preserves the locality
axiom of the original current. -/
theorem restrictedCoefficientAction_eq_zero_of_locally_constant
    (T : MetricOneCurrent X) [(T.control : Measure X).WeaklyRegular]
    (A : Set X) (hA : MeasurableSet A) (f π : LipschitzTest X) (c : ℝ)
    (U : Set X) (hU : IsOpen U) (hπ : ∀ x ∈ U, π x = c)
    (hf : ∀ x, f x ≠ 0 → x ∈ U) :
    T.restrictedCoefficientAction π (lipschitzToL1 T.control f) A hA = 0 := by
  let M := l1Multiplier T.control f
  have hFunctional : (T.l1CoefficientAction π).comp M = 0 := by
    apply coefficientFunctional_ext (T.control : Measure X)
    intro g
    simp only [ContinuousLinearMap.comp_apply, zero_apply]
    dsimp only [M]
    rw [← lipschitzToL1_eq_continuousToLp, l1Multiplier_lipschitz,
      T.l1CoefficientAction_lipschitz]
    apply T.locality (f.mul g) π c U hU hπ
    intro x hx
    exact hf x (fun hfx => hx (by simp [hfx]))
  have hEval := DFunLike.congr_fun hFunctional
    (indicatorConstLp (μ := (T.control : Measure X)) 1 hA (by finiteness) (1 : ℝ))
  rw [ContinuousLinearMap.comp_apply] at hEval
  dsimp only [M] at hEval
  rw [l1Multiplier_indicator] at hEval
  simpa only [restrictedCoefficientAction, zero_apply] using hEval

omit [MetricSpace X] [CompactSpace X] [BorelSpace X] in
private theorem l1Restriction_add (μ : Measure X) (A : Set X)
    (hA : MeasurableSet A) (u v : X →₁[μ] ℝ) :
    l1Restriction μ A hA (u + v) =
      l1Restriction μ A hA u + l1Restriction μ A hA v := by
  apply Lp.ext
  filter_upwards [l1Restriction_coeFn μ A hA (u + v),
    l1Restriction_coeFn μ A hA u, l1Restriction_coeFn μ A hA v,
    Lp.coeFn_add u v,
    Lp.coeFn_add (l1Restriction μ A hA u) (l1Restriction μ A hA v)]
      with x hRestrict hU hV hAdd hResult
  rw [hRestrict, hResult, Pi.add_apply, hU, hV]
  by_cases hx : x ∈ A
  · simp only [indicator_of_mem hx]
    simpa only [Pi.add_apply] using hAdd
  · simp [hx]

omit [MetricSpace X] [CompactSpace X] [BorelSpace X] in
private theorem l1Restriction_smul (μ : Measure X) (A : Set X)
    (hA : MeasurableSet A) (c : ℝ) (u : X →₁[μ] ℝ) :
    l1Restriction μ A hA (c • u) = c • l1Restriction μ A hA u := by
  apply Lp.ext
  filter_upwards [l1Restriction_coeFn μ A hA (c • u),
    l1Restriction_coeFn μ A hA u, Lp.coeFn_smul c u,
    Lp.coeFn_smul c (l1Restriction μ A hA u)]
      with x hRestrict hU hSmul hResult
  rw [hRestrict, hResult, Pi.smul_apply, hU]
  by_cases hx : x ∈ A
  · simp only [indicator_of_mem hx]
    simpa only [Pi.smul_apply] using hSmul
  · simp [hx]

/-- Restriction of a metric one-current to a Borel set.  Its action is the
weighted `L¹` coefficient action and its control is exactly the restricted
original control measure. -/
noncomputable def restrictBorel (T : MetricOneCurrent X)
    [(T.control : Measure X).WeaklyRegular] (A : Set X) (hA : MeasurableSet A) :
    MetricOneCurrent X where
  action f π := T.restrictedCoefficientAction π (lipschitzToL1 T.control f) A hA
  control := T.control.restrict A
  add_left := by
    intro f g π
    simp only [restrictedCoefficientAction, lipschitzToL1_add,
      l1Restriction_add, map_add]
  smul_left := by
    intro c f π
    simp only [restrictedCoefficientAction, lipschitzToL1_smul,
      l1Restriction_smul, map_smul, smul_eq_mul]
  add_right := by
    intro f π ρ
    simp only [restrictedCoefficientAction, T.l1CoefficientAction_add_coordinate,
      add_apply]
  smul_right := by
    intro c f π
    simp only [restrictedCoefficientAction, T.l1CoefficientAction_smul_coordinate,
      smul_apply, smul_eq_mul]
  locality := by
    intro f π c U hU hπ hf
    exact T.restrictedCoefficientAction_eq_zero_of_locally_constant
      A hA f π c U hU hπ hf
  coordinate_continuous := by
    intro f πs π K hK hπ
    exact T.tendsto_l1CoefficientAction
      (l1Restriction (T.control : Measure X) A hA (lipschitzToL1 T.control f))
      πs π K hK hπ
  mass_le := by
    intro f π
    have hBound := T.abs_restrictedCoefficientAction_le π
      (lipschitzToL1 T.control f) A hA
    rw [FiniteMeasure.restrict_measure_eq]
    refine hBound.trans_eq (congrArg ((π.lipschitzConstant : ℝ) * ·) ?_)
    apply integral_congr_ae
    have hCoe := Integrable.coeFn_toL1 (integrable_lipschitzTest T.control f)
    filter_upwards [hCoe.filter_mono (ae_mono Measure.restrict_le_self)] with x hx
    change lipschitzToL1 T.control f x = f x at hx
    rw [hx, Real.norm_eq_abs]

@[simp] theorem restrictBorel_control (T : MetricOneCurrent X)
    [(T.control : Measure X).WeaklyRegular] (A : Set X) (hA : MeasurableSet A) :
    (T.restrictBorel A hA).control = T.control.restrict A := rfl

@[simp] theorem restrictBorel_action (T : MetricOneCurrent X)
    [(T.control : Measure X).WeaklyRegular] (A : Set X) (hA : MeasurableSet A)
    (f π : LipschitzTest X) :
    (T.restrictBorel A hA).action f π =
      T.restrictedCoefficientAction π (lipschitzToL1 T.control f) A hA := rfl

/-- Coordinate continuity of the restricted current, stated directly in terms
of the weighted Borel action. -/
theorem restrictBorel_coordinate_continuous (T : MetricOneCurrent X)
    [(T.control : Measure X).WeaklyRegular] (A : Set X) (hA : MeasurableSet A)
    (f : LipschitzTest X) (πs : ℕ → LipschitzTest X) (π : LipschitzTest X)
    (K : ℝ≥0) (hK : ∀ n, (πs n).lipschitzConstant ≤ K)
    (hπ : ∀ x, Tendsto (fun n => πs n x) atTop (𝓝 (π x))) :
    Tendsto (fun n => (T.restrictBorel A hA).action f (πs n)) atTop
      (𝓝 ((T.restrictBorel A hA).action f π)) :=
  (T.restrictBorel A hA).coordinate_continuous f πs π K hK hπ

end MetricOneCurrent

end MinMax.MetricCurrent
