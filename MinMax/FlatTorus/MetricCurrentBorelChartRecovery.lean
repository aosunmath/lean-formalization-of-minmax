import MinMax.FlatTorus.MetricCurrentIsometricChart
import MinMax.FlatTorus.MetricCurrentRelativeBoundary
import MinMax.FlatTorus.MetricOneCurrentBorelRestriction

/-!
# Borel-local recovery of metric-current chart actions

Weighting by a fixed coefficient turns arbitrary coordinate locality into a
relative-boundary statement.  Consequently both coordinates and Lipschitz
pushforward maps may be replaced on a control-almost-everywhere set.
-/

namespace MinMax.MetricCurrent

open Filter Function MeasureTheory Set Topology
open scoped NNReal BoundedContinuousFunction

variable {X : Type*} [MetricSpace X] [CompactSpace X]
  [MeasurableSpace X] [BorelSpace X]

namespace MetricOneCurrent

/-- The supremum norm of a Lipschitz test, as a nonnegative scalar. -/
private noncomputable def lipschitzSupNorm (f : LipschitzTest X) : ℝ≥0 :=
  ‖BoundedContinuousFunction.mkOfCompact
    (⟨f, f.lipschitzWith.continuous⟩ : C(X, ℝ))‖₊

omit [MeasurableSpace X] [BorelSpace X] in
private theorem abs_le_lipschitzSupNorm (f : LipschitzTest X) (x : X) :
    |f x| ≤ (lipschitzSupNorm f : ℝ) := by
  let fb : X →ᵇ ℝ := BoundedContinuousFunction.mkOfCompact
    (⟨f, f.lipschitzWith.continuous⟩ : C(X, ℝ))
  change |fb x| ≤ ‖fb‖
  simpa only [Real.norm_eq_abs] using fb.norm_coe_le_norm x

private theorem integrable_abs_lipschitzTest (μ : FiniteMeasure X)
    (f : LipschitzTest X) : Integrable (fun x => |f x|) (μ : Measure X) := by
  let g : C(X, ℝ) := ⟨fun x => |f x|, f.lipschitzWith.continuous.abs⟩
  let gb : X →ᵇ ℝ := BoundedContinuousFunction.mkOfCompact g
  convert gb.integrable (μ := (μ : Measure X)) using 1
  funext x
  rfl

/-- Weight a metric one-current by a fixed Lipschitz coefficient.  Compactness
provides the finite scalar multiple of the old control needed for the mass
bound. -/
noncomputable def weight (T : MetricOneCurrent X) (f : LipschitzTest X) :
    MetricOneCurrent X where
  action g π := T.action (f.mul g) π
  control := lipschitzSupNorm f • T.control
  add_left := by
    intro g h π
    calc
      T.action (f.mul (g.add h)) π =
          T.action ((f.mul g).add (f.mul h)) π := by
        apply T.action_eq_of_ae_coefficient
        filter_upwards [] with x
        simp only [LipschitzTest.coe_mul, LipschitzTest.coe_add]
        ring
      _ = T.action (f.mul g) π + T.action (f.mul h) π := T.add_left _ _ _
  smul_left := by
    intro c g π
    calc
      T.action (f.mul (g.smul c)) π = T.action ((f.mul g).smul c) π := by
        apply T.action_eq_of_ae_coefficient
        filter_upwards [] with x
        simp only [LipschitzTest.coe_mul, LipschitzTest.coe_smul]
        ring
      _ = c * T.action (f.mul g) π := T.smul_left _ _ _
  add_right := by
    intro g π ρ
    exact T.add_right (f.mul g) π ρ
  smul_right := by
    intro c g π
    exact T.smul_right c (f.mul g) π
  locality := by
    intro g π c U hU hπ hg
    apply T.locality (f.mul g) π c U hU hπ
    intro x hx
    exact hg x fun hgx => hx (by simp [hgx])
  coordinate_continuous := by
    intro g π πlim K hK hπ
    exact T.coordinate_continuous (f.mul g) π πlim K hK hπ
  mass_le := by
    intro g π
    have hProduct :
        (∫ x, |(f.mul g) x| ∂(T.control : Measure X)) ≤
          (lipschitzSupNorm f : ℝ) *
            ∫ x, |g x| ∂(T.control : Measure X) := by
      rw [← integral_const_mul]
      apply integral_mono
      · exact integrable_abs_lipschitzTest T.control (f.mul g)
      · exact (integrable_abs_lipschitzTest T.control g).const_mul _
      · intro x
        simp only [LipschitzTest.coe_mul, abs_mul]
        exact mul_le_mul_of_nonneg_right (abs_le_lipschitzSupNorm f x) (abs_nonneg _)
    calc
      |T.action (f.mul g) π| ≤
          (π.lipschitzConstant : ℝ) *
            ∫ x, |(f.mul g) x| ∂(T.control : Measure X) :=
        T.mass_le (f.mul g) π
      _ ≤ (π.lipschitzConstant : ℝ) *
          ((lipschitzSupNorm f : ℝ) *
            ∫ x, |g x| ∂(T.control : Measure X)) :=
        mul_le_mul_of_nonneg_left hProduct (NNReal.coe_nonneg _)
      _ = (π.lipschitzConstant : ℝ) *
          ∫ x, |g x| ∂((lipschitzSupNorm f • T.control : FiniteMeasure X) : Measure X) := by
        simp only [FiniteMeasure.toMeasure_smul, integral_smul_nnreal_measure,
          NNReal.smul_def, smul_eq_mul]

@[simp] theorem weight_action (T : MetricOneCurrent X) (f g π : LipschitzTest X) :
    (T.weight f).action g π = T.action (f.mul g) π := rfl

/-- Strong Borel locality in the coordinate variable: control-almost-everywhere
equal Lipschitz coordinates have the same action with every coefficient. -/
theorem action_eq_of_ae_coordinate (T : MetricOneCurrent X)
    (f : LipschitzTest X) {π ρ : LipschitzTest X}
    (h : π =ᵐ[(T.control : Measure X)] ρ) :
    T.action f π = T.action f ρ := by
  let δ := π.add (ρ.smul (-1))
  let M : Set X := {x | δ x = 0}
  have hM : ∀ᵐ x ∂(T.control : Measure X), x ∈ M := by
    filter_upwards [h] with x hx
    change π x + -1 * ρ x = 0
    simp [hx]
  have hWeightedM : ∀ᵐ x ∂((T.weight f).control : Measure X), x ∈ M := by
    change ∀ᵐ x ∂((lipschitzSupNorm f • T.control : FiniteMeasure X) : Measure X), x ∈ M
    rw [FiniteMeasure.toMeasure_smul]
    exact Measure.ae_smul_measure hM (lipschitzSupNorm f)
  have hSupported (g : LipschitzTest X) (hg : ∀ x ∈ M, g x = 0) (ψ : LipschitzTest X) :
      (T.weight f).action g ψ = 0 := by
    have hCoef : g =ᵐ[((T.weight f).control : Measure X)] (LipschitzTest.const 0) :=
      hWeightedM.mono hg
    rw [(T.weight f).action_eq_of_ae_coefficient hCoef]
    have hSmall := (T.weight f).mass_le (LipschitzTest.const 0) ψ
    simpa [LipschitzTest.const] using hSmall
  have hBoundary :=
    (T.weight f).boundary_eq_zero_on_relative_test M hSupported δ (fun x hx => hx)
  have hZero : T.action f δ = 0 := by
    calc
      T.action f δ = T.action (f.mul (LipschitzTest.const 1)) δ := by
        apply T.action_eq_of_ae_coefficient
        filter_upwards [] with x
        simp
      _ = 0 := by simpa only [weight_action] using hBoundary
  dsimp only [δ] at hZero
  rw [T.add_right, T.smul_right, neg_one_mul, ← sub_eq_add_neg,
    sub_eq_zero] at hZero
  exact hZero

variable {Y Z : Type*} [MetricSpace Y] [MeasurableSpace Y] [BorelSpace Y]
  [MetricSpace Z] [MeasurableSpace Z] [BorelSpace Z]

/-- Lipschitz pushforwards only depend on the map on a control-almost-everywhere
set; no open coincidence neighborhood is required. -/
theorem pushforward_action_eq_of_ae (T : MetricOneCurrent X)
    {α β : X → Y} {K L : ℝ≥0} (hα : LipschitzWith K α)
    (hβ : LipschitzWith L β) (h : α =ᵐ[(T.control : Measure X)] β)
    (f π : LipschitzTest Y) :
    (T.pushforward α hα).action f π = (T.pushforward β hβ).action f π := by
  change T.action (f.comp α hα) (π.comp α hα) =
    T.action (f.comp β hβ) (π.comp β hβ)
  calc
    T.action (f.comp α hα) (π.comp α hα) =
        T.action (f.comp β hβ) (π.comp α hα) := by
      apply T.action_eq_of_ae_coefficient
      filter_upwards [h] with x hx
      change f (α x) = f (β x)
      rw [hx]
    _ = T.action (f.comp β hβ) (π.comp β hβ) := by
      apply T.action_eq_of_ae_coordinate
      filter_upwards [h] with x hx
      change π (α x) = π (β x)
      rw [hx]

/-- Nested pushforward has the same action as pushforward along the composite
map, even though the bundled tests may record associatively different
Lipschitz constants. -/
theorem pushforward_pushforward_action (T : MetricOneCurrent X)
    (α : X → Y) {K : ℝ≥0} (hα : LipschitzWith K α)
    (γ : Y → Z) {L : ℝ≥0} (hγ : LipschitzWith L γ)
    (f π : LipschitzTest Z) :
    ((T.pushforward α hα).pushforward γ hγ).action f π =
      (T.pushforward (γ ∘ α) (hγ.comp hα)).action f π := by
  change T.action ((f.comp γ hγ).comp α hα) ((π.comp γ hγ).comp α hα) =
    T.action (f.comp (γ ∘ α) (hγ.comp hα))
      (π.comp (γ ∘ α) (hγ.comp hα))
  calc
    T.action ((f.comp γ hγ).comp α hα) ((π.comp γ hγ).comp α hα) =
        T.action (f.comp (γ ∘ α) (hγ.comp hα))
          ((π.comp γ hγ).comp α hα) := by
      apply T.action_eq_of_ae_coefficient
      filter_upwards [] with x
      rfl
    _ = T.action (f.comp (γ ∘ α) (hγ.comp hα))
        (π.comp (γ ∘ α) (hγ.comp hα)) := by
      apply T.action_eq_of_ae_coordinate
      filter_upwards [] with x
      rfl

end MetricOneCurrent

end MinMax.MetricCurrent
