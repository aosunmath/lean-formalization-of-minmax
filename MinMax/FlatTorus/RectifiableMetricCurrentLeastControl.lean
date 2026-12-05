import MinMax.FlatTorus.MetricCurrentBorelActionCoherence
import MinMax.FlatTorus.MetricCurrentIsometricChart
import MinMax.FlatTorus.VectorMeasureDirectionalControl

/-!
# Sharp independent control on one metric-current chart

Equality of metric-current actions is enough to transfer Borel indicator
coefficients even when the two currents carry different control measures.
Consequently a reference current which recovers every directional evaluation
of a plane-valued vector measure forces any independent current with the same
action to dominate the full variation measure.
-/

namespace MinMax.MetricCurrent

open MeasureTheory Set
open scoped ENNReal NNReal RealInnerProductSpace

variable {X : Type*} [MetricSpace X] [CompactSpace X]
  [MeasurableSpace X] [BorelSpace X]

namespace MetricOneCurrent

/-- Restricting to a Borel set and testing with the constant coefficient one
is exactly the Borel indicator coefficient action. -/
theorem restrictBorel_action_const_one_eq_borelCoefficientAction
    (T : MetricOneCurrent X) [(T.control : Measure X).WeaklyRegular]
    (A : Set X) (hA : MeasurableSet A) (π : LipschitzTest X) :
    (T.restrictBorel A hA).action (LipschitzTest.const 1) π =
      T.borelCoefficientAction π A hA := by
  rw [T.restrictBorel_action]
  unfold restrictedCoefficientAction borelCoefficientAction
  congr 1
  apply Lp.ext
  filter_upwards [
    l1Restriction_coeFn (T.control : Measure X) A hA
      (lipschitzToL1 T.control (LipschitzTest.const 1)),
    Integrable.coeFn_toL1
      (integrable_const (1 : ℝ)),
    indicatorConstLp_coeFn (p := (1 : ℝ≥0∞))
      (μ := (T.control : Measure X)) (hs := hA)
      (hμs := measure_ne_top (T.control : Measure X) A) (c := (1 : ℝ))]
      with x hRestrict hOne hIndicator
  rw [hRestrict, hIndicator]
  change lipschitzToL1 T.control (LipschitzTest.const 1) x = 1 at hOne
  by_cases hx : x ∈ A <;> simp [hx, hOne]

/-- Equal actions on Lipschitz test pairs have equal canonical Borel
coefficient actions, although their chosen control measures may differ. -/
theorem borelCoefficientAction_eq_of_action_eq
    (T S : MetricOneCurrent X)
    [(T.control : Measure X).WeaklyRegular]
    [(S.control : Measure X).WeaklyRegular]
    (h : T.action = S.action) (π : LipschitzTest X)
    (A : Set X) (hA : MeasurableSet A) :
    T.borelCoefficientAction π A hA = S.borelCoefficientAction π A hA := by
  have hRestrict := T.restrictBorel_action_eq_of_action_eq S h A hA
  have hValue := congrArg (fun a => a (LipschitzTest.const 1) π) hRestrict
  simpa only [T.restrictBorel_action_const_one_eq_borelCoefficientAction,
    S.restrictBorel_action_const_one_eq_borelCoefficientAction] using hValue

end MetricOneCurrent

end MinMax.MetricCurrent

namespace MinMax.FlatTorus

open MeasureTheory
open MinMax.MetricCurrent
open scoped NNReal RealInnerProductSpace

variable {X : Type*} [MetricSpace X]

/-- The linear coordinate in direction `v`, recorded with its sharp
Lipschitz constant. -/
noncomputable def planeInnerLipschitzTest (v : Plane) : LipschitzTest Plane where
  toFun := fun p => inner ℝ p v
  lipschitzConstant := ‖v‖₊
  lipschitzWith := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    rw [Real.dist_eq, ← inner_sub_left]
    simpa only [coe_nnnorm, dist_eq_norm, mul_comm] using
      abs_real_inner_le_norm (x - y) v

/-- A planar linear coordinate extends from an isometric sheet without any
loss in its Lipschitz constant. -/
theorem exists_planeInnerLipschitzTest_extension_along_isometry
    (v : Plane) (φ : Plane → X) (D : Set Plane)
    (hIso : Isometry (fun p : D => φ p.val)) :
    ∃ π : LipschitzTest X,
      π.lipschitzConstant = ‖v‖₊ ∧
      ∀ p ∈ D, π (φ p) = inner ℝ p v := by
  obtain ⟨π, hπ, hπD⟩ :=
    (planeInnerLipschitzTest v).exists_lipschitzExtension_along_isometry hIso
  refine ⟨π, hπ, ?_⟩
  intro p hp
  exact hπD p hp

variable [CompactSpace X] [MeasurableSpace X] [BorelSpace X]

/-- A reference action with exact Borel directional tests transfers its sharp
variation bound to any independently controlled metric current having the same
action.  The recovery hypothesis is the local geometric input supplied by a
regular isometric chart (or by the weighted-arc formula). -/
theorem variation_le_control_of_action_eq_of_borel_directional
    (T S : MetricOneCurrent X) (U : VectorMeasure X Plane)
    [(T.control : Measure X).WeaklyRegular]
    [(S.control : Measure X).WeaklyRegular]
    (hAction : T.action = S.action)
    (hRecover : ∀ (E : Set X) (hE : MeasurableSet E), ∀ v : Plane, ‖v‖ ≤ 1 →
      ∃ π : LipschitzTest X,
        π.lipschitzConstant ≤ 1 ∧
        S.borelCoefficientAction π E hE = inner ℝ (U E) v) :
    U.variation ≤ (T.control : Measure X) := by
  apply variation_le_of_forall_inner_le U (T.control : Measure X)
  intro E hE v hv
  obtain ⟨π, hπ, hRecoverπ⟩ := hRecover E hE v hv
  rw [← hRecoverπ, ← T.borelCoefficientAction_eq_of_action_eq S hAction π E hE]
  calc
    |T.borelCoefficientAction π E hE| ≤
        (π.lipschitzConstant : ℝ) * (T.control : Measure X).real E :=
      T.abs_borelCoefficientAction_le π E hE
    _ ≤ 1 * (T.control : Measure X).real E :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast hπ) (measureReal_nonneg)
    _ = (T.control : Measure X).real E := one_mul _

/-- Sharp independent control on one isometric planar sheet.  The chart
recovery hypothesis is only the representation identity: the required global
unit-Lipschitz coordinates are produced here by sharp real-valued extension.
Applying this theorem to Borel restrictions gives the corresponding local
statement when the two ambient actions agree only on the chart piece. -/
theorem variation_le_control_of_action_eq_on_isometric_sheet
    (T S : MetricOneCurrent X) (U : VectorMeasure X Plane)
    [(T.control : Measure X).WeaklyRegular]
    [(S.control : Measure X).WeaklyRegular]
    (φ : Plane → X) (D : Set Plane)
    (hIso : Isometry (fun p : D => φ p.val))
    (hAction : T.action = S.action)
    (hChartRecover : ∀ (E : Set X) (hE : MeasurableSet E) (v : Plane)
      (π : LipschitzTest X),
      (∀ p ∈ D, π (φ p) = inner ℝ p v) →
      S.borelCoefficientAction π E hE = inner ℝ (U E) v) :
    U.variation ≤ (T.control : Measure X) := by
  apply variation_le_control_of_action_eq_of_borel_directional T S U hAction
  intro E hE v hv
  obtain ⟨π, hπ, hπD⟩ :=
    exists_planeInnerLipschitzTest_extension_along_isometry v φ D hIso
  refine ⟨π, ?_, hChartRecover E hE v π hπD⟩
  rw [hπ]
  exact_mod_cast hv

end MinMax.FlatTorus
