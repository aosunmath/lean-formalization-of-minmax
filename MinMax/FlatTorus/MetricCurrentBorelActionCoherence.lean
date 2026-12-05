import MinMax.FlatTorus.MetricOneCurrentBorelRestriction

/-! # Borel restriction is independent of the chosen control measure -/

namespace MinMax.MetricCurrent

open Filter MeasureTheory Set Topology
open scoped ENNReal

variable {X : Type*} [MetricSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]

private noncomputable def coefficientTransfer
    {μ ν : Measure X} (h : μ ≤ ν) : Lp ℝ 1 ν →L[ℝ] Lp ℝ 1 μ :=
  Lp.LpToLpOfMeasureLeSMul (c := 1) ENNReal.one_ne_top (by simpa only [one_smul] using h)

omit [MetricSpace X] [CompactSpace X] [BorelSpace X] in
private theorem coefficientTransfer_coe {μ ν : Measure X} (h : μ ≤ ν) (u : Lp ℝ 1 ν) :
    coefficientTransfer h u =ᵐ[μ] u :=
  Lp.coeFn_LpToLpOfMeasureLeSMul _ _ _

/-- Metric-current actions equal on Lipschitz pairs remain equal after
restriction to any Borel set, even when their control measures differ. -/
theorem MetricOneCurrent.restrictBorel_action_eq_of_action_eq
    (T U : MetricOneCurrent X) [(T.control : Measure X).WeaklyRegular]
    [(U.control : Measure X).WeaklyRegular]
    (h : T.action = U.action) (B : Set X) (hB : MeasurableSet B) :
    (T.restrictBorel B hB).action = (U.restrictBorel B hB).action := by
  let μ := (T.control : Measure X)
  let ν := (U.control : Measure X)
  let η := μ + ν
  let _ : IsFiniteMeasure η := inferInstanceAs (IsFiniteMeasure (μ + ν))
  have hμ : μ ≤ η := Measure.le_add_right le_rfl
  have hν : ν ≤ η := Measure.le_add_left le_rfl
  let J := coefficientTransfer hμ
  let K := coefficientTransfer hν
  funext f π
  have hJoint : (T.l1CoefficientAction π).comp J = (U.l1CoefficientAction π).comp K := by
    apply coefficientFunctional_ext η
    intro g
    let v := ContinuousMap.toLp 1 η ℝ ⟨g, g.lipschitzWith.continuous⟩
    have hv : v =ᵐ[η] g := ContinuousMap.coeFn_toLp (p := 1) (𝕜 := ℝ) η
      (⟨g, g.lipschitzWith.continuous⟩ : C(X, ℝ))
    have hT : J v = lipschitzToL1 T.control g := by
      apply Lp.ext
      exact (coefficientTransfer_coe hμ v).trans
        ((hv.filter_mono (ae_mono hμ)).trans
          (Integrable.coeFn_toL1 _).symm)
    have hU : K v = lipschitzToL1 U.control g := by
      apply Lp.ext
      exact (coefficientTransfer_coe hν v).trans
        ((hv.filter_mono (ae_mono hν)).trans
          (Integrable.coeFn_toL1 _).symm)
    change T.l1CoefficientAction π (J v) = U.l1CoefficientAction π (K v)
    rw [hT, hU, T.l1CoefficientAction_lipschitz, U.l1CoefficientAction_lipschitz, h]
  let v := l1Restriction η B hB (ContinuousMap.toLp 1 η ℝ ⟨f, f.lipschitzWith.continuous⟩)
  have hv : v =ᵐ[η] B.indicator f := by
    refine (l1Restriction_coeFn η B hB _).trans ?_
    filter_upwards [ContinuousMap.coeFn_toLp (p := 1) (𝕜 := ℝ) η
      (⟨f, f.lipschitzWith.continuous⟩ : C(X, ℝ))] with x hx
    change ContinuousMap.toLp 1 η ℝ
      (⟨f, f.lipschitzWith.continuous⟩ : C(X, ℝ)) x = f x at hx
    by_cases hxB : x ∈ B
    · rw [indicator_of_mem hxB, indicator_of_mem hxB, hx]
    · rw [indicator_of_notMem hxB, indicator_of_notMem hxB]
  have hEval (W : MetricOneCurrent X)
      (hW : (W.control : Measure X) ≤ η) :
      coefficientTransfer hW v =
        l1Restriction (W.control : Measure X) B hB (lipschitzToL1 W.control f) := by
    apply Lp.ext
    refine (coefficientTransfer_coe hW v).trans ((hv.filter_mono (ae_mono hW)).trans ?_)
    symm
    refine (l1Restriction_coeFn _ B hB _).trans ?_
    have hFt : lipschitzToL1 W.control f =ᵐ[(W.control : Measure X)] f :=
      Integrable.coeFn_toL1 _
    filter_upwards [hFt] with x hx
    by_cases hxB : x ∈ B
    · rw [indicator_of_mem hxB, indicator_of_mem hxB, hx]
    · rw [indicator_of_notMem hxB, indicator_of_notMem hxB]
  have hValue := DFunLike.congr_fun hJoint v
  change T.l1CoefficientAction π (coefficientTransfer hμ v) =
    U.l1CoefficientAction π (coefficientTransfer hν v) at hValue
  rw [hEval T hμ, hEval U hν] at hValue
  exact hValue

end MinMax.MetricCurrent
