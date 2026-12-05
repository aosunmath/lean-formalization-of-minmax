import MinMax.FlatTorus.MetricOneCurrentBorelRestriction

/-! # Borel restriction commutes with one-Lipschitz pushforward -/

namespace MinMax.MetricCurrent

open Filter Function MeasureTheory Set
open scoped ENNReal

variable {X Y : Type*} [MetricSpace X] [MetricSpace Y] [CompactSpace X] [CompactSpace Y]
  [MeasurableSpace X] [MeasurableSpace Y] [BorelSpace X] [BorelSpace Y]

/-- Restricting a pushforward to a Borel set gives the same action as
pushing forward the restriction to its preimage. The Lipschitz bound one
gives the exact pushforward of the original control measure. -/
theorem MetricOneCurrent.restrictBorel_pushforward_action_eq
    (T : MetricOneCurrent X) (φ : X → Y) (hφ : LipschitzWith 1 φ)
    [(T.control : Measure X).WeaklyRegular]
    [((T.pushforward φ hφ).control : Measure Y).WeaklyRegular]
    (D : Set Y) (hD : MeasurableSet D) :
    ((T.pushforward φ hφ).restrictBorel D hD).action =
      ((T.restrictBorel (φ ⁻¹' D) (hD.preimage hφ.continuous.measurable)).pushforward φ hφ).action := by
  let P := T.pushforward φ hφ
  let μ := (T.control : Measure X)
  let ν := (P.control : Measure Y)
  let E := φ ⁻¹' D
  let hE : MeasurableSet E := hD.preimage hφ.continuous.measurable
  have hMP : MeasurePreserving φ μ ν := ⟨hφ.continuous.measurable, by
    change Measure.map φ μ = ((1 • T.control.map φ : FiniteMeasure Y) : Measure Y)
    rw [one_smul, FiniteMeasure.toMeasure_map]⟩
  let J : Lp ℝ 1 ν →L[ℝ] Lp ℝ 1 μ :=
    (Lp.compMeasurePreservingₗᵢ ℝ φ hMP).toContinuousLinearMap
  have hJ (v : Lp ℝ 1 ν) : J v =ᵐ[μ] v ∘ φ :=
    Lp.coeFn_compMeasurePreserving v hMP
  funext f π
  let ρ := π.comp φ hφ
  have hFunctional : (T.l1CoefficientAction ρ).comp J = P.l1CoefficientAction π := by
    apply coefficientFunctional_ext ν
    intro g
    let v := ContinuousMap.toLp 1 ν ℝ ⟨g, g.lipschitzWith.continuous⟩
    have hv : v =ᵐ[ν] g := ContinuousMap.coeFn_toLp (p := 1) (𝕜 := ℝ) ν
      (⟨g, g.lipschitzWith.continuous⟩ : C(Y, ℝ))
    have hPull : J v = lipschitzToL1 T.control (g.comp φ hφ) := by
      apply Lp.ext
      exact (hJ v).trans ((hMP.quasiMeasurePreserving.ae_eq_comp hv).trans
        (Integrable.coeFn_toL1 _).symm)
    have hHere : v = lipschitzToL1 P.control g := by
      apply Lp.ext
      exact hv.trans (Integrable.coeFn_toL1 _).symm
    change T.l1CoefficientAction ρ (J v) = P.l1CoefficientAction π v
    rw [hPull, hHere, T.l1CoefficientAction_lipschitz, P.l1CoefficientAction_lipschitz]
    rfl
  let v := l1Restriction ν D hD (lipschitzToL1 P.control f)
  let w := l1Restriction μ E hE (lipschitzToL1 T.control (f.comp φ hφ))
  have hV : v =ᵐ[ν] D.indicator f := by
    refine (l1Restriction_coeFn ν D hD _).trans ?_
    have hf : lipschitzToL1 P.control f =ᵐ[ν] f := Integrable.coeFn_toL1 _
    filter_upwards [hf] with y hy
    by_cases hyD : y ∈ D
    · rw [indicator_of_mem hyD, indicator_of_mem hyD, hy]
    · rw [indicator_of_notMem hyD, indicator_of_notMem hyD]
  have hW : w =ᵐ[μ] E.indicator (f.comp φ hφ) := by
    refine (l1Restriction_coeFn μ E hE _).trans ?_
    have hf : lipschitzToL1 T.control (f.comp φ hφ) =ᵐ[μ] f.comp φ hφ :=
      Integrable.coeFn_toL1 _
    filter_upwards [hf] with x hx
    by_cases hxE : x ∈ E
    · rw [indicator_of_mem hxE, indicator_of_mem hxE, hx]
    · rw [indicator_of_notMem hxE, indicator_of_notMem hxE]
  have hPull : J v = w := by
    apply Lp.ext
    refine (hJ v).trans ((hMP.quasiMeasurePreserving.ae_eq_comp hV).trans ?_)
    exact hW.symm
  have hValue := DFunLike.congr_fun hFunctional v
  change T.l1CoefficientAction ρ (J v) = P.l1CoefficientAction π v at hValue
  rw [hPull] at hValue
  exact hValue.symm

end MinMax.MetricCurrent
