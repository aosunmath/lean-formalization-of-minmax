import MinMax.FlatTorus.MetricCurrentBorelChartRecovery
import MinMax.FlatTorus.MetricCurrentBorelActionCoherence

/-! # Removing atoms from the control of a metric one-current -/

namespace MinMax.MetricCurrent.MetricOneCurrent

open Filter Function MeasureTheory Set

variable {X : Type*} [MetricSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]

/-- Disjoint Borel restriction is additive on Lipschitz pairs. -/
theorem restrictBorel_disjoint_union_action (T : MetricOneCurrent X)
    [(T.control : Measure X).WeaklyRegular] {D E : Set X}
    (hD : MeasurableSet D) (hE : MeasurableSet E) (hDis : Disjoint D E) (f π : LipschitzTest X) :
    (T.restrictBorel (D ∪ E) (hD.union hE)).action f π =
      (T.restrictBorel D hD).action f π + (T.restrictBorel E hE).action f π :=
  T.restrictedCoefficientAction_disjoint_union π (lipschitzToL1 T.control f) D E hD hE hDis

/-- A current splits into its restrictions to a Borel set and its
complement. -/
theorem action_eq_restrictBorel_add_compl (T : MetricOneCurrent X)
    [(T.control : Measure X).WeaklyRegular] {D : Set X} (hD : MeasurableSet D) (f π : LipschitzTest X) :
    T.action f π = (T.restrictBorel D hD).action f π +
      (T.restrictBorel Dᶜ hD.compl).action f π := by
  let μ := (T.control : Measure X)
  let u := lipschitzToL1 T.control f
  have hAll : l1Restriction μ (D ∪ Dᶜ) (hD.union hD.compl) u = u := by
    apply Lp.ext
    filter_upwards [l1Restriction_coeFn μ _ (hD.union hD.compl) u] with x hx
    rw [hx, union_compl_self, indicator_of_mem (mem_univ x)]
  have hSplit := T.restrictBorel_disjoint_union_action hD hD.compl disjoint_compl_right f π
  change T.l1CoefficientAction π _ = _ at hSplit
  rwa [hAll, T.l1CoefficientAction_lipschitz] at hSplit

/-- The restriction to a Borel set acts trivially when the coefficient
vanishes there. -/
theorem restrictBorel_action_eq_zero_of_coefficient (T : MetricOneCurrent X)
    [(T.control : Measure X).WeaklyRegular] {D : Set X} (hD : MeasurableSet D)
    (f π : LipschitzTest X) (hf : ∀ y ∈ D, f y = 0) :
    (T.restrictBorel D hD).action f π = 0 := by
  let U := T.restrictBorel D hD
  have hCoef : f =ᵐ[(U.control : Measure X)] LipschitzTest.const 0 := by
    rw [T.restrictBorel_control, FiniteMeasure.restrict_measure_eq]
    exact (ae_restrict_mem hD).mono hf
  rw [show (T.restrictBorel D hD).action f π = U.action f π from rfl,
    U.action_eq_of_ae_coefficient hCoef]
  have hBound := U.mass_le (LipschitzTest.const 0) π
  simpa [LipschitzTest.const] using hBound

/-- The restriction of a metric one-current to one point is zero, even when
that point is an atom of its chosen control. -/
theorem restrictBorel_singleton_action_eq_zero (T : MetricOneCurrent X)
    [(T.control : Measure X).WeaklyRegular] (x : X) (f π : LipschitzTest X) :
    (T.restrictBorel {x} (measurableSet_singleton x)).action f π = 0 := by
  let U := T.restrictBorel {x} (measurableSet_singleton x)
  have h : π =ᵐ[(U.control : Measure X)] LipschitzTest.const (π x) := by
    rw [T.restrictBorel_control, FiniteMeasure.restrict_measure_eq]
    filter_upwards [ae_restrict_mem (μ := (T.control : Measure X)) (measurableSet_singleton x)]
      with y hy
    subst y
    rfl
  change U.action f π = 0
  rw [U.action_eq_of_ae_coordinate f h]
  exact U.locality f (LipschitzTest.const (π x)) (π x) univ isOpen_univ
    (fun _ _ => rfl) (fun _ _ => mem_univ _)

/-- Countable Borel sets carry zero one-current action. -/
theorem restrictBorel_countable_action_eq_zero (T : MetricOneCurrent X)
    [(T.control : Measure X).WeaklyRegular] {S : Set X} (hS : S.Countable)
    (f π : LipschitzTest X) : (T.restrictBorel S hS.measurableSet).action f π = 0 := by
  let u := lipschitzToL1 T.control f
  let ν := T.weightedBorelCoefficientMeasure π u
  have hUnion : (⋃ x ∈ S, ({x} : Set X)) = S := by
    ext x
    simp
  have hν := ν.of_biUnion (f := fun x => {x}) hS
    (fun _ _ _ _ hxy => disjoint_singleton.mpr hxy) (fun x _ => measurableSet_singleton x)
  rw [hUnion] at hν
  rw [T.restrictBorel_action, ← T.weightedBorelCoefficientMeasure_apply]
  change ν S = 0
  rw [hν]
  have hZero (x : S) : ν {x.val} = 0 := by
    rw [T.weightedBorelCoefficientMeasure_apply _ _ _ (measurableSet_singleton x.val)]
    exact T.restrictBorel_singleton_action_eq_zero x.val f π
  simp only [hZero, tsum_zero]

/-- Every metric one-current has a representative with the same action and
an atomless control bounded by the original control. -/
theorem exists_atomless_control (T : MetricOneCurrent X)
    [(T.control : Measure X).WeaklyRegular] :
    ∃ U : MetricOneCurrent X, U.action = T.action ∧
      (U.control : Measure X) ≤ (T.control : Measure X) ∧
      NullSingletonClass (U.control : Measure X) := by
  let μ := (T.control : Measure X)
  let S := {x : X | 0 < μ {x}}
  have hS : S.Countable := Measure.countable_meas_pos_of_disjoint_iUnion
    (fun x => measurableSet_singleton x) (fun _ _ hxy => disjoint_singleton.mpr hxy)
  let U := T.restrictBorel Sᶜ hS.measurableSet.compl
  have hControl : (U.control : Measure X) = μ.restrict Sᶜ :=
    FiniteMeasure.restrict_measure_eq _ _
  refine ⟨U, ?_, hControl.le.trans Measure.restrict_le_self, ⟨fun x => ?_⟩⟩
  · funext f π
    have hSplit := T.action_eq_restrictBorel_add_compl hS.measurableSet f π
    rw [T.restrictBorel_countable_action_eq_zero hS, zero_add] at hSplit
    exact hSplit.symm
  · rw [hControl, Measure.restrict_apply (measurableSet_singleton x)]
    by_cases hx : x ∈ S
    · have hEmpty : {x} ∩ Sᶜ = ∅ := by simp [hx]
      rw [hEmpty, measure_empty]
    · rw [inter_eq_left.mpr (singleton_subset_iff.mpr hx)]
      exact nonpos_iff_eq_zero.mp (not_lt.mp hx)

end MinMax.MetricCurrent.MetricOneCurrent
