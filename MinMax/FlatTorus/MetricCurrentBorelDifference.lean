import MinMax.FlatTorus.MetricCurrentAtomlessControl

/-! # Quantitative Borel approximation of a metric current -/

namespace MinMax.MetricCurrent.MetricOneCurrent

open Function MeasureTheory Set
open scoped symmDiff

variable {X : Type*} [MetricSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]

/-- Reverse a metric one's action while retaining its original control. -/
noncomputable def negate (T : MetricOneCurrent X) : MetricOneCurrent X where
  action f π := -T.action f π
  control := T.control
  add_left f g π := by rw [T.add_left, neg_add]
  smul_left c f π := by rw [T.smul_left, mul_neg]
  add_right f π ρ := by rw [T.add_right, neg_add]
  smul_right c f π := by rw [T.smul_right, mul_neg]
  locality f π c U hU hπ hf := by rw [T.locality f π c U hU hπ hf, neg_zero]
  coordinate_continuous f π πlim K hK hπ := (T.coordinate_continuous f π πlim K hK hπ).neg
  mass_le f π := by simpa only [abs_neg] using T.mass_le f π

/-- The difference of two Borel restrictions admits control with total mass
equal to the original control of their symmetric difference. -/
theorem exists_borelRestriction_difference (T : MetricOneCurrent X)
    [(T.control : Measure X).WeaklyRegular] {D E : Set X} (hD : MeasurableSet D) (hE : MeasurableSet E) :
    ∃ U : MetricOneCurrent X,
      (∀ f π, U.action f π = (T.restrictBorel D hD).action f π - (T.restrictBorel E hE).action f π) ∧
      (U.control : Measure X).real univ = (T.control : Measure X).real (D ∆ E) := by
  let μ := (T.control : Measure X)
  let S := D \ E
  let V := E \ D
  let B := D ∩ E
  have hS : MeasurableSet S := hD.diff hE
  have hV : MeasurableSet V := hE.diff hD
  have hB : MeasurableSet B := hD.inter hE
  let U := (T.restrictBorel S hS).add (T.restrictBorel V hV).negate
  have hSDis : Disjoint B S := disjoint_left.mpr fun _ h₁ h₂ => h₂.2 h₁.2
  have hVDis : Disjoint B V := disjoint_left.mpr fun _ h₁ h₂ => h₂.2 h₁.1
  have hDUnion : B ∪ S = D := by
    ext y
    change (y ∈ D ∧ y ∈ E) ∨ (y ∈ D ∧ y ∉ E) ↔ y ∈ D
    tauto
  have hEUnion : B ∪ V = E := by
    ext y
    change (y ∈ D ∧ y ∈ E) ∨ (y ∈ E ∧ y ∉ D) ↔ y ∈ E
    tauto
  refine ⟨U, fun f π => ?_, ?_⟩
  · have hSame (Q Q' : Set X) (hQ : MeasurableSet Q) (hQ' : MeasurableSet Q') (h : Q = Q') :
        (T.restrictBorel Q hQ).action f π = (T.restrictBorel Q' hQ').action f π := by
      subst Q'
      rfl
    have hDAct := (hSame _ _ _ hD hDUnion).symm.trans
      (T.restrictBorel_disjoint_union_action hB hS hSDis f π)
    have hEAct := (hSame _ _ _ hE hEUnion).symm.trans
      (T.restrictBorel_disjoint_union_action hB hV hVDis f π)
    change (T.restrictBorel S hS).action f π + -(T.restrictBorel V hV).action f π = _
    rw [hDAct, hEAct]
    ring
  · have hDis : Disjoint S V := disjoint_left.mpr fun _ h₁ h₂ => h₁.2 h₂.1
    change ((T.control.restrict S + T.control.restrict V : FiniteMeasure X) : Measure X).real univ = _
    rw [FiniteMeasure.toMeasure_add, FiniteMeasure.restrict_measure_eq, FiniteMeasure.restrict_measure_eq,
      measureReal_add_apply, measureReal_restrict_apply_univ, measureReal_restrict_apply_univ]
    exact (measureReal_union (μ := μ) hDis hV).symm

end MinMax.MetricCurrent.MetricOneCurrent
