import MinMax.FlatTorus.TorusIntegerRectifiableRestrictions

/-! # Countable assembly of disjoint rectifiable pieces -/

namespace MinMax.FlatTorus

open Filter Function MeasureTheory Set
open scoped ENNReal

variable {basis : LatticeBasis}

private theorem carrier_length_le_variation_of_nonzero
    (R : TorusIntegerRectifiableOne basis) (hR : ∀ q ∈ R.carrier, R.multiplicity q ≠ 0) :
    (μH[1] : Measure (Torus basis)) R.carrier ≤ R.toVectorMeasure.variation univ := by
  let μ := (μH[1] : Measure (Torus basis)).restrict R.carrier
  rw [R.variation_toVectorMeasure, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
  change _ ≤ ∫⁻ q, ((R.multiplicity q).natAbs : ℝ≥0∞) ∂μ
  have hμ : ∫⁻ _q, 1 ∂μ = (μH[1] : Measure (Torus basis)) R.carrier := by
    simp only [lintegral_const, one_mul, μ, Measure.restrict_apply_univ]
  rw [← hμ]
  apply lintegral_mono_ae
  filter_upwards [ae_restrict_mem R.measurableSet_carrier] with q hq
  exact_mod_cast (Nat.succ_le_iff.mpr (Int.natAbs_pos.mpr (hR q hq)))

/-- Countably many mutually disjoint integer rectifiable carriers assemble
to one integer rectifiable current if their total variation is finite. -/
theorem exists_rectifiable_disjoint_assembly (R : ℕ → TorusIntegerRectifiableOne basis)
    (hDis : Pairwise (Disjoint on fun n => (R n).carrier))
    (hNonzero : ∀ n q, q ∈ (R n).carrier → (R n).multiplicity q ≠ 0)
    (hMass : (∑' n, (R n).toVectorMeasure.variation univ) < ∞) :
    ∃ S : TorusIntegerRectifiableOne basis,
      S.carrier = ⋃ n, (R n).carrier ∧
      (∀ n, S.toVectorMeasure.restrict (R n).carrier = (R n).toVectorMeasure) ∧
      S.toVectorMeasure.variation univ = ∑' n, (R n).toVectorMeasure.variation univ := by
  classical
  let μ := (μH[1] : Measure (Torus basis))
  let C (n : ℕ) := (R n).carrier
  let D := ⋃ n, C n
  have hC (n : ℕ) : MeasurableSet (C n) := (R n).measurableSet_carrier
  have hD : MeasurableSet D := MeasurableSet.iUnion hC
  have hLen : μ D < ∞ := by
    rw [show μ D = ∑' n, μ (C n) from measure_iUnion hDis hC]
    exact (ENNReal.tsum_le_tsum fun n => carrier_length_le_variation_of_nonzero (R n) (hNonzero n)).trans_lt hMass
  have hRect : TorusArcRectifiableCarrier D :=
    TorusArcRectifiableCarrier.of_ae_countable_cover C (fun n => (R n).rectifiable) (by simp [D])
  let k (q : Torus basis) := if h : ∃ n, q ∈ C n then h.choose else 0
  have hOn (n : ℕ) (q : Torus basis) (hq : q ∈ C n) : k q = n := by
    have he : ∃ i, q ∈ C i := ⟨n, hq⟩
    have hEq : he.choose = n := by
      by_contra hne
      exact (disjoint_left.mp (hDis hne)) he.choose_spec hq
    change (if h : ∃ i, q ∈ C i then h.choose else 0) = _
    rw [dite_eq_left he, hEq]
  have hOff (q : Torus basis) (hq : q ∉ D) : k q = 0 :=
    dite_eq_right (fun h => hq (mem_iUnion.mpr h))
  have hk : Measurable k := by
    apply measurable_to_countable'
    intro n
    have hPre : k ⁻¹' {n} = C n ∪ (Dᶜ ∩ (fun _ : Torus basis => (0 : ℕ)) ⁻¹' {n}) := by
      ext q
      by_cases hq : q ∈ D
      · obtain ⟨m, hm⟩ := mem_iUnion.mp hq
        simp only [mem_preimage, mem_singleton_iff, mem_union, mem_inter_iff, mem_compl_iff, hq, not_true_eq_false,
          false_and, or_false, hOn m q hm]
        constructor
        · rintro rfl
          exact hm
        · intro hn
          by_contra hne
          exact (disjoint_left.mp (hDis hne)) hm hn
      · have hcn : q ∉ C n := fun h => hq (mem_iUnion.mpr ⟨n, h⟩)
        simp [hOff q hq, hq, hcn]
    rw [hPre]
    exact (hC n).union (hD.compl.inter (measurable_const (measurableSet_singleton n)))
  let m (q : Torus basis) := (R (k q)).multiplicity q
  let v (q : Torus basis) := (R (k q)).tangent q
  have hm : Measurable m :=
    (measurable_from_prod_countable_right (f := fun p : ℕ × Torus basis => (R p.1).multiplicity p.2)
      (fun n => (R n).measurable_multiplicity)).comp (hk.prodMk measurable_id)
  have hv : Measurable v :=
    (measurable_from_prod_countable_right (f := fun p : ℕ × Torus basis => (R p.1).tangent p.2)
      (fun n => (R n).orientation.measurable)).comp (hk.prodMk measurable_id)
  have hOrient : IsTorusRectifiableOrientation D v := by
    refine ⟨hv, fun q => (R (k q)).orientation.unit q, fun γ w hI hW hUnit => ?_⟩
    change ∀ᵐ q ∂μ.restrict ((⋃ n, C n) ∩ range γ.path), w q = v q ∨ w q = -v q
    rw [iUnion_inter, ae_restrict_iUnion_iff]
    intro n
    filter_upwards [(R n).orientation.aligned γ w hI hW hUnit,
      ae_restrict_mem ((hC n).inter (isCompact_range γ.path.continuous).isClosed.measurableSet)] with q hq hqC
    simpa only [v, hOn n q hqC.1] using hq
  let w (q : Torus basis) := (m q : ℝ) • v q
  let wN (n : ℕ) (q : Torus basis) := ((R n).multiplicity q : ℝ) • (R n).tangent q
  have hEq (n : ℕ) : w =ᵐ[μ.restrict (C n)] wN n := by
    filter_upwards [ae_restrict_mem (hC n)] with q hq
    simp only [w, wN, m, v, hOn n q hq]
  have hIntegralMass (n : ℕ) : ∫⁻ q, ‖w q‖ₑ ∂μ.restrict (C n) = (R n).toVectorMeasure.variation univ := by
    rw [lintegral_congr_ae ((hEq n).mono fun _ he => congrArg (fun p : Plane => ‖p‖ₑ) he),
      TorusIntegerRectifiableOne.toVectorMeasure, Measure.variation_withDensityᵥ (R n).integrable,
      withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
  have hI : Integrable w (μ.restrict D) := by
    have hCast : Measurable ((↑) : ℤ → ℝ) := measurable_of_countable _
    refine ⟨((hCast.comp hm).smul hv).aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_enorm, show μ.restrict D = Measure.sum (fun n => μ.restrict (C n)) from
      Measure.restrict_iUnion hDis hC, lintegral_sum_measure]
    simpa only [hIntegralMass] using hMass
  let S : TorusIntegerRectifiableOne basis := ⟨D, hD, hLen, hRect, m, hm, v, hOrient, hI⟩
  refine ⟨S, rfl, ?_, ?_⟩
  · intro n
    rw [← TorusIntegerRectifiableOne.toVectorMeasure_restrict _ _ (hC n)]
    change (μ.restrict (D ∩ C n)).withDensityᵥ w = (μ.restrict (C n)).withDensityᵥ (wN n)
    rw [inter_eq_right.mpr (subset_iUnion C n)]
    exact WithDensityᵥEq.congr_ae (hEq n)
  · change ((μ.restrict D).withDensityᵥ w).variation univ = _
    rw [Measure.variation_withDensityᵥ hI, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
      show μ.restrict D = Measure.sum (fun n => μ.restrict (C n)) from Measure.restrict_iUnion hDis hC,
      lintegral_sum_measure]
    simp only [hIntegralMass]

end MinMax.FlatTorus
