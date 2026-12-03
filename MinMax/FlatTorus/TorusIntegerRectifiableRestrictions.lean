import MinMax.FlatTorus.TorusIntegerRectifiableGroup

/-! # Restrictions and finite chart approximation of rectifiable measures -/

namespace MinMax.FlatTorus.TorusIntegerRectifiableOne

open Filter Function MeasureTheory Set Topology
open scoped ENNReal

variable {basis : LatticeBasis}

/-- Restrict a presentation and its orientation to a measurable subset. -/
noncomputable def restrict (R : TorusIntegerRectifiableOne basis) (D : Set (Torus basis)) (hD : MeasurableSet D) :
    TorusIntegerRectifiableOne basis where
  carrier := R.carrier ∩ D
  measurableSet_carrier := R.measurableSet_carrier.inter hD
  length_lt_top := (measure_mono inter_subset_left).trans_lt R.length_lt_top
  rectifiable := R.rectifiable.mono inter_subset_left
  multiplicity := R.multiplicity
  measurable_multiplicity := R.measurable_multiplicity
  tangent := R.tangent
  orientation := R.orientation.mono inter_subset_left
  integrable := by
    rw [inter_comm, ← Measure.restrict_restrict hD]
    exact R.integrable.restrict

@[simp] theorem toVectorMeasure_restrict (R : TorusIntegerRectifiableOne basis) (D : Set (Torus basis))
    (hD : MeasurableSet D) : (R.restrict D hD).toVectorMeasure = R.toVectorMeasure.restrict D := by
  rw [toVectorMeasure, toVectorMeasure, restrict_withDensityVector R.integrable hD]
  rw [Measure.restrict_restrict hD, inter_comm]
  rfl

private theorem restrict_iUnion_finset {J : Type*} (U : VectorMeasure (Torus basis) Plane)
    (D : J → Set (Torus basis)) (hD : ∀ j, MeasurableSet (D j)) (hDis : Pairwise (Disjoint on D))
    (s : Finset J) : U.restrict (⋃ j ∈ s, D j) = ∑ j ∈ s, U.restrict (D j) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert j s hj ih =>
    rw [Finset.set_biUnion_insert, Finset.sum_insert hj, ← ih]
    apply U.restrict_union _ (hD j) (MeasurableSet.biUnion s.countable_toSet fun i _ => hD i)
    rw [Set.disjoint_iUnion_right]
    intro k
    rw [Set.disjoint_iUnion_right]
    exact fun hk => hDis (fun h => hj (h.symm ▸ hk))

/-- Partition a rectifiable measure into finitely many embedded arc chart
restrictions and a remainder of arbitrarily small variation. The masses of
these disjoint restrictions add to the original mass. -/
theorem exists_finite_arcChart_decomposition_with_mass
    (R : TorusIntegerRectifiableOne basis) {ε : ℝ} (hε : 0 < ε) :
    ∃ (N : ℕ) (γ : ℕ → EmbeddedTorusArc basis) (P : ℕ → TorusIntegerRectifiableOne basis)
      (Q : TorusIntegerRectifiableOne basis),
      (∀ n, (P n).carrier ⊆ range (γ n).path) ∧ Q.toVectorMeasure.variation.real univ < ε ∧
      R.toVectorMeasure = (∑ n ∈ Finset.range N, (P n).toVectorMeasure) + Q.toVectorMeasure ∧
      (∑ n ∈ Finset.range N, (P n).toVectorMeasure.variation.real univ) +
        Q.toVectorMeasure.variation.real univ = R.toVectorMeasure.variation.real univ := by
  let μ := (μH[1] : Measure (Torus basis))
  let U := R.toVectorMeasure
  obtain ⟨γ, hCover⟩ := R.rectifiable
  let D (n : ℕ) := disjointed (fun n => R.carrier ∩ range (γ n).path) n
  have hD (n : ℕ) : MeasurableSet (D n) := MeasurableSet.disjointed
    (fun n => R.measurableSet_carrier.inter (isCompact_range (γ n).path.continuous).isClosed.measurableSet) n
  have hDis : Pairwise (Disjoint on D) := disjoint_disjointed _
  have hSub (n : ℕ) : D n ⊆ R.carrier ∩ range (γ n).path := disjointed_subset _ _
  have hUnion : (⋃ n, D n) = R.carrier ∩ ⋃ n, range (γ n).path := by
    change (⋃ n, disjointed (fun n => R.carrier ∩ range (γ n).path) n) = _
    rw [iUnion_disjointed, inter_iUnion]
  have hAC : U.variation ≪ μ.restrict R.carrier := by
    rw [R.variation_toVectorMeasure]
    exact withDensity_absolutelyContinuous _ _
  have hMiss : U.variation (⋃ n, D n)ᶜ = 0 := by
    apply hAC
    rw [Measure.restrict_apply (MeasurableSet.iUnion hD).compl, hUnion]
    convert hCover using 2
    ext q
    simp only [mem_inter_iff, mem_compl_iff, Set.mem_sdiff]
    tauto
  have hFinite : (∑' n, U.variation (D n)) ≠ ∞ := by
    rw [← measure_iUnion hDis hD]
    exact measure_ne_top _ _
  obtain ⟨N, hN⟩ := ((ENNReal.tendsto_sum_nat_add (fun n => U.variation (D n)) hFinite).eventually_lt_const
    (ENNReal.ofReal_pos.mpr hε)).exists
  let C := ⋃ n ∈ Finset.range N, D n
  have hC : MeasurableSet C := MeasurableSet.biUnion (Finset.range N).countable_toSet fun n _ => hD n
  let P (n : ℕ) := R.restrict (D n) (hD n)
  let Q := R.restrict Cᶜ hC.compl
  have hTail : U.variation Cᶜ ≤ ∑' n, U.variation (D (n + N)) := by
    have hInc : Cᶜ ⊆ (⋃ n, D n)ᶜ ∪ ⋃ n, D (n + N) := by
      intro q hq
      by_cases hq' : q ∈ ⋃ n, D n
      · obtain ⟨n, hn⟩ := mem_iUnion.mp hq'
        have hNn : N ≤ n := le_of_not_gt fun h => hq (mem_iUnion₂.mpr ⟨n, Finset.mem_range.mpr h, hn⟩)
        exact Or.inr (mem_iUnion.mpr ⟨n - N, by rwa [Nat.sub_add_cancel hNn]⟩)
      · exact Or.inl hq'
    exact (measure_mono hInc).trans ((measure_union_le _ _).trans (by
      rw [hMiss, zero_add]
      exact measure_iUnion_le _))
  refine ⟨N, γ, P, Q, fun n => inter_subset_right.trans ((hSub n).trans inter_subset_right), ?_, ?_, ?_⟩
  · rw [show Q = R.restrict Cᶜ hC.compl from rfl, toVectorMeasure_restrict,
      VectorMeasure.variation_restrict hC.compl, measureReal_def, Measure.restrict_apply_univ]
    have h' : U.variation Cᶜ < ENNReal.ofReal ε := hTail.trans_lt hN
    have hLt := (ENNReal.toReal_lt_toReal (measure_ne_top U.variation Cᶜ) ENNReal.ofReal_ne_top).mpr h'
    rwa [ENNReal.toReal_ofReal hε.le] at hLt
  · change U = (∑ n ∈ Finset.range N, (P n).toVectorMeasure) + Q.toVectorMeasure
    simp only [P, Q, toVectorMeasure_restrict]
    rw [← restrict_iUnion_finset U D hD hDis]
    exact (U.restrict_add_restrict_compl hC).symm
  · have hMass (n : ℕ) : (P n).toVectorMeasure.variation.real univ = U.variation.real (D n) := by
      rw [show P n = R.restrict (D n) (hD n) from rfl, toVectorMeasure_restrict,
        VectorMeasure.variation_restrict (hD n), measureReal_restrict_apply_univ]
    have hRemainder : Q.toVectorMeasure.variation.real univ = U.variation.real Cᶜ := by
      rw [show Q = R.restrict Cᶜ hC.compl from rfl, toVectorMeasure_restrict,
        VectorMeasure.variation_restrict hC.compl, measureReal_restrict_apply_univ]
    have hMassUnion : U.variation.real C = ∑ n ∈ Finset.range N, U.variation.real (D n) :=
      measureReal_biUnion_finset (hDis.set_pairwise _) (fun n _ => hD n)
    simp_rw [hMass, hRemainder, ← hMassUnion]
    exact measureReal_add_measureReal_compl hC

/-- A rectifiable measure is, up to a remainder of arbitrarily small
variation, the sum of finitely many pieces on embedded arc charts. -/
theorem exists_finite_arcChart_decomposition (R : TorusIntegerRectifiableOne basis) {ε : ℝ} (hε : 0 < ε) :
    ∃ (N : ℕ) (γ : ℕ → EmbeddedTorusArc basis) (P : ℕ → TorusIntegerRectifiableOne basis)
      (Q : TorusIntegerRectifiableOne basis),
      (∀ n, (P n).carrier ⊆ range (γ n).path) ∧ Q.toVectorMeasure.variation.real univ < ε ∧
      R.toVectorMeasure = (∑ n ∈ Finset.range N, (P n).toVectorMeasure) + Q.toVectorMeasure := by
  obtain ⟨N, γ, P, Q, hCarrier, hRemainder, hSum, _⟩ := R.exists_finite_arcChart_decomposition_with_mass hε
  exact ⟨N, γ, P, Q, hCarrier, hRemainder, hSum⟩

end MinMax.FlatTorus.TorusIntegerRectifiableOne
