import MinMax.FlatTorus.TorusEmbeddedGraphCover
import MinMax.FlatTorus.TorusRectifiableCarrierMass
import MinMax.FlatTorus.TorusRectifiableCarrierNullSets
import MinMax.FlatTorus.TorusRectifiableCountableCover
import MinMax.FlatTorus.TorusRectifiableSegmentCompatibility

/-! # Parity of countably many finite-mass carrier classes -/

namespace MinMax.FlatTorus

open Filter Function MeasureTheory Metric Set Topology
open scoped ENNReal symmDiff

variable {α : Type*}

/-- The symmetric difference of the first `n` members of a family. -/
def carrierParityPrefix (S : ℕ → Set α) : ℕ → Set α
  | 0 => ∅
  | n + 1 => carrierParityPrefix S n ∆ S n

/-- The carrier of eventually odd multiplicity in the successive finite sums. -/
def countableParityCarrier (S : ℕ → Set α) : Set α :=
  ⋃ n, ⋂ m, ⋂ (_ : n ≤ m), carrierParityPrefix S m

private theorem measurableSet_carrierParityPrefix [MeasurableSpace α]
    (S : ℕ → Set α) (hS : ∀ n, MeasurableSet (S n)) : ∀ n, MeasurableSet (carrierParityPrefix S n)
  | 0 => MeasurableSet.empty
  | n + 1 => (measurableSet_carrierParityPrefix S hS n).symmDiff (hS n)

theorem measurableSet_countableParityCarrier [MeasurableSpace α]
    (S : ℕ → Set α) (hS : ∀ n, MeasurableSet (S n)) : MeasurableSet (countableParityCarrier S) :=
  MeasurableSet.iUnion fun _ => MeasurableSet.iInter fun m =>
    MeasurableSet.iInter fun _ => measurableSet_carrierParityPrefix S hS m

private theorem carrierParityPrefix_subset_iUnion (S : ℕ → Set α) :
    ∀ n, carrierParityPrefix S n ⊆ ⋃ i, S i
  | 0 => empty_subset _
  | n + 1 => symmDiff_subset_union.trans (union_subset (carrierParityPrefix_subset_iUnion S n) (subset_iUnion S n))

private theorem mem_countableParityCarrier_iff {S : ℕ → Set α} {p : α} :
    p ∈ countableParityCarrier S ↔ ∃ n, ∀ m, n ≤ m → p ∈ carrierParityPrefix S m := by
  simp only [countableParityCarrier, mem_iUnion, mem_iInter]

theorem countableParityCarrier_subset_iUnion (S : ℕ → Set α) : countableParityCarrier S ⊆ ⋃ i, S i := by
  intro p hp
  obtain ⟨n, hn⟩ := mem_countableParityCarrier_iff.mp hp
  exact carrierParityPrefix_subset_iUnion S n (hn n le_rfl)

/-- Omitted carriers control every possible change of parity after the
finite prefix. -/
theorem carrierParityPrefix_symmDiff_countableParityCarrier_subset (S : ℕ → Set α) (n : ℕ) :
    carrierParityPrefix S n ∆ countableParityCarrier S ⊆ ⋃ k, S (k + n) := by
  intro p hp
  by_contra hTail
  have hStable (m : ℕ) (hm : n ≤ m) : p ∈ carrierParityPrefix S m ↔ p ∈ carrierParityPrefix S n := by
    induction m, hm using Nat.le_induction with
    | base => rfl
    | succ m hm ih =>
      have hOutside : p ∉ S m := fun h => hTail (mem_iUnion.mpr ⟨m - n, by rwa [Nat.sub_add_cancel hm]⟩)
      simpa [carrierParityPrefix, Set.symmDiff_def, hOutside] using ih
  have hEquivalent : p ∈ carrierParityPrefix S n ↔ p ∈ countableParityCarrier S := by
    rw [mem_countableParityCarrier_iff]
    constructor
    · intro hn
      exact ⟨n, fun m hm => (hStable m hm).mpr hn⟩
    · rintro ⟨m, hm⟩
      exact (hStable (max n m) (le_max_left _ _)).mp (hm (max n m) (le_max_right _ _))
  have hOutside : p ∉ carrierParityPrefix S n ∆ countableParityCarrier S := by
    simp [Set.symmDiff_def, hEquivalent]
  exact hOutside hp

private theorem mem_carrierParityPrefix_iff_odd_card (S : ℕ → Set α) (p : α) (n : ℕ) :
    letI := Classical.propDecidable
    p ∈ carrierParityPrefix S n ↔ Odd ((Finset.range n).filter fun i => p ∈ S i).card := by
  classical
  induction n with
  | zero => simp [carrierParityPrefix]
  | succ n ih =>
    by_cases hp : p ∈ S n
    · have hn : n ∉ (Finset.range n).filter fun i => p ∈ S i :=
        fun h => Finset.notMem_range_self (Finset.mem_filter.mp h).1
      rw [Finset.range_add_one, Finset.filter_insert, ite_eq_left hp, Finset.card_insert_of_notMem hn, Nat.odd_add_one]
      simp [carrierParityPrefix, Set.symmDiff_def, hp, ih]
    · rw [Finset.range_add_one, Finset.filter_insert, ite_eq_right hp]
      simp [carrierParityPrefix, Set.symmDiff_def, hp, ih]

/-- At points belonging to only finitely many sets, the eventual parity
carrier counts exactly the parity of that finite multiplicity. -/
theorem mem_countableParityCarrier_iff_odd_ncard {S : ℕ → Set α} {p : α}
    (h : {i | p ∈ S i}.Finite) : p ∈ countableParityCarrier S ↔ Odd {i | p ∈ S i}.ncard := by
  classical
  obtain ⟨N, hN⟩ := h.toFinset.exists_nat_subset_range
  have hStable (n : ℕ) (hn : N ≤ n) : p ∈ carrierParityPrefix S n ↔ Odd {i | p ∈ S i}.ncard := by
    rw [mem_carrierParityPrefix_iff_odd_card, Set.ncard_eq_toFinset_card _ h]
    have hEq : ((Finset.range n).filter fun i => p ∈ S i) = h.toFinset := by
      ext i
      rw [Finset.mem_filter, Set.Finite.mem_toFinset]
      change (i ∈ Finset.range n ∧ p ∈ S i) ↔ p ∈ S i
      exact and_iff_right_of_imp fun hi => Finset.range_mono hn (hN (h.mem_toFinset.mpr hi))
    rw [hEq]
  rw [mem_countableParityCarrier_iff]
  constructor
  · rintro ⟨n, hn⟩
    exact (hStable (max N n) (le_max_left _ _)).mp (hn (max N n) (le_max_right _ _))
  · intro hp
    exact ⟨N, fun n hn => (hStable n hn).mpr hp⟩

private theorem mem_carrierParityPrefix_of_one_carrier {S : ℕ → Set α} {p : α}
    (hPair : ∀ ⦃i j : ℕ⦄, i ≠ j → p ∈ S i → p ∉ S j) (n : ℕ) :
    p ∈ carrierParityPrefix S n ↔ ∃ i < n, p ∈ S i := by
  induction n with
  | zero => simp [carrierParityPrefix]
  | succ n ih =>
    simp only [carrierParityPrefix, Set.symmDiff_def, mem_union, Set.mem_sdiff, ih]
    constructor
    · rintro (⟨⟨i, hi, hp⟩, _⟩ | ⟨hp, _⟩)
      · exact ⟨i, hi.trans (Nat.lt_succ_self n), hp⟩
      · exact ⟨n, Nat.lt_succ_self n, hp⟩
    · rintro ⟨i, hi, hp⟩
      rcases (Nat.le_of_lt_succ hi).lt_or_eq with hn | he
      · exact Or.inl ⟨⟨i, hn, hp⟩, hPair hn.ne hp⟩
      · subst i
        exact Or.inr ⟨hp, fun ⟨j, hj, hq⟩ => hPair hj.ne hq hp⟩

/-- For a countable family whose pairwise intersections have measure
zero, its countable parity carrier agrees with the union almost everywhere. -/
theorem countableParityCarrier_ae_eq_iUnion_of_pairwise
    [MeasurableSpace α] (μ : Measure α) (S : ℕ → Set α) (hS : Pairwise (AEDisjoint μ on S)) :
    countableParityCarrier S =ᵐ[μ] ⋃ n, S n := by
  let B (ij : ℕ × ℕ) := if ij.1 = ij.2 then ∅ else S ij.1 ∩ S ij.2
  have hB (ij : ℕ × ℕ) : μ (B ij) = 0 := by
    by_cases h : ij.1 = ij.2
    · simp [B, h]
    · change μ (if ij.1 = ij.2 then ∅ else S ij.1 ∩ S ij.2) = 0
      rw [ite_eq_right h]
      exact (show AEDisjoint μ (S ij.1) (S ij.2) from hS h)
  have hNull : μ (⋃ ij, B ij) = 0 := measure_iUnion_null hB
  have hOff : ∀ᵐ p ∂μ, p ∉ ⋃ ij, B ij :=
    ae_iff.mpr (by simpa only [not_not, ofPred_mem_eq] using hNull)
  filter_upwards [hOff] with p hp
  have hPair : ∀ ⦃i j : ℕ⦄, i ≠ j → p ∈ S i → p ∉ S j := by
    intro i j hne hi hj
    apply hp
    refine mem_iUnion.mpr ⟨(i, j), ?_⟩
    simpa only [B, ite_eq_right hne] using (show p ∈ S i ∩ S j from ⟨hi, hj⟩)
  apply propext
  refine ⟨fun ht => countableParityCarrier_subset_iUnion S ht, ?_⟩
  intro hu
  obtain ⟨i, hi⟩ := mem_iUnion.mp hu
  exact mem_countableParityCarrier_iff.mpr ⟨i + 1, fun n hn =>
    (mem_carrierParityPrefix_of_one_carrier hPair n).mpr ⟨i, (Nat.lt_succ_self i).trans_le hn, hi⟩⟩

variable {basis : LatticeBasis}

attribute [local instance] torusAmbientPolyhedralFlatGroup

/-- With summable carrier lengths, the countable flat sum has the
eventually odd carrier of the finite partial sums. -/
theorem hasTorusRectifiableCarrierClass_countableParity
    (S : ℕ → Set (Torus basis)) (hS : ∀ n, MeasurableSet (S n))
    (z : ℕ → TorusAmbientFlatChains basis) (hz : ∀ n, HasTorusRectifiableCarrierClass (S n) (z n))
    (hLength : (∑' n, (μH[1] : Measure (Torus basis)) (S n)) < ∞) :
    Summable (fun n => ‖z n‖) ∧
      HasTorusRectifiableCarrierClass (countableParityCarrier S) (∑' n, z n) := by
  let μ := (μH[1] : Measure (Torus basis))
  have hEach (n : ℕ) : μ (S n) < ∞ := (ENNReal.le_tsum (f := fun i => μ (S i)) n).trans_lt hLength
  have hBound (n : ℕ) : ‖z n‖ ≤ μ.real (S n) :=
    norm_le_of_hasTorusAmbientMassBound _ ((hz n).hasAmbientMassBound (hS n) (hEach n))
  have hAbs : Summable (fun n => ‖z n‖) :=
    (ENNReal.summable_toReal hLength.ne).of_nonneg_of_le (fun _ => norm_nonneg _) hBound
  refine ⟨hAbs, ?_⟩
  have hUnionLen : μ (⋃ i, S i) < ∞ := (measure_iUnion_le S).trans_lt hLength
  have hPm (n : ℕ) : MeasurableSet (carrierParityPrefix S n) := measurableSet_carrierParityPrefix S hS n
  have hPL (n : ℕ) : μ (carrierParityPrefix S n) < ∞ :=
    (measure_mono (carrierParityPrefix_subset_iUnion S n)).trans_lt hUnionLen
  have hP (n : ℕ) : HasTorusRectifiableCarrierClass (carrierParityPrefix S n) (∑ i ∈ Finset.range n, z i) := by
    induction n with
    | zero =>
      obtain ⟨u, hu, hMass⟩ := ((hz 0).arcRectifiableCarrier.mono (empty_subset _)).exists_hasTorusRectifiableCarrierClass
        MeasurableSet.empty (by simp)
      have hNorm : ‖u‖ ≤ 0 := by simpa using norm_le_of_hasTorusAmbientMassBound _ hMass
      have hU : u = 0 := norm_eq_zero.mp (le_antisymm hNorm (norm_nonneg _))
      simpa only [carrierParityPrefix, Finset.range_zero, Finset.sum_empty, hU] using hu
    | succ n ih =>
      rw [carrierParityPrefix, Finset.sum_range_succ]
      exact ih.symmDiff (hPm n) (hS n) (hPL n) (hEach n) (hz n)
  let T := countableParityCarrier S
  have hTm : MeasurableSet T := measurableSet_countableParityCarrier S hS
  have hTL : μ T < ∞ := (measure_mono (countableParityCarrier_subset_iUnion S)).trans_lt hUnionLen
  have hRect : TorusArcRectifiableCarrier T := TorusArcRectifiableCarrier.of_ae_countable_cover S
    (fun i => (hz i).arcRectifiableCarrier) (by rw [sdiff_eq_empty.mpr (countableParityCarrier_subset_iUnion S), measure_empty])
  obtain ⟨w, hw, _⟩ := hRect.exists_hasTorusRectifiableCarrierClass hTm hTL
  let b (n : ℕ) := ∑' k, μ (S (k + n))
  have hB (n : ℕ) : b n < ∞ :=
    (ENNReal.tsum_comp_le_tsum_of_injective (f := fun k : ℕ => k + n) (fun _ _ h => Nat.add_right_cancel h)
      (fun k => μ (S k))).trans_lt hLength
  have hBlim : Tendsto (fun n => (b n).toReal) atTop (𝓝 0) := by
    have h := (ENNReal.continuousAt_toReal ENNReal.zero_ne_top).tendsto.comp
      (ENNReal.tendsto_sum_nat_add (fun k => μ (S k)) hLength.ne)
    simpa only [b, Function.comp_def, ENNReal.toReal_zero] using h
  have hNear (n : ℕ) : dist (∑ i ∈ Finset.range n, z i) w ≤ (b n).toReal := by
    refine (dist_torusRectifiableCarrierClasses_le (hPm n) hTm (hPL n) hTL (hP n) hw).trans ?_
    apply ENNReal.toReal_mono (hB n).ne
    exact (measure_mono (carrierParityPrefix_symmDiff_countableParityCarrier_subset S n)).trans (measure_iUnion_le _)
  have hLimit := tendsto_iff_dist_tendsto_zero.mpr (squeeze_zero (fun _ => dist_nonneg) hNear hBlim)
  have hEqual := tendsto_nhds_unique hAbs.of_norm.hasSum.tendsto_sum_nat hLimit
  rwa [hEqual]

/-- A summable family of carrier classes on an arbitrary countable index
set has a rectifiable carrier contained in the union of its members. At
points of finite multiplicity, exactly the odd multiplicities survive. -/
theorem exists_rectifiableCarrierClass_of_countable_sum
    {J : Type*} [Countable J] (S : J → Set (Torus basis)) (hS : ∀ j, MeasurableSet (S j))
    (z : J → TorusAmbientFlatChains basis) (hz : ∀ j, HasTorusRectifiableCarrierClass (S j) (z j))
    (hLength : (∑' j, (μH[1] : Measure (Torus basis)) (S j)) < ∞) :
    ∃ T : Set (Torus basis), MeasurableSet T ∧ T ⊆ (⋃ j, S j) ∧
      (μH[1] : Measure (Torus basis)) T < ∞ ∧ HasTorusRectifiableCarrierClass T (∑' j, z j) ∧
      (Pairwise (AEDisjoint (μH[1] : Measure (Torus basis)) on S) → T =ᵐ[(μH[1] : Measure (Torus basis))] ⋃ j, S j) ∧
      (∀ p, {j | p ∈ S j}.Finite → (p ∈ T ↔ Odd {j | p ∈ S j}.ncard)) := by
  classical
  let μ := (μH[1] : Measure (Torus basis))
  obtain ⟨e, he⟩ := exists_injective_nat J
  obtain ⟨γ⟩ := nonempty_embeddedTorusArc basis
  let S' := Function.extend e S (fun _ => ∅)
  let z' := Function.extend e z 0
  have hMissing (n : ℕ) (hn : n ∉ range e) : S' n = ∅ := Function.extend_apply' _ _ _ hn
  have hSm (n : ℕ) : MeasurableSet (S' n) := by
    by_cases h : n ∈ range e
    · obtain ⟨j, rfl⟩ := h
      simpa only [S', he.extend_apply] using hS j
    · rw [hMissing n h]
      exact MeasurableSet.empty
  have hClass (n : ℕ) : HasTorusRectifiableCarrierClass (S' n) (z' n) := by
    by_cases h : n ∈ range e
    · obtain ⟨j, rfl⟩ := h
      simpa only [S', z', he.extend_apply] using hz j
    · rw [hMissing n h, show z' n = 0 from Function.extend_apply' _ _ _ h]
      exact γ.emptyCarrierClass
  have hMeasures : (fun n => μ (S' n)) = Function.extend e (fun j => μ (S j)) 0 := by
    funext n
    by_cases h : n ∈ range e
    · obtain ⟨j, rfl⟩ := h
      simp only [S', he.extend_apply]
    · rw [hMissing n h, measure_empty, Function.extend_apply' _ _ _ h, Pi.zero_apply]
  have hSum : (∑' n, μ (S' n)) < ∞ := by
    rwa [hMeasures, tsum_extend_zero he]
  have hCover : (⋃ n, S' n) ⊆ ⋃ j, S j := by
    intro p hp
    obtain ⟨n, hpn⟩ := mem_iUnion.mp hp
    by_cases h : n ∈ range e
    · obtain ⟨j, rfl⟩ := h
      exact mem_iUnion.mpr ⟨j, by simpa only [S', he.extend_apply] using hpn⟩
    · rw [hMissing n h] at hpn
      exact hpn.elim
  let T := countableParityCarrier S'
  have hSub : T ⊆ ⋃ j, S j := (countableParityCarrier_subset_iUnion S').trans hCover
  have hFin : μ T < ∞ := ((measure_mono hSub).trans (measure_iUnion_le S)).trans_lt hLength
  refine ⟨T, measurableSet_countableParityCarrier S' hSm, hSub, hFin, ?_, ?_, ?_⟩
  · have h := (hasTorusRectifiableCarrierClass_countableParity S' hSm z' hClass hSum).2
    simpa only [z', tsum_extend_zero he] using h
  · intro hPair
    have hEq : (⋃ n, S' n) = ⋃ j, S j := by
      refine hCover.antisymm ?_
      intro p hp
      obtain ⟨j, hj⟩ := mem_iUnion.mp hp
      exact mem_iUnion.mpr ⟨e j, by simpa only [S', he.extend_apply] using hj⟩
    rw [← hEq]
    apply countableParityCarrier_ae_eq_iUnion_of_pairwise
    intro n m hnm
    change AEDisjoint μ (S' n) (S' m)
    by_cases hn : n ∈ range e
    · by_cases hm : m ∈ range e
      · obtain ⟨i, rfl⟩ := hn
        obtain ⟨j, rfl⟩ := hm
        simpa only [S', he.extend_apply] using hPair (fun hij => hnm (congrArg e hij))
      · simp [hMissing m hm, AEDisjoint]
    · simp [hMissing n hn, AEDisjoint]
  · intro p hp
    have hIndex : {n | p ∈ S' n} = e '' {j | p ∈ S j} := by
      ext n
      constructor
      · intro hpn
        by_cases hn : n ∈ range e
        · obtain ⟨j, rfl⟩ := hn
          exact ⟨j, by simpa only [mem_ofPred_eq, S', he.extend_apply] using hpn, rfl⟩
        · rw [mem_ofPred_eq, hMissing n hn] at hpn
          exact hpn.elim
      · rintro ⟨j, hj, rfl⟩
        simpa only [mem_ofPred_eq, S', he.extend_apply] using hj
    have hFinite : {n | p ∈ S' n}.Finite := hIndex.symm ▸ hp.image e
    change (p ∈ countableParityCarrier S') ↔ _
    rw [mem_countableParityCarrier_iff_odd_ncard hFinite, hIndex, ncard_image_of_injective _ he]

/-- The flat sum of a countable family with pairwise length-null overlap
is represented by the union of its carriers. -/
theorem hasTorusRectifiableCarrierClass_iUnion_of_pairwise
    {J : Type*} [Countable J] (S : J → Set (Torus basis)) (hS : ∀ j, MeasurableSet (S j))
    (z : J → TorusAmbientFlatChains basis) (hz : ∀ j, HasTorusRectifiableCarrierClass (S j) (z j))
    (hLength : (∑' j, (μH[1] : Measure (Torus basis)) (S j)) < ∞)
    (hDis : Pairwise (AEDisjoint (μH[1] : Measure (Torus basis)) on S)) :
    HasTorusRectifiableCarrierClass (⋃ j, S j) (∑' j, z j) := by
  obtain ⟨_, _, _, _, h, hEq, _⟩ := exists_rectifiableCarrierClass_of_countable_sum S hS z hz hLength
  exact h.of_ae_eq (MeasurableSet.iUnion hS) (hEq hDis)

end MinMax.FlatTorus
