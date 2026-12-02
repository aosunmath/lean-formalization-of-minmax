import MinMax.FlatTorus.TorusRectifiableCarrierIndependence
import Mathlib.Logic.Equiv.Nat

/-! # Symmetric-difference addition of finite-length rectifiable carriers -/

namespace MinMax.FlatTorus

open Function MeasureTheory Metric Set unitInterval
open scoped ENNReal symmDiff

variable {basis : LatticeBasis}

attribute [local instance] torusAmbientPolyhedralFlatGroup

/-- The countable arc-cover property passes to subsets. -/
theorem TorusArcRectifiableCarrier.mono {S T : Set (Torus basis)}
    (hT : TorusArcRectifiableCarrier T) (hST : S ⊆ T) : TorusArcRectifiableCarrier S := by
  obtain ⟨γ, hγ⟩ := hT
  exact ⟨γ, measure_mono_null (sdiff_subset_sdiff_left hST) hγ⟩

/-- A carrier represented by arc restrictions is covered by those arcs
up to a set of zero length. -/
theorem HasTorusRectifiableCarrierClass.arcRectifiableCarrier {S : Set (Torus basis)}
    {z : TorusAmbientFlatChains basis} (hZ : HasTorusRectifiableCarrierClass S z) : TorusArcRectifiableCarrier S := by
  obtain ⟨γ, P, _, _, _, hSub, hNull, _, _⟩ := hZ
  refine ⟨γ, measure_mono_null ?_ hNull⟩
  apply sdiff_subset_sdiff_right
  exact iUnion_mono fun n => (hSub n).trans inter_subset_right

/-- Disjoint union of rectifiable carriers corresponds to addition of
their ambient flat classes. -/
theorem HasTorusRectifiableCarrierClass.union_of_disjoint {S T : Set (Torus basis)}
    (hDis : Disjoint S T) {z w : TorusAmbientFlatChains basis}
    (hZ : HasTorusRectifiableCarrierClass S z) (hW : HasTorusRectifiableCarrierClass T w) :
    HasTorusRectifiableCarrierClass (S ∪ T) (z + w) := by
  obtain ⟨γ, P, u, hP, hDP, hSubP, hMissP, hu, hSumU⟩ := hZ
  obtain ⟨η, Q, v, hQ, hDQ, hSubQ, hMissQ, hv, hSumV⟩ := hW
  let e := Equiv.natSumNatEquivNat.symm
  let κ := Sum.elim γ η
  let A := Sum.elim P Q
  let a := Sum.elim u v
  have hM : ∀ i, MeasurableSet (A i) := by
    rintro (i | i)
    · exact hP i
    · exact hQ i
  have hSep : Pairwise (Disjoint on A) := by
    rintro (i | i) (j | j) hne
    · exact hDP (fun he => hne (congrArg Sum.inl he))
    · exact hDis.mono ((hSubP i).trans inter_subset_left) ((hSubQ j).trans inter_subset_left)
    · exact hDis.symm.mono ((hSubQ i).trans inter_subset_left) ((hSubP j).trans inter_subset_left)
    · exact hDQ (fun he => hne (congrArg Sum.inr he))
  have hSub : ∀ i, A i ⊆ (S ∪ T) ∩ range (κ i).path := by
    rintro (i | i) p hp
    · exact ⟨Or.inl (hSubP i hp).1, (hSubP i hp).2⟩
    · exact ⟨Or.inr (hSubQ i hp).1, (hSubQ i hp).2⟩
  have hUnion : (⋃ n, A (e n)) = (⋃ n, P n) ∪ ⋃ n, Q n := by
    rw [e.surjective.iUnion_comp]
    ext p
    constructor
    · intro hp
      obtain ⟨i | i, hi⟩ := mem_iUnion.mp hp
      · exact Or.inl (mem_iUnion.mpr ⟨i, hi⟩)
      · exact Or.inr (mem_iUnion.mpr ⟨i, hi⟩)
    · rintro (hp | hp)
      · obtain ⟨i, hi⟩ := mem_iUnion.mp hp
        exact mem_iUnion.mpr ⟨Sum.inl i, hi⟩
      · obtain ⟨i, hi⟩ := mem_iUnion.mp hp
        exact mem_iUnion.mpr ⟨Sum.inr i, hi⟩
  have hMiss : (μH[1] : Measure (Torus basis)) ((S ∪ T) \ ⋃ n, A (e n)) = 0 := by
    rw [hUnion]
    apply measure_mono_null _ (measure_union_null hMissP hMissQ)
    rintro p ⟨hp | hp, hoff⟩
    · exact Or.inl ⟨hp, fun hi => hoff (Or.inl hi)⟩
    · exact Or.inr ⟨hp, fun hi => hoff (Or.inr hi)⟩
  have hR (i : ℕ ⊕ ℕ) : HasTorusMeasurableArcRestriction (κ i).initialLift (κ i).path (κ i).projects
      ((κ i).path ⁻¹' A i) (a i) := by
    cases i with
    | inl i => exact hu i
    | inr i => exact hv i
  have hSum : HasSum a (z + w) := HasSum.sum hSumU hSumV
  exact ⟨κ ∘ e, A ∘ e, a ∘ e, fun n => hM (e n),
    fun _ _ hne => hSep (fun he => hne (e.injective he)),
    fun n => hSub (e n), hMiss, fun n => hR (e n), e.hasSum_iff.mpr hSum⟩

/-- Addition of finite-length mod-two rectifiable classes corresponds to
symmetric difference of their carriers. -/
theorem HasTorusRectifiableCarrierClass.symmDiff {S T : Set (Torus basis)}
    (hS : MeasurableSet S) (hT : MeasurableSet T)
    (hSL : (μH[1] : Measure (Torus basis)) S < ∞) (hTL : (μH[1] : Measure (Torus basis)) T < ∞)
    {z w : TorusAmbientFlatChains basis}
    (hZ : HasTorusRectifiableCarrierClass S z) (hW : HasTorusRectifiableCarrierClass T w) :
    HasTorusRectifiableCarrierClass (S ∆ T) (z + w) := by
  let μ := (μH[1] : Measure (Torus basis))
  have hLeft : μ (S \ T) < ∞ := (measure_mono sdiff_subset).trans_lt hSL
  have hRight : μ (T \ S) < ∞ := (measure_mono sdiff_subset).trans_lt hTL
  have hCommon : μ (S ∩ T) < ∞ := (measure_mono inter_subset_left).trans_lt hSL
  obtain ⟨u, hu, _⟩ := (hZ.arcRectifiableCarrier.mono sdiff_subset).exists_hasTorusRectifiableCarrierClass
    (hS.diff hT) hLeft
  obtain ⟨v, hv, _⟩ := (hW.arcRectifiableCarrier.mono sdiff_subset).exists_hasTorusRectifiableCarrierClass
    (hT.diff hS) hRight
  obtain ⟨a, ha, _⟩ := (hZ.arcRectifiableCarrier.mono inter_subset_left).exists_hasTorusRectifiableCarrierClass
    (hS.inter hT) hCommon
  have hUS : HasTorusRectifiableCarrierClass S (u + a) := by
    have h := hu.union_of_disjoint (disjoint_left.mpr fun _ hp hq => hp.2 hq.2) ha
    rwa [union_comm, inter_union_sdiff S T] at h
  have hVT : HasTorusRectifiableCarrierClass T (v + a) := by
    have h := hv.union_of_disjoint (disjoint_left.mpr fun _ hp hq => hp.2 hq.1) ha
    rwa [union_comm, inter_comm S T, inter_union_sdiff T S] at h
  have hD : Disjoint (S \ T) (T \ S) := disjoint_left.mpr fun _ hp hq => hp.2 hq.1
  have hClass := hu.union_of_disjoint hD hv
  change HasTorusRectifiableCarrierClass (S ∆ T) (u + v) at hClass
  rw [hZ.unique hSL hUS, hW.unique hTL hVT]
  have hAdd : (u + a) + (v + a) = u + v := by
    calc
      _ = u + v + (a + a) := by abel
      _ = u + v := by rw [torusAmbientFlatChains_add_self, add_zero]
  rwa [hAdd]

end MinMax.FlatTorus
