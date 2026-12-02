import MinMax.FlatTorus.QuotientRegularCovering
import Mathlib.Topology.Connected.LocallyConnected

/-! # Decomposing the regular parameter set of a quotient path -/

namespace MinMax.FlatTorus.AffineTorusAction

open Function MeasureTheory Metric Set Topology unitInterval
open scoped ENNReal

variable {G : Type*} [Group G] [Finite G] {basis : LatticeBasis} (A : AffineTorusAction G basis)

/-- The regular locus in a finite affine orbit quotient is open. -/
theorem isOpen_regularOrbitLocus : letI := A.torusMulAction; IsOpen A.regularOrbitLocus := by
  let _ := A.torusMulAction
  let q := torusOrbitProjection G basis
  have hq : IsQuotientMap q := isQuotientMap_quotient_mk'
  apply hq.isOpen_preimage.mp
  have hSet : q ⁻¹' A.regularOrbitLocus =
      ⋂ g : {g : G // g ≠ 1}, {x : Torus basis | g.val • x ≠ x} := by
    ext x
    rw [mem_iInter]
    constructor
    · intro hx g hg
      have hs := A.stabilizer_eq_bot_of_projection_mem_regularOrbitLocus x hx
      have hm : g.val ∈ MulAction.stabilizer G x := hg
      rw [hs, Subgroup.mem_bot] at hm
      exact g.property hm
    · intro hx
      have hs : MulAction.stabilizer G x = ⊥ := by
        apply le_antisymm _ bot_le
        intro g hg
        rw [Subgroup.mem_bot]
        by_contra hne
        exact hx ⟨g, hne⟩ hg
      exact mem_image_of_mem q hs
  rw [hSet]
  exact isOpen_iInter_of_finite fun g =>
    (isClosed_eq (A.isometry_smul g.val).continuous continuous_id).isOpen_compl

private theorem exists_Ioo_of_open_preconnected_subset_unitInterval (V : Set ℝ)
    (hV : IsOpen V) (hPre : IsPreconnected V) (hne : V.Nonempty)
    (hSub : V ⊆ Ioo 0 1) : ∃ a b : ℝ, 0 ≤ a ∧ a < b ∧ b ≤ 1 ∧ V = Ioo a b := by
  have hlo : BddBelow V := ⟨0, fun _ hx => (hSub hx).1.le⟩
  have hhi : BddAbove V := ⟨1, fun _ hx => (hSub hx).2.le⟩
  have hEq : V = Ioo (sInf V) (sSup V) := by
    ext x
    constructor
    · intro hx
      obtain ⟨r, hr, hBall⟩ := Metric.isOpen_iff.mp hV x hx
      have hl : x - r / 2 ∈ V := hBall (by rw [mem_ball, Real.dist_eq]; apply abs_lt.mpr; constructor <;> linarith)
      have hu : x + r / 2 ∈ V := hBall (by rw [mem_ball, Real.dist_eq]; apply abs_lt.mpr; constructor <;> linarith)
      exact ⟨(csInf_le hlo hl).trans_lt (by linarith), (show x < x + r / 2 by linarith).trans_le (le_csSup hhi hu)⟩
    · intro hx
      obtain ⟨u, hu, hux⟩ := exists_lt_of_csInf_lt hne hx.1
      obtain ⟨v, hv, hxv⟩ := exists_lt_of_lt_csSup hne hx.2
      exact hPre.ordConnected.out hu hv ⟨hux.le, hxv.le⟩
  obtain ⟨x, hx⟩ := hne
  have hx' : x ∈ Ioo (sInf V) (sSup V) := hEq ▸ hx
  exact ⟨sInf V, sSup V, le_csInf ⟨x, hx⟩ (fun _ hy => (hSub hy).1.le), hx'.1.trans hx'.2,
    csSup_le ⟨x, hx⟩ (fun _ hy => (hSub hy).2.le), hEq⟩

private theorem mem_connectedComponentIn_of_mem_closure {U : Set ℝ} {x z : ℝ}
    (hx : x ∈ U) (hz : z ∈ U) (h : z ∈ closure (connectedComponentIn U x)) :
    z ∈ connectedComponentIn U x := by
  let v : U := ⟨x, hx⟩
  let w : U := ⟨z, hz⟩
  have hC : connectedComponentIn U x = (Subtype.val : U → ℝ) '' connectedComponent v :=
    connectedComponentIn_eq_image hx
  have hW : w ∈ closure (connectedComponent v) := by
    rw [IsEmbedding.subtypeVal.closure_eq_preimage_closure_image, ← hC]
    exact h
  rw [isClosed_connectedComponent.closure_eq] at hW
  rw [hC]
  exact ⟨w, hW, rfl⟩

/-- Except for the two original endpoints, the regular times of a continuous
quotient path form a countable disjoint union of bounded open intervals.
The boundary of each interval lies outside this regular parameter set. -/
theorem exists_regularParameterIntervals : letI := A.torusMulAction
    ∀ γ : C(I, TorusOrbit G basis),
      let U := Ioo (0 : ℝ) 1 ∩ (γ ∘ projIcc 0 1 zero_le_one) ⁻¹' A.regularOrbitLocus
      ∃ (J : Set (ℝ × ℝ)), J.Countable ∧
        (∀ p ∈ J, 0 ≤ p.1 ∧ p.1 < p.2 ∧ p.2 ≤ 1) ∧
        J.PairwiseDisjoint (fun p => Ioo p.1 p.2) ∧
        U = (⋃ p ∈ J, Ioo p.1 p.2) ∧
        ∀ p ∈ J, p.1 ∉ U ∧ p.2 ∉ U := by
  let _ := A.torusMulAction
  intro γ
  let U := Ioo (0 : ℝ) 1 ∩ (γ ∘ projIcc 0 1 zero_le_one) ⁻¹' A.regularOrbitLocus
  have hU : IsOpen U := isOpen_Ioo.inter
    (A.isOpen_regularOrbitLocus.preimage (γ.continuous.comp continuous_projIcc))
  let S : Set (Set ℝ) := {V | ∃ x ∈ U, V = connectedComponentIn U x}
  have hOpen (V : Set ℝ) (hV : V ∈ S) : IsOpen V := by
    obtain ⟨x, _, rfl⟩ := hV
    exact hU.connectedComponentIn
  have hNonempty (V : Set ℝ) (hV : V ∈ S) : V.Nonempty := by
    obtain ⟨x, hx, rfl⟩ := hV
    exact ⟨x, mem_connectedComponentIn hx⟩
  have hDis : S.PairwiseDisjoint (id : Set ℝ → Set ℝ) := by
    rintro V ⟨x, hx, rfl⟩ W ⟨y, hy, rfl⟩ hne
    change Disjoint (connectedComponentIn U x) (connectedComponentIn U y)
    rw [disjoint_left]
    intro z hzV hzW
    exact hne ((connectedComponentIn_eq hzV).trans (connectedComponentIn_eq hzW).symm)
  have hCount := hDis.countable_of_isOpen hOpen hNonempty
  have hInt (V : S) : ∃ a b : ℝ, 0 ≤ a ∧ a < b ∧ b ≤ 1 ∧ V.val = Ioo a b := by
    obtain ⟨x, _, hx⟩ := V.property
    exact exists_Ioo_of_open_preconnected_subset_unitInterval V (hOpen V V.property)
      (by rw [hx]; exact isPreconnected_connectedComponentIn) (hNonempty V V.property)
      (by rw [hx]; exact (connectedComponentIn_subset U x).trans inter_subset_left)
  choose a b ha hab hb hInterval using hInt
  let F (V : S) : ℝ × ℝ := (a V, b V)
  let _ : Countable S := hCount.to_subtype
  refine ⟨range F, countable_range F, ?_, ?_, ?_, ?_⟩
  · rintro _ ⟨V, rfl⟩
    exact ⟨ha V, hab V, hb V⟩
  · rintro _ ⟨V, rfl⟩ _ ⟨W, rfl⟩ hne
    change Disjoint (Ioo (a V) (b V)) (Ioo (a W) (b W))
    rw [← hInterval V, ← hInterval W]
    exact hDis V.property W.property (fun he => hne (congrArg F (Subtype.ext he)))
  · change U = ⋃ p ∈ range F, Ioo p.1 p.2
    ext x
    constructor
    · intro hx
      let V : S := ⟨connectedComponentIn U x, x, hx, rfl⟩
      refine mem_iUnion₂.mpr ⟨F V, mem_range_self V, ?_⟩
      change x ∈ Ioo (a V) (b V)
      exact hInterval V ▸ (show x ∈ V.val from mem_connectedComponentIn hx)
    · intro hx
      obtain ⟨_, ⟨V, rfl⟩, hxV⟩ := mem_iUnion₂.mp hx
      obtain ⟨y, _, hy⟩ := V.property
      have hMem : x ∈ V.val := (hInterval V).symm ▸ (show x ∈ Ioo (a V) (b V) from hxV)
      exact connectedComponentIn_subset U y (hy ▸ hMem)
  · rintro _ ⟨V, rfl⟩
    obtain ⟨x, hx, hV⟩ := V.property
    have hC : closure (connectedComponentIn U x) = Icc (a V) (b V) := by
      rw [← hV, hInterval V, closure_Ioo (hab V).ne]
    have hI : connectedComponentIn U x = Ioo (a V) (b V) := hV.symm.trans (hInterval V)
    constructor
    · intro hA
      have hMem := mem_connectedComponentIn_of_mem_closure hx hA
        (hC.symm ▸ left_mem_Icc.mpr (hab V).le)
      rw [hI] at hMem
      exact lt_irrefl _ hMem.1
    · intro hB
      have hMem := mem_connectedComponentIn_of_mem_closure hx hB
        (hC.symm ▸ right_mem_Icc.mpr (hab V).le)
      rw [hI] at hMem
      exact lt_irrefl _ hMem.2

/-- A cover by nonempty open intervals with endpoints outside the covered
set determines its intervals uniquely. -/
theorem eq_of_maximal_openInterval_covers {U : Set ℝ} {J K : Set (ℝ × ℝ)}
    (hJ : U = ⋃ p ∈ J, Ioo p.1 p.2) (hK : U = ⋃ p ∈ K, Ioo p.1 p.2)
    (hneJ : ∀ p ∈ J, p.1 < p.2) (hneK : ∀ p ∈ K, p.1 < p.2)
    (hEndJ : ∀ p ∈ J, p.1 ∉ U ∧ p.2 ∉ U) (hEndK : ∀ p ∈ K, p.1 ∉ U ∧ p.2 ∉ U) : J = K := by
  have hSub {S T : Set (ℝ × ℝ)}
      (hS : U = ⋃ p ∈ S, Ioo p.1 p.2) (hT : U = ⋃ p ∈ T, Ioo p.1 p.2)
      (hne : ∀ p ∈ S, p.1 < p.2)
      (hSends : ∀ p ∈ S, p.1 ∉ U ∧ p.2 ∉ U) (hTends : ∀ p ∈ T, p.1 ∉ U ∧ p.2 ∉ U) : S ⊆ T := by
    intro p hp
    let x := (p.1 + p.2) / 2
    have hxP : x ∈ Ioo p.1 p.2 := by
      have hlt := hne p hp
      dsimp [x]
      exact ⟨by linarith, by linarith⟩
    have hPS : Ioo p.1 p.2 ⊆ U := by
      rw [hS]
      exact fun _ ht => mem_iUnion₂.mpr ⟨p, hp, ht⟩
    have hx := hPS hxP
    rw [hT] at hx
    obtain ⟨q, hq, hxQ⟩ := mem_iUnion₂.mp hx
    have hQT : Ioo q.1 q.2 ⊆ U := by
      rw [hT]
      exact fun _ ht => mem_iUnion₂.mpr ⟨q, hq, ht⟩
    have hStart : p.1 = q.1 := le_antisymm
      (le_of_not_gt fun h => (hSends p hp).1 (hQT ⟨h, hxP.1.trans hxQ.2⟩))
      (le_of_not_gt fun h => (hTends q hq).1 (hPS ⟨h, hxQ.1.trans hxP.2⟩))
    have hEnd : p.2 = q.2 := le_antisymm
      (le_of_not_gt fun h => (hTends q hq).2 (hPS ⟨hxP.1.trans hxQ.2, h⟩))
      (le_of_not_gt fun h => (hSends p hp).2 (hQT ⟨hxQ.1.trans hxP.2, h⟩))
    exact (Prod.ext hStart hEnd).symm ▸ hq
  exact Subset.antisymm (hSub hJ hK hneJ hEndJ hEndK) (hSub hK hJ hneK hEndK hEndJ)

private theorem measurableSet_and_measure_image_Ioo_of_continuous {Y : Type*}
    [TopologicalSpace Y] [T2Space Y] [MeasurableSpace Y] [BorelSpace Y]
    {μ : Measure Y} [NullSingletonClass μ] {f : ℝ → Y} (hf : Continuous f) {a b : ℝ} :
    MeasurableSet (f '' Ioo a b) ∧ μ (f '' Ioo a b) = μ (f '' Icc a b) := by
  let W := f '' Icc a b
  let V := f '' Ioo a b
  have hVW : V ⊆ W := image_mono Ioo_subset_Icc_self
  have hTwo : (W \ V) ⊆ ({f a, f b} : Set Y) := by
    rintro y ⟨⟨t, ht, rfl⟩, hnot⟩
    rcases eq_or_lt_of_le ht.1 with he | h₁
    · rw [← he]; exact mem_insert _ _
    rcases eq_or_lt_of_le ht.2 with he | h₂
    · rw [he]; exact mem_insert_of_mem _ (mem_singleton _)
    exact (hnot ⟨t, ⟨h₁, h₂⟩, rfl⟩).elim
  have hFinite : (W \ V).Finite := (by simp : ({f a, f b} : Set Y).Finite).subset hTwo
  have hW : MeasurableSet W := (isCompact_Icc.image hf).isClosed.measurableSet
  have hEq : W \ (W \ V) = V := sdiff_sdiff_eq_self hVW
  change MeasurableSet V ∧ μ V = μ W
  refine ⟨hEq ▸ hW.diff hFinite.measurableSet, ?_⟩
  rw [← hEq, measure_sdiff_null (hFinite.measure_zero μ)]

theorem injOn_clamped_unitInterval {Y : Type*} {f : I → Y}
    (h : InjOn f (Ioo (0 : I) 1)) : InjOn (f ∘ projIcc 0 1 zero_le_one) (Ioo 0 1) := by
  intro s hs t ht he
  let s' : I := ⟨s, Ioo_subset_Icc_self hs⟩
  let t' : I := ⟨t, Ioo_subset_Icc_self ht⟩
  change f (projIcc 0 1 zero_le_one s) = f (projIcc 0 1 zero_le_one t) at he
  rw [projIcc_of_mem zero_le_one s'.property, projIcc_of_mem zero_le_one t'.property] at he
  exact congrArg Subtype.val (h (show s' ∈ Ioo 0 1 from hs) (show t' ∈ Ioo 0 1 from ht) he)

/-- For an arc that is injective on the interior, the Hausdorff length of its
regular trace is the sum of the lengths of the closed regular pieces. -/
theorem exists_regularParameterIntervals_additive_length : letI := A.torusMulAction
    letI := A.orbitMetric
    ∀ (γ : C(I, TorusOrbit G basis)),
      let f := (γ : I → TorusOrbit G basis) ∘ projIcc 0 1 zero_le_one
      let U := Ioo (0 : ℝ) 1 ∩ f ⁻¹' A.regularOrbitLocus
      InjOn γ (Ioo (0 : I) 1) →
      ∃ (J : Set (ℝ × ℝ)), J.Countable ∧
        (∀ p ∈ J, 0 ≤ p.1 ∧ p.1 < p.2 ∧ p.2 ≤ 1) ∧
        J.PairwiseDisjoint (fun p => Ioo p.1 p.2) ∧
        U = (⋃ p ∈ J, Ioo p.1 p.2) ∧
        (∀ p ∈ J, p.1 ∉ U ∧ p.2 ∉ U) ∧
        (μH[1] : Measure (TorusOrbit G basis)) (f '' U) =
          ∑' p : J, μH[1] (f '' Icc p.val.1 p.val.2) := by
  let _ := A.torusMulAction
  let _ := A.orbitMetric
  intro γ f U hInj
  obtain ⟨J, hCount, hBounds, hDis, hCover, hEnds⟩ := A.exists_regularParameterIntervals γ
  change U = ⋃ p ∈ J, Ioo p.1 p.2 at hCover
  refine ⟨J, hCount, hBounds, hDis, hCover, hEnds, ?_⟩
  let _ : Countable J := hCount.to_subtype
  let μ : Measure (TorusOrbit G basis) := μH[1]
  let _ : NullSingletonClass μ := Measure.nullSingletonClass_hausdorff _ (by norm_num)
  let S (p : J) := f '' Ioo p.val.1 p.val.2
  have hf : Continuous f := γ.continuous.comp continuous_projIcc
  have hRegular {p : J} {x : ℝ} (hx : x ∈ Ioo p.val.1 p.val.2) : x ∈ Ioo (0 : ℝ) 1 :=
    ⟨(hBounds p.val p.property).1.trans_lt hx.1, hx.2.trans_le (hBounds p.val p.property).2.2⟩
  have hInjF : InjOn f (Ioo 0 1) := injOn_clamped_unitInterval hInj
  have hSD : Pairwise (Disjoint on S) := by
    intro p q hpq
    apply disjoint_left.mpr
    rintro y ⟨s, hs, rfl⟩ ⟨t, ht, he⟩
    have ht' : t = s := hInjF (hRegular (p := q) ht) (hRegular (p := p) hs) he
    exact disjoint_left.mp (hDis p.property q.property (fun e => hpq (Subtype.ext e))) hs (ht' ▸ ht)
  have hS (p : J) : MeasurableSet (S p) ∧ μ (S p) = μ (f '' Icc p.val.1 p.val.2) :=
    measurableSet_and_measure_image_Ioo_of_continuous hf
  have hUnion : f '' U = ⋃ p : J, S p := by
    ext z
    constructor
    · rintro ⟨x, hx, rfl⟩
      rw [hCover] at hx
      obtain ⟨p, hp, hxp⟩ := mem_iUnion₂.mp hx
      exact mem_iUnion.mpr ⟨⟨p, hp⟩, x, hxp, rfl⟩
    · intro hz
      obtain ⟨p, x, hx, rfl⟩ := mem_iUnion.mp hz
      exact ⟨x, hCover.symm ▸ mem_iUnion₂.mpr ⟨p.val, p.property, hx⟩, rfl⟩
  change μ (f '' U) = _
  rw [hUnion, measure_iUnion hSD (fun p => (hS p).1)]
  exact tsum_congr fun p => (hS p).2

end MinMax.FlatTorus.AffineTorusAction
