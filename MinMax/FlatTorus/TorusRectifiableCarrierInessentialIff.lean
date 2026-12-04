import MinMax.FlatTorus.TorusArcIntegerWeightApproximation
import MinMax.FlatTorus.TorusInessentialCarrierWinding

/-!
# The manuscript's inessentiality condition

For a measurable finite-length torus carrier, the manuscript asks that every
integer rectifiable cycle dominated by a finite multiple of restricted length
have trivial homology.  This file identifies that condition with the existing
measure-based predicate `MeasuredArcInessential`.
-/

namespace MinMax.FlatTorus

open Function MeasureTheory Set unitInterval
open scoped ENNReal

variable {basis : LatticeBasis}

private theorem injective_torusPathSubarc_left {a b : Torus basis} {γ : Path a b}
    (hInj : InjOn γ (Ioo (0 : I) 1)) {s : I} (hs : 0 < s) (hs₁ : s < 1)
    (hNoReturn : ∀ u ∈ Ioc (0 : I) s, γ u ≠ γ 0) :
    Injective (torusPathSubarc γ 0 s) := by
  intro p q hpq
  let u := arcIntervalParameter (0 : I) s p
  let v := arcIntervalParameter (0 : I) s q
  change γ u = γ v at hpq
  have hu : u ∈ Icc (0 : I) s := by
    rw [← range_arcIntervalParameter hs.le]
    exact mem_range_self p
  have hv : v ∈ Icc (0 : I) s := by
    rw [← range_arcIntervalParameter hs.le]
    exact mem_range_self q
  have huv : u = v := by
    by_cases hu₀ : u = 0
    · by_cases hv₀ : v = 0
      · exact hu₀.trans hv₀.symm
      · exact False.elim ((hNoReturn v ⟨(bot_lt_iff_ne_bot.mpr hv₀), hv.2⟩)
          (hpq.symm.trans (congrArg γ hu₀)))
    · by_cases hv₀ : v = 0
      · exact False.elim ((hNoReturn u ⟨(bot_lt_iff_ne_bot.mpr hu₀), hu.2⟩)
          (hpq.trans (congrArg γ hv₀)))
      · exact hInj ⟨bot_lt_iff_ne_bot.mpr hu₀, hu.2.trans_lt hs₁⟩
          ⟨bot_lt_iff_ne_bot.mpr hv₀, hv.2.trans_lt hs₁⟩ hpq
  exact injective_arcIntervalParameter hs huv

private theorem injective_torusPathSubarc_right {a b : Torus basis} {γ : Path a b}
    (hInj : InjOn γ (Ioo (0 : I) 1)) {t : I} (h₀t : 0 < t) (ht : t < 1)
    (hNoReturn : ∀ u ∈ Ico t (1 : I), γ u ≠ γ 1) :
    Injective (torusPathSubarc γ t 1) := by
  intro p q hpq
  let u := arcIntervalParameter t (1 : I) p
  let v := arcIntervalParameter t (1 : I) q
  change γ u = γ v at hpq
  have hu : u ∈ Icc t (1 : I) := by
    rw [← range_arcIntervalParameter ht.le]
    exact mem_range_self p
  have hv : v ∈ Icc t (1 : I) := by
    rw [← range_arcIntervalParameter ht.le]
    exact mem_range_self q
  have huv : u = v := by
    by_cases hu₁ : u = 1
    · by_cases hv₁ : v = 1
      · exact hu₁.trans hv₁.symm
      · exact False.elim ((hNoReturn v ⟨hv.1, (lt_top_iff_ne_top.mpr hv₁)⟩)
          (hpq.symm.trans (congrArg γ hu₁)))
    · by_cases hv₁ : v = 1
      · exact False.elim ((hNoReturn u ⟨hu.1, (lt_top_iff_ne_top.mpr hu₁)⟩)
          (hpq.trans (congrArg γ hv₁)))
      · exact hInj ⟨h₀t.trans_le hu.1, lt_top_iff_ne_top.mpr hu₁⟩
          ⟨h₀t.trans_le hv.1, lt_top_iff_ne_top.mpr hv₁⟩ hpq
  exact injective_arcIntervalParameter ht huv

/-- An interior-injective path can be cut into three closed embedded subarcs. -/
private theorem exists_injective_torusPathSubarc_cuts {a b : Torus basis} {γ : Path a b}
    (hInj : InjOn γ (Ioo (0 : I) 1)) :
    ∃ s t : I, 0 < s ∧ s < t ∧ t < 1 ∧
      Injective (torusPathSubarc γ 0 s) ∧
      Injective (torusPathSubarc γ s t) ∧
      Injective (torusPathSubarc γ t 1) := by
  classical
  let oneThird : I := ⟨1 / 3, by norm_num⟩
  let twoThirds : I := ⟨2 / 3, by norm_num⟩
  have hLeft : ∃ s : I, 0 < s ∧ s ≤ oneThird ∧
      ∀ u ∈ Ioc (0 : I) s, γ u ≠ γ 0 := by
    by_cases h : ∃ u ∈ Ioo (0 : I) 1, γ u = γ 0
    · obtain ⟨u, hu, huEq⟩ := h
      have hu₀ : (0 : ℝ) < (u : ℝ) := hu.1
      have hu₁ : (u : ℝ) < 1 := hu.2
      let s : I := ⟨(u : ℝ) / 3, by constructor <;> nlinarith⟩
      refine ⟨s, by change 0 < (u : ℝ) / 3; nlinarith, ?_, ?_⟩
      · change (u : ℝ) / 3 ≤ 1 / 3
        nlinarith
      · intro v hv hvEq
        have hs₁ : s < (1 : I) := by change (u : ℝ) / 3 < 1; nlinarith
        have hvI : v ∈ Ioo (0 : I) 1 := ⟨hv.1, hv.2.trans_lt hs₁⟩
        have hvu : v = u := hInj hvI hu (hvEq.trans huEq.symm)
        have hvle : (v : ℝ) ≤ (u : ℝ) / 3 := hv.2
        have hvu' : (v : ℝ) = (u : ℝ) := congrArg Subtype.val hvu
        nlinarith
    · refine ⟨oneThird, ?_, le_rfl, ?_⟩
      · change (0 : ℝ) < 1 / 3
        norm_num
      intro u hu huEq
      apply h
      refine ⟨u, ⟨hu.1, ?_⟩, huEq⟩
      exact hu.2.trans_lt (by change (1 / 3 : ℝ) < 1; norm_num)
  have hRight : ∃ t : I, twoThirds ≤ t ∧ t < 1 ∧
      ∀ u ∈ Ico t (1 : I), γ u ≠ γ 1 := by
    by_cases h : ∃ u ∈ Ioo (0 : I) 1, γ u = γ 1
    · obtain ⟨u, hu, huEq⟩ := h
      have hu₀ : (0 : ℝ) < (u : ℝ) := hu.1
      have hu₁ : (u : ℝ) < 1 := hu.2
      let t : I := ⟨((u : ℝ) + 2) / 3, by constructor <;> nlinarith⟩
      refine ⟨t, ?_, by change ((u : ℝ) + 2) / 3 < 1; nlinarith, ?_⟩
      · change 2 / 3 ≤ ((u : ℝ) + 2) / 3
        nlinarith
      · intro v hv hvEq
        have ht₀ : (0 : I) < t := by change 0 < ((u : ℝ) + 2) / 3; nlinarith
        have hvI : v ∈ Ioo (0 : I) 1 := ⟨ht₀.trans_le hv.1, hv.2⟩
        have hvu : v = u := hInj hvI hu (hvEq.trans huEq.symm)
        have hvge : ((u : ℝ) + 2) / 3 ≤ (v : ℝ) := hv.1
        have hvu' : (v : ℝ) = (u : ℝ) := congrArg Subtype.val hvu
        nlinarith
    · refine ⟨twoThirds, le_rfl, ?_, ?_⟩
      · change (2 / 3 : ℝ) < 1
        norm_num
      intro u hu huEq
      apply h
      refine ⟨u, ⟨?_, hu.2⟩, huEq⟩
      exact (show (0 : I) < twoThirds by change (0 : ℝ) < 2 / 3; norm_num).trans_le hu.1
  obtain ⟨s, hs, hsThird, hsNo⟩ := hLeft
  obtain ⟨t, htThird, ht, htNo⟩ := hRight
  have hThird : oneThird < twoThirds := by change (1 / 3 : ℝ) < 2 / 3; norm_num
  have hst : s < t := hsThird.trans_lt (hThird.trans_le htThird)
  have hs₁ : s < 1 := hst.trans ht
  have h₀t : 0 < t := hs.trans hst
  exact ⟨s, t, hs, hst, ht,
    injective_torusPathSubarc_left hInj hs hs₁ hsNo,
    injective_torusPathSubarc_of_interior hInj hs hst ht,
    injective_torusPathSubarc_right hInj h₀t ht htNo⟩

/-- Every finite arc-generated measure is an integer rectifiable one-measure. -/
theorem ArcGeneratedMeasure.mem_integerRectifiable {H : Set (Torus basis)}
    {U : VectorMeasure (Torus basis) Plane} (hU : ArcGeneratedMeasure H U) :
    U ∈ torusIntegerRectifiableOneMeasures basis := by
  induction hU with
  | zero => exact (torusIntegerRectifiableOneMeasures basis).zero_mem
  | add _ _ ihU ihV => exact add_mem ihU ihV
  | neg _ ihU => exact neg_mem ihU
  | @arc x a b γ hx K hγ hInj hH =>
      let F := liftTorusPath basis x γ hx
      let P := congrFun (liftTorusPath_lifts basis x γ hx)
      obtain ⟨s, t, hs, hst, ht, hLeft, hMiddle, hRight⟩ :=
        exists_injective_torusPathSubarc_cuts hInj
      let L : EmbeddedTorusArc basis :=
        ⟨γ 0, γ s, torusPathSubarc γ 0 s, F 0, P 0, K,
          lipschitzWith_torusPathSubarc hγ 0 s, hLeft⟩
      let M : EmbeddedTorusArc basis :=
        ⟨γ s, γ t, torusPathSubarc γ s t, F s, P s, K,
          lipschitzWith_torusPathSubarc hγ s t, hMiddle⟩
      let R : EmbeddedTorusArc basis :=
        ⟨γ t, γ 1, torusPathSubarc γ t 1, F t, P t, K,
          lipschitzWith_torusPathSubarc hγ t 1, hRight⟩
      apply torusEmbeddedArcMeasures_le_integerRectifiable
      have hL : torusPathVectorMeasure L.initialLift L.path L.projects ∈
          torusEmbeddedArcMeasures basis := AddSubgroup.subset_closure ⟨L, rfl⟩
      have hM : torusPathVectorMeasure M.initialLift M.path M.projects ∈
          torusEmbeddedArcMeasures basis := AddSubgroup.subset_closure ⟨M, rfl⟩
      have hR : torusPathVectorMeasure R.initialLift R.path R.projects ∈
          torusEmbeddedArcMeasures basis := AddSubgroup.subset_closure ⟨R, rfl⟩
      have hSum : torusPathVectorMeasure x γ hx =
          torusPathVectorMeasure L.initialLift L.path L.projects +
            (torusPathVectorMeasure M.initialLift M.path M.projects +
              torusPathVectorMeasure R.initialLift R.path R.projects) := by
        calc
          torusPathVectorMeasure x γ hx =
              torusPathVectorMeasure (F 0) (torusPathSubarc γ 0 1) (P 0) :=
            (torusPathVectorMeasure_subarc_unitInterval x γ hx).symm
          _ = torusPathVectorMeasure (F 0) (torusPathSubarc γ 0 s) (P 0) +
                torusPathVectorMeasure (F s) (torusPathSubarc γ s 1) (P s) :=
            torusPathVectorMeasure_subarc_add x γ hx hγ 0 s 1
          _ = _ := congrArg
            (torusPathVectorMeasure (F 0) (torusPathSubarc γ 0 s) (P 0) + ·)
            (torusPathVectorMeasure_subarc_add x γ hx hγ s t 1)
      rw [hSum]
      exact add_mem hL (add_mem hM hR)

/-- The manuscript's finite-domination condition for a rectifiable carrier. -/
def RectifiableCarrierInessential (S : Set (Torus basis)) : Prop :=
  ∀ U : VectorMeasure (Torus basis) Plane,
    U ∈ torusIntegerRectifiableOneMeasures basis →
    HasTorusFiniteOrientedBoundary U 0 →
    (∃ n : ℕ, U.variation ≤ (n : ℝ≥0∞) • (μH[1] : Measure (Torus basis)).restrict S) →
    U univ = 0

/-- On a measurable finite-length carrier, measured inessentiality is exactly
vanishing total vector for all concentrated integer rectifiable cycles. -/
theorem measuredArcInessential_iff_totalVector_eq_zero_rectifiableCyclesOn
    {S : Set (Torus basis)} (hS : MeasurableSet S)
    (hSL : (μH[1] : Measure (Torus basis)) S < ∞) :
    MeasuredArcInessential S ↔
      ∀ U : torusRectifiableCyclesOn basis S, U.val univ = 0 := by
  constructor
  · intro hSI U
    exact totalVector_eq_zero_of_rectifiableCycleOn_measuredArcInessential hS hSL hSI U
  · intro hZero U hU hDom hClosed
    exact hZero ⟨U, hU.mem_integerRectifiable, hClosed,
      Measure.absolutelyContinuous_of_le_smul hDom.choose_spec⟩

/-- The measure-based predicate is equivalent to Definition `def:inessential`
of the manuscript in the repository's integer rectifiable current model. -/
theorem measuredArcInessential_iff_rectifiableCarrierInessential
    {S : Set (Torus basis)} (hS : MeasurableSet S)
    (hSL : (μH[1] : Measure (Torus basis)) S < ∞) :
    MeasuredArcInessential S ↔ RectifiableCarrierInessential S := by
  constructor
  · intro hSI U hRect hClosed hDom
    let C : torusRectifiableCyclesOn basis S :=
      ⟨U, hRect, hClosed, Measure.absolutelyContinuous_of_le_smul hDom.choose_spec⟩
    exact totalVector_eq_zero_of_rectifiableCycleOn_measuredArcInessential hS hSL hSI C
  · intro hManuscript U hU hDom hClosed
    exact hManuscript U hU.mem_integerRectifiable hClosed hDom

/-- The domination coefficient may be any finite nonnegative real number. -/
theorem measuredArcInessential_iff_rectifiableCarrierInessential_real
    {S : Set (Torus basis)} (hS : MeasurableSet S)
    (hSL : (μH[1] : Measure (Torus basis)) S < ∞) :
    MeasuredArcInessential S ↔ ∀ U : VectorMeasure (Torus basis) Plane,
      U ∈ torusIntegerRectifiableOneMeasures basis → HasTorusFiniteOrientedBoundary U 0 →
      (∃ N : ℝ, 0 ≤ N ∧ U.variation ≤ ENNReal.ofReal N • (μH[1] : Measure (Torus basis)).restrict S) →
      U univ = 0 := by
  rw [measuredArcInessential_iff_rectifiableCarrierInessential hS hSL]
  constructor
  · rintro h U hU hClosed ⟨N, _, hDom⟩
    obtain ⟨n, hn⟩ := exists_nat_ge N
    have hScale : ENNReal.ofReal N ≤ (n : ℝ≥0∞) := by simpa using ENNReal.ofReal_le_ofReal hn
    apply h U hU hClosed
    refine ⟨n, hDom.trans ?_⟩
    intro T
    simp only [Measure.smul_apply, smul_eq_mul]
    gcongr
  · rintro h U hU hClosed ⟨n, hn⟩
    exact h U hU hClosed ⟨n, Nat.cast_nonneg n, by simpa using hn⟩

end MinMax.FlatTorus
