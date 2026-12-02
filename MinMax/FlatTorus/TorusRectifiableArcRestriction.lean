import MinMax.FlatTorus.TorusArcSubdivision
import MinMax.FlatTorus.TorusAmbientArcMass

/-! # Restricting an embedded torus arc to a parameter interval -/

namespace MinMax.FlatTorus

open Function MeasureTheory Set unitInterval

variable {basis : LatticeBasis}

local instance : NullSingletonClass (μH[1] : Measure (Torus basis)) :=
  Measure.nullSingletonClass_hausdorff _ (by norm_num)

theorem range_arcIntervalParameter {s t : I} (h : s ≤ t) :
    range (arcIntervalParameter s t) = Icc s t := by
  ext u
  constructor
  · rintro ⟨v, rfl⟩
    exact ⟨Icc.le_convexComb h v, Icc.convexComb_le h v⟩
  · intro hu
    obtain ⟨v, hv⟩ : ∃ v : I, u = Icc.convexComb s t v := ⟨_, Icc.eq_convexComb hu.1 hu.2⟩
    exact ⟨v, hv.symm⟩

theorem range_torusPathSubarc {a b : Torus basis} (γ : Path a b) {s t : I} (hst : s ≤ t) :
    range (torusPathSubarc γ s t) = γ '' Icc s t := by
  change range ((γ : I → Torus basis) ∘ arcIntervalParameter s t) = _
  rw [range_comp, range_arcIntervalParameter hst]

private theorem torusPathVectorMeasure_subarc_self (x : Plane) {a b : Torus basis}
    (γ : Path a b) (hx : (x : Torus basis) = a) {K : NNReal} (hγ : LipschitzWith K γ) (s : I) :
    let F := liftTorusPath basis x γ hx
    torusPathVectorMeasure (F s) (torusPathSubarc γ s s)
      (congrFun (liftTorusPath_lifts basis x γ hx) s) = 0 := by
  intro F
  have h := torusPathVectorMeasure_subarc_add x γ hx hγ s s s
  exact (add_left_cancel (h.symm.trans (add_zero _).symm))

private theorem variation_torusPathVectorMeasure_subarc
    (x : Plane) {a b : Torus basis} (γ : Path a b) (hx : (x : Torus basis) = a)
    {K : NNReal} (hγ : LipschitzWith K γ) (hInj : InjOn γ (Ioo (0 : I) 1)) {s t : I} (hst : s ≤ t) :
    let F := liftTorusPath basis x γ hx
    (torusPathVectorMeasure (F s) (torusPathSubarc γ s t)
      (congrFun (liftTorusPath_lifts basis x γ hx) s)).variation =
        (μH[1] : Measure (Torus basis)).restrict (γ '' Icc s t) := by
  intro F
  rcases hst.eq_or_lt with he | h
  · subst t
    rw [torusPathVectorMeasure_subarc_self x γ hx hγ, VectorMeasure.variation_zero]
    exact (Measure.restrict_eq_zero.mpr (by rw [Icc_self, image_singleton]; exact measure_singleton _)).symm
  · rw [variation_torusPathVectorMeasure_eq_hausdorffMeasure _ _ _
      (lipschitzWith_torusPathSubarc hγ s t) (injOn_torusPathSubarc hInj h), range_torusPathSubarc γ hst]

private theorem vectorMeasure_restrict_eq_zero_of_hausdorff_overlap
    {V : VectorMeasure (Torus basis) Plane} {S T : Set (Torus basis)}
    (hS : MeasurableSet S) (hV : V.variation = (μH[1] : Measure (Torus basis)).restrict T)
    (hNull : (μH[1] : Measure (Torus basis)) (S ∩ T) = 0) :
    V.restrict S = 0 := by
  apply VectorMeasure.variation_eq_zero.mp
  rw [VectorMeasure.variation_restrict hS, hV, Measure.restrict_restrict hS]
  exact Measure.restrict_eq_zero.mpr hNull

/-- Restricting the vector measure of an embedded Lipschitz arc to a
closed subarc gives exactly the vector measure of that subarc. -/
theorem restrict_torusPathVectorMeasure_image_Icc
    (x : Plane) {a b : Torus basis} (γ : Path a b) (hx : (x : Torus basis) = a)
    {K : NNReal} (hγ : LipschitzWith K γ) (hInj : Injective γ) (s t : I) (hst : s ≤ t) :
    let F := liftTorusPath basis x γ hx
    (torusPathVectorMeasure x γ hx).restrict (γ '' Icc s t) =
      torusPathVectorMeasure (F s) (torusPathSubarc γ s t)
        (congrFun (liftTorusPath_lifts basis x γ hx) s) := by
  intro F
  let H := congrFun (liftTorusPath_lifts basis x γ hx)
  let V (u v : I) := torusPathVectorMeasure (F u) (torusPathSubarc γ u v) (H u)
  let S : Set (Torus basis) := γ '' Icc s t
  have hS : MeasurableSet S := (isCompact_Icc.image γ.continuous).isClosed.measurableSet
  have hV (u v : I) (huv : u ≤ v) : (V u v).variation = (μH[1] : Measure (Torus basis)).restrict (γ '' Icc u v) :=
    variation_torusPathVectorMeasure_subarc x γ hx hγ hInj.injOn huv
  have hAll : torusPathVectorMeasure x γ hx = V 0 s + (V s t + V t 1) := by
    rw [← torusPathVectorMeasure_subarc_unitInterval x γ hx]
    calc
      _ = V 0 s + V s 1 := torusPathVectorMeasure_subarc_add x γ hx hγ 0 s 1
      _ = _ := congrArg (V 0 s + ·) (torusPathVectorMeasure_subarc_add x γ hx hγ s t 1)
  have hL : S ∩ (γ '' Icc (0 : I) s) ⊆ {γ s} := by
    rintro _ ⟨⟨u, hu, rfl⟩, ⟨v, hv, he⟩⟩
    obtain rfl := hInj he
    exact mem_singleton_iff.mpr (congrArg γ (hu.1.antisymm hv.2)).symm
  have hR : S ∩ (γ '' Icc t 1) ⊆ {γ t} := by
    rintro _ ⟨⟨u, hu, rfl⟩, ⟨v, hv, he⟩⟩
    obtain rfl := hInj he
    exact mem_singleton_iff.mpr (congrArg γ (hu.2.antisymm hv.1))
  have hLeft : (V 0 s).restrict S = 0 :=
    vectorMeasure_restrict_eq_zero_of_hausdorff_overlap hS (hV 0 s bot_le)
      (measure_mono_null hL (measure_singleton _))
  have hRight : (V t 1).restrict S = 0 :=
    vectorMeasure_restrict_eq_zero_of_hausdorff_overlap hS (hV t 1 le_top)
      (measure_mono_null hR (measure_singleton _))
  have hMiddleOff : (V s t).restrict Sᶜ = 0 :=
    vectorMeasure_restrict_eq_zero_of_hausdorff_overlap hS.compl (hV s t hst)
      (by change (μH[1] : Measure (Torus basis)) (Sᶜ ∩ S) = 0; rw [compl_inter_self, measure_empty])
  have hMiddle := (V s t).restrict_add_restrict_compl hS
  rw [hMiddleOff, add_zero] at hMiddle
  change (torusPathVectorMeasure x γ hx).restrict S = V s t
  rw [hAll, VectorMeasure.restrict_add, VectorMeasure.restrict_add, hLeft, hRight, hMiddle, add_zero, zero_add]

/-- A nondegenerate interval restriction lies in the arc-generated chain
group and its completed mass is bounded by the length of that restriction. -/
theorem exists_torusArcGenerated_restrict_image_Icc
    (x : Plane) {a b : Torus basis} (γ : Path a b) (hx : (x : Torus basis) = a)
    {K : NNReal} (hγ : LipschitzWith K γ) (hInj : Injective γ) {s t : I} (hst : s < t) :
    ∃ W : torusArcGeneratedOneChains basis,
      W.val = (torusPathVectorMeasure x γ hx).restrict (γ '' Icc s t) ∧
      HasTorusAmbientMassBound (torusArcGeneratedInAmbientCompletion basis W)
        ((torusPathVectorMeasure x γ hx).variation.real (γ '' Icc s t)) := by
  let F := liftTorusPath basis x γ hx
  let H := congrFun (liftTorusPath_lifts basis x γ hx)
  let Γ := torusPathSubarc γ s t
  let S : Set (Torus basis) := γ '' Icc s t
  have hLip := lipschitzWith_torusPathSubarc hγ s t
  have hSimple := injOn_torusPathSubarc hInj.injOn hst
  let W : torusArcGeneratedOneChains basis :=
    ⟨_, .arc (F s) (H s) hLip hSimple (subset_univ _)⟩
  have hW : W.val = (torusPathVectorMeasure x γ hx).restrict S :=
    (restrict_torusPathVectorMeasure_image_Icc x γ hx hγ hInj s t hst.le).symm
  refine ⟨W, hW, ?_⟩
  have hLength : W.val.variation univ = eVariationOn Γ univ :=
    variation_torusPathVectorMeasure_univ_eq_length_of_injOn (F s) Γ (H s) hLip hSimple
  have hSm : MeasurableSet S := (isCompact_Icc.image γ.continuous).isClosed.measurableSet
  have hMassEq : (torusPathVectorMeasure x γ hx).variation.real S = (eVariationOn Γ univ).toReal := by
    rw [measureReal_def, ← Measure.restrict_apply_univ, ← VectorMeasure.variation_restrict hSm, ← hW, hLength]
  rw [hMassEq]
  exact hasTorusAmbientMassBound_torusArcGeneratedInAmbientCompletion_arc (F s) Γ (H s) hLip W.property

end MinMax.FlatTorus
