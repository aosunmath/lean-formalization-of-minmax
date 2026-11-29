import MinMax.FlatTorus.PlaneGraphOverlap
import MinMax.FlatTorus.PlanePathGraphCarriers
import MinMax.FlatTorus.TorusPathSheet

/-!
# Eliminating loop overlap on a torus covering sheet

The projection identities carry the common direction of the torus
currents to their local planar representatives. The graph flux bound
then forces the overlap to have length zero.
-/

namespace MinMax.FlatTorus

open Function MeasureTheory Set Topology unitInterval
open scoped ENNReal NNReal

variable {basis : LatticeBasis}

private theorem restrict_withDensityVec {μ : Measure Plane} {v : Plane → Plane} (hv : Integrable v μ)
    {S : Set Plane} (hS : MeasurableSet S) :
    (μ.withDensityᵥ v).restrict S = (μ.restrict S).withDensityᵥ v := by
  apply VectorMeasure.ext
  intro B hB
  rw [VectorMeasure.restrict_apply _ hS hB, withDensityᵥ_apply hv (hB.inter hS),
    withDensityᵥ_apply hv.integrableOn hB, Measure.restrict_restrict hB]

set_option maxHeartbeats 1700000 in
/-- Two aligned simple torus paths have length-null overlap on any common
Lipschitz graph in a covering sheet with an exact planar boundary lift. -/
theorem hausdorffMeasure_eq_zero_of_torus_path_overlap_on_sheet_graph
    (w : Lp ℝ 1 (volume : Measure Plane)) (W : VectorMeasure Plane Plane)
    [IsFiniteMeasure W.variation] (hW : HasPlanarDensityBoundary w W)
    (f : Plane → ℝ) (hf : Measurable f) (hLo : ∀ p, 0 ≤ f p) (hHi : ∀ p, f p ≤ 1)
    (hw : w =ᵐ[volume] f)
    (U : VectorMeasure (Torus basis) Plane) [IsFiniteMeasure U.variation]
    (O : Set Plane) (hO : MeasurableSet O)
    (hInj : InjOn (fun p : Plane => (p : Torus basis)) O)
    (hEq : U.restrict ((fun p : Plane => (p : Torus basis)) '' O) =
      (W.restrict O).map (fun p : Plane => (p : Torus basis)))
    {a₁ b₁ a₂ b₂ : Torus basis} (γ₁ : Path a₁ b₁) (γ₂ : Path a₂ b₂)
    (x₁ x₂ : Plane) (hx₁ : (x₁ : Torus basis) = a₁) (hx₂ : (x₂ : Torus basis) = a₂)
    {K₁ K₂ : ℝ≥0} (hγ₁ : LipschitzWith K₁ γ₁) (hγ₂ : LipschitzWith K₂ γ₂)
    (hSimple₁ : InjOn γ₁ {t : I | 0 < t.val ∧ t.val < 1})
    (hSimple₂ : InjOn γ₂ {t : I | 0 < t.val ∧ t.val < 1})
    (hLe : (torusPathVectorMeasure x₁ γ₁ hx₁).variation +
      (torusPathVectorMeasure x₂ γ₂ hx₂).variation ≤ U.variation)
    (v : Torus basis → Plane) (hv : Measurable v) (hvUnit : ∀ p, ‖v p‖ ≤ 1)
    (hPol : U.variation.withDensityᵥ v = U)
    (hPol₁ : (torusPathVectorMeasure x₁ γ₁ hx₁).variation.withDensityᵥ v = torusPathVectorMeasure x₁ γ₁ hx₁)
    (hPol₂ : (torusPathVectorMeasure x₂ γ₂ hx₂).variation.withDensityᵥ v = torusPathVectorMeasure x₂ γ₂ hx₂)
    (i : Fin 2) (g : ℝ → ℝ) {L : ℝ≥0} (hg : LipschitzWith L g)
    (A : Set Plane) (hA : MeasurableSet A) (hAO : A ⊆ O)
    (hGraph : ∀ p ∈ A, p (1 - i) = g (p i))
    (hA₁ : A ⊆ pathExtension (liftTorusPath basis x₁ γ₁ hx₁) '' Ioo (0 : ℝ) 1)
    (hA₂ : A ⊆ pathExtension (liftTorusPath basis x₂ γ₂ hx₂) '' Ioo (0 : ℝ) 1) :
    (μH[1] : Measure Plane) A = 0 := by
  let π (p : Plane) := (p : Torus basis)
  let F₁ := liftTorusPath basis x₁ γ₁ hx₁
  let F₂ := liftTorusPath basis x₂ γ₂ hx₂
  let U₁ := torusPathVectorMeasure x₁ γ₁ hx₁
  let U₂ := torusPathVectorMeasure x₂ γ₂ hx₂
  let W₁ := planePathVectorMeasure F₁
  let W₂ := planePathVectorMeasure F₂
  let η₁ := W₁.variation.restrict A
  let η₂ := W₂.variation.restrict A
  let G (p : Plane) := v (π p)
  have hV : Integrable v U.variation := Integrable.of_bound hv.aestronglyMeasurable 1
    (Filter.Eventually.of_forall hvUnit)
  have hG : Integrable G W.variation := Integrable.of_bound
    (hv.comp QuotientAddGroup.continuous_mk.measurable).aestronglyMeasurable 1
    (Filter.Eventually.of_forall fun p => hvUnit (π p))
  have hEq₁ : U₁.restrict (π '' A) = (W₁.restrict A).map π :=
    torusPathVectorMeasure_restrict_image_eq_projected_lift_restrict x₁ γ₁ hx₁ hγ₁ hSimple₁ A hA hA₁
  have hEq₂ : U₂.restrict (π '' A) = (W₂.restrict A).map π :=
    torusPathVectorMeasure_restrict_image_eq_projected_lift_restrict x₂ γ₂ hx₂ hγ₂ hSimple₂ A hA hA₂
  have hη : η₁ + η₂ ≤ W.variation := by
    apply Measure.le_iff.mpr
    intro B hB
    let S := B ∩ A
    have hS : MeasurableSet S := hB.inter hA
    have hSub : S ⊆ A := inter_subset_right
    have hV₁ := variation_apply_image_of_local_boundary_projection W₁ U₁ A hA (hInj.mono hAO) hEq₁ S hS hSub
    have hV₂ := variation_apply_image_of_local_boundary_projection W₂ U₂ A hA (hInj.mono hAO) hEq₂ S hS hSub
    have hU := variation_apply_image_of_local_boundary_projection W U O hO hInj hEq S hS (hSub.trans hAO)
    change (W₁.variation.restrict A + W₂.variation.restrict A) B ≤ W.variation B
    rw [Measure.add_apply, Measure.restrict_apply hB, Measure.restrict_apply hB, ← hV₁, ← hV₂]
    exact ((hLe (π '' S)).trans_eq hU).trans (measure_mono inter_subset_left)
  have hWG := withDensity_restrict_eq_of_local_boundary_projection W U O hO hInj hEq v hv hV hPol
  change (W.variation.restrict O).withDensityᵥ G = W.restrict O at hWG
  rw [← restrict_withDensityVec hG hO] at hWG
  have hG_A : (W.variation.withDensityᵥ G).restrict A = W.restrict A := by
    have h := congrArg (fun V : VectorMeasure Plane Plane => V.restrict A) hWG
    simpa only [VectorMeasure.restrict_restrict _ hA hO, inter_eq_self_of_subset_left hAO] using h
  have hW₁ := withDensity_restrict_eq_of_local_boundary_projection W₁ U₁ A hA (hInj.mono hAO) hEq₁
    v hv (hV.mono_measure ((Measure.le_add_right le_rfl).trans hLe)) hPol₁
  have hW₂ := withDensity_restrict_eq_of_local_boundary_projection W₂ U₂ A hA (hInj.mono hAO) hEq₂
    v hv (hV.mono_measure ((Measure.le_add_left le_rfl).trans hLe)) hPol₂
  have h₁ : (η₁.withDensityᵥ G).restrict A = W₁.restrict A := by
    change η₁.withDensityᵥ G = W₁.restrict A at hW₁
    rw [hW₁, VectorMeasure.restrict_restrict _ hA hA, inter_self]
  have h₂ : (η₂.withDensityᵥ G).restrict A = W₂.restrict A := by
    change η₂.withDensityᵥ G = W₂.restrict A at hW₂
    rw [hW₂, VectorMeasure.restrict_restrict _ hA hA, inter_self]
  exact hausdorffMeasure_eq_zero_of_aligned_path_overlap_on_graph w W hW f hf hLo hHi hw F₁ F₂
    (lipschitzWith_liftTorusPath basis x₁ γ₁ hx₁ hγ₁)
    (lipschitzWith_liftTorusPath basis x₂ γ₂ hx₂ hγ₂)
    (injOn_pathExtension_liftTorusPath x₁ γ₁ hx₁ hSimple₁)
    (injOn_pathExtension_liftTorusPath x₂ γ₂ hx₂ hSimple₂)
    η₁ η₂ hη G hG i g hg A hA hG_A h₁ h₂ hGraph hA₁ hA₂

set_option maxHeartbeats 1750000 in
/-- Two aligned simple torus paths have length-null overlap on a covering
sheet with an exact planar boundary lift. -/
theorem hausdorffMeasure_eq_zero_of_torus_path_overlap_on_sheet
    (w : Lp ℝ 1 (volume : Measure Plane)) (W : VectorMeasure Plane Plane)
    [IsFiniteMeasure W.variation] (hW : HasPlanarDensityBoundary w W)
    (f : Plane → ℝ) (hf : Measurable f) (hLo : ∀ p, 0 ≤ f p) (hHi : ∀ p, f p ≤ 1)
    (hw : w =ᵐ[volume] f)
    (U : VectorMeasure (Torus basis) Plane) [IsFiniteMeasure U.variation]
    (O : Set Plane) (hO : MeasurableSet O)
    (hInj : InjOn (fun p : Plane => (p : Torus basis)) O)
    (hEq : U.restrict ((fun p : Plane => (p : Torus basis)) '' O) =
      (W.restrict O).map (fun p : Plane => (p : Torus basis)))
    {a₁ b₁ a₂ b₂ : Torus basis} (γ₁ : Path a₁ b₁) (γ₂ : Path a₂ b₂)
    (x₁ x₂ : Plane) (hx₁ : (x₁ : Torus basis) = a₁) (hx₂ : (x₂ : Torus basis) = a₂)
    {K₁ K₂ : ℝ≥0} (hγ₁ : LipschitzWith K₁ γ₁) (hγ₂ : LipschitzWith K₂ γ₂)
    (hSimple₁ : InjOn γ₁ {t : I | 0 < t.val ∧ t.val < 1})
    (hSimple₂ : InjOn γ₂ {t : I | 0 < t.val ∧ t.val < 1})
    (hLe : (torusPathVectorMeasure x₁ γ₁ hx₁).variation +
      (torusPathVectorMeasure x₂ γ₂ hx₂).variation ≤ U.variation)
    (v : Torus basis → Plane) (hv : Measurable v) (hvUnit : ∀ p, ‖v p‖ ≤ 1)
    (hPol : U.variation.withDensityᵥ v = U)
    (hPol₁ : (torusPathVectorMeasure x₁ γ₁ hx₁).variation.withDensityᵥ v = torusPathVectorMeasure x₁ γ₁ hx₁)
    (hPol₂ : (torusPathVectorMeasure x₂ γ₂ hx₂).variation.withDensityᵥ v = torusPathVectorMeasure x₂ γ₂ hx₂)
    (A : Set Plane) (hA : MeasurableSet A) (hAO : A ⊆ O)
    (hA₁ : A ⊆ pathExtension (liftTorusPath basis x₁ γ₁ hx₁) '' Ioo (0 : ℝ) 1)
    (hA₂ : A ⊆ pathExtension (liftTorusPath basis x₂ γ₂ hx₂) '' Ioo (0 : ℝ) 1) :
    (μH[1] : Measure Plane) A = 0 := by
  let μ : Measure Plane := μH[1]
  let F := liftTorusPath basis x₁ γ₁ hx₁
  have hF : LipschitzWith K₁ F := lipschitzWith_liftTorusPath basis x₁ γ₁ hx₁ hγ₁
  have hFs : InjOn F {t : I | 0 < t.val ∧ t.val < 1} := by
    intro a ha b hb h
    have hEq := congrArg (fun p : Plane => (p : Torus basis)) h
    change (liftTorusPath basis x₁ γ₁ hx₁ a : Torus basis) =
      (liftTorusPath basis x₁ γ₁ hx₁ b : Torus basis) at hEq
    rw [congrFun (liftTorusPath_lifts basis x₁ γ₁ hx₁) a,
      congrFun (liftTorusPath_lifts basis x₁ γ₁ hx₁) b] at hEq
    exact hSimple₁ ha hb hEq
  obtain ⟨gx, gy, hgx, hgy, hNull⟩ := exists_lipschitz_graphs_carrying_planePathVectorMeasure F hF
  let J := ℕ × ℚ × ℚ
  let X (j : J) := {p : Plane | p 1 = gx j (p 0)}
  let Y (j : J) := {p : Plane | p 0 = gy j (p 1)}
  let G := (⋃ j, X j) ∪ (⋃ j, Y j)
  let ℓ (i : Fin 2) : Plane →L[ℝ] ℝ := PiLp.proj 2 (fun _ : Fin 2 => ℝ) i
  have hMX (j : J) : MeasurableSet (X j) := by
    obtain ⟨_, h⟩ := hgx j
    exact (isClosed_eq (ℓ 1).continuous (h.continuous.comp (ℓ 0).continuous)).measurableSet
  have hMY (j : J) : MeasurableSet (Y j) := by
    obtain ⟨_, h⟩ := hgy j
    exact (isClosed_eq (ℓ 0).continuous (h.continuous.comp (ℓ 1).continuous)).measurableSet
  have hGm : MeasurableSet G := (MeasurableSet.iUnion hMX).union (MeasurableSet.iUnion hMY)
  have hGX (j : J) : μ (A ∩ X j) = 0 := by
    obtain ⟨_, h⟩ := hgx j
    apply hausdorffMeasure_eq_zero_of_torus_path_overlap_on_sheet_graph w W hW f hf hLo hHi hw
      U O hO hInj hEq γ₁ γ₂ x₁ x₂ hx₁ hx₂ hγ₁ hγ₂ hSimple₁ hSimple₂ hLe v hv hvUnit
      hPol hPol₁ hPol₂ 0 (gx j) h _ (hA.inter (hMX j))
      (inter_subset_left.trans hAO) ?_ (inter_subset_left.trans hA₁) (inter_subset_left.trans hA₂)
    intro p hp
    exact hp.2
  have hGY (j : J) : μ (A ∩ Y j) = 0 := by
    obtain ⟨_, h⟩ := hgy j
    apply hausdorffMeasure_eq_zero_of_torus_path_overlap_on_sheet_graph w W hW f hf hLo hHi hw
      U O hO hInj hEq γ₁ γ₂ x₁ x₂ hx₁ hx₂ hγ₁ hγ₂ hSimple₁ hSimple₂ hLe v hv hvUnit
      hPol hPol₁ hPol₂ 1 (gy j) h _ (hA.inter (hMY j))
      (inter_subset_left.trans hAO) ?_ (inter_subset_left.trans hA₁) (inter_subset_left.trans hA₂)
    intro p hp
    exact hp.2
  have hMain : μ (A ∩ G) = 0 := by
    change μ (A ∩ ((⋃ j, X j) ∪ (⋃ j, Y j))) = 0
    rw [inter_union_distrib_left, inter_iUnion, inter_iUnion]
    exact measure_union_null (measure_iUnion_null hGX) (measure_iUnion_null hGY)
  have hOther : μ (A \ G) = 0 := by
    have hWide : A ⊆ range F := fun p hp => by
      obtain ⟨t, _, rfl⟩ := hA₁ hp
      exact ⟨projIcc 0 1 zero_le_one t, rfl⟩
    change (planePathVectorMeasure F).variation Gᶜ = 0 at hNull
    rw [variation_planePathVectorMeasure_eq_hausdorffMeasure hF hFs, Measure.restrict_apply hGm.compl] at hNull
    have hSub : A \ G ⊆ Gᶜ ∩ range F := fun p hp => ⟨hp.2, hWide hp.1⟩
    exact measure_mono_null hSub hNull
  change μ A = 0
  rw [← inter_union_sdiff A G]
  exact measure_union_null hMain hOther

end MinMax.FlatTorus
