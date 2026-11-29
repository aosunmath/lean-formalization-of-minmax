import MinMax.FlatTorus.CanonicalLoopFilling
import MinMax.FlatTorus.PlanarAffineBoundary
import MinMax.FlatTorus.PlanarJordanCrossing
import MinMax.FlatTorus.PlanarJordanDensity
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import JordanPick.JordanCurve

/-!
# The signed Jordan region of an embedded planar loop

The Jordan separation theorem supplies the two complementary components.
A transverse crossing at a regular parameter determines the multiplicity
of the canonical filling on the bounded component.
-/

namespace MinMax.FlatTorus

open Bornology Filter Function MeasureTheory Metric Set unitInterval
open scoped ENNReal NNReal

/-- The complement of a closed planar path embedded modulo its endpoints
has a bounded and an unbounded open connected component. -/
theorem exists_jordan_components_of_planar_path {F : ℝ → Plane}
    (hF : ContinuousOn F (Icc 0 1)) (hC : F 0 = F 1) (hInj : InjOn F (Ico 0 1)) :
    ∃ V U : Set Plane, IsOpen V ∧ IsOpen U ∧ IsConnected V ∧ IsConnected U ∧
      IsBounded V ∧ (¬ IsBounded U) ∧ Disjoint V U ∧ V ∪ U = (F '' Icc 0 1)ᶜ := by
  let q : UnitAddCircle → Plane := AddCircle.liftIco 1 0 F
  have hqC : Continuous q := AddCircle.liftIco_zero_continuous hC hF
  have hIco : ((↑) : ℝ → UnitAddCircle) '' Ico 0 1 = univ := by
    simpa only [zero_add] using AddCircle.coe_image_Ico_eq (1 : ℝ) 0
  have hqI : Injective q := by
    intro x y hxy
    obtain ⟨a, ha, rfl⟩ : x ∈ ((↑) : ℝ → UnitAddCircle) '' Ico 0 1 := by
      rw [hIco]; exact mem_univ _
    obtain ⟨b, hb, rfl⟩ : y ∈ ((↑) : ℝ → UnitAddCircle) '' Ico 0 1 := by
      rw [hIco]; exact mem_univ _
    change AddCircle.liftIco (1 : ℝ) 0 F (a : UnitAddCircle) =
      AddCircle.liftIco (1 : ℝ) 0 F (b : UnitAddCircle) at hxy
    rw [AddCircle.liftIco_zero_coe_apply ha, AddCircle.liftIco_zero_coe_apply hb] at hxy
    exact congrArg (fun t : ℝ => (t : UnitAddCircle)) (hInj ha hb hxy)
  have hqRange : range q = F '' Icc 0 1 := by
    ext z
    constructor
    · rintro ⟨x, rfl⟩
      obtain ⟨a, ha, rfl⟩ : x ∈ ((↑) : ℝ → UnitAddCircle) '' Ico 0 1 := by
        rw [hIco]; exact mem_univ _
      exact ⟨a, Ico_subset_Icc_self ha, (AddCircle.liftIco_zero_coe_apply ha).symm⟩
    · rintro ⟨a, ha, rfl⟩
      by_cases he : a = 1
      · subst a
        exact ⟨(0 : ℝ), (AddCircle.liftIco_zero_coe_apply (show (0 : ℝ) ∈ Ico 0 1 by simp)).trans hC⟩
      · exact ⟨a, AddCircle.liftIco_zero_coe_apply ⟨ha.1, lt_of_le_of_ne ha.2 he⟩⟩
  let e := Complex.orthonormalBasisOneI.repr
  let a : sphere (0 : Plane) 1 → Circle := fun x =>
    ⟨e.symm x.val, mem_sphere_zero_iff_norm.mpr
      ((e.symm.norm_map x.val).trans (mem_sphere_zero_iff_norm.mp x.property))⟩
  have haC : Continuous a := (e.symm.continuous.comp continuous_subtype_val).subtype_mk _
  have haI : Injective a := fun _ _ h => Subtype.ext (e.symm.injective (congrArg Subtype.val h))
  have haS : Surjective a := by
    intro z
    exact ⟨⟨e z.val, by simpa only [mem_sphere, dist_zero_right, e.norm_map] using z.norm_coe⟩,
      Subtype.ext (e.symm_apply_apply z.val)⟩
  let η := (AddCircle.homeomorphCircle (show (1 : ℝ) ≠ 0 by norm_num)).symm
  let R := q ∘ η ∘ a
  have hRC : Continuous R := hqC.comp (η.continuous.comp haC)
  have hRI : Injective R := hqI.comp (η.injective.comp haI)
  have hRT : range R = F '' Icc 0 1 := by
    rw [← hqRange, show R = q ∘ (η ∘ a) from rfl, (η.surjective.comp haS).range_comp]
  let T : Set Plane := (range R)ᶜ
  have hT : IsOpen T := (isCompact_range hRC).isClosed.isOpen_compl
  obtain ⟨u, hu, hUB⟩ := JordanCurve.exists_unbounded_component R hRC
  have hBr : JordanCurve.BrouwerFPT := JordanCurve.Brouwer.brouwerFPT
  obtain ⟨v, hv, hVB⟩ := JordanCurve.step_A_exists_bounded hBr hRC hRI
  let V := connectedComponentIn T v
  let U := connectedComponentIn T u
  have hvV : v ∈ V := mem_connectedComponentIn hv
  have huU : u ∈ U := mem_connectedComponentIn hu
  refine ⟨V, U, hT.connectedComponentIn, hT.connectedComponentIn,
    ⟨⟨v, hvV⟩, isPreconnected_connectedComponentIn⟩, ⟨⟨u, huU⟩, isPreconnected_connectedComponentIn⟩,
    hVB, hUB, disjoint_left.mpr ?_, ?_⟩
  · intro x hxV hxU
    have he : U = V := (connectedComponentIn_eq hxU).trans (connectedComponentIn_eq hxV).symm
    apply hUB
    change IsBounded U
    rw [he]
    exact hVB
  · rw [← hRT]
    refine union_subset (connectedComponentIn_subset _ _) (connectedComponentIn_subset _ _) |>.antisymm ?_
    intro x hx
    by_cases hB : IsBounded (connectedComponentIn T x)
    · exact Or.inl ((JordanCurve.step_B_bounded_unique hBr hRC hRI x hx v hv hB hVB) ▸ mem_connectedComponentIn hx)
    · exact Or.inr ((JordanCurve.unbounded_component_unique R hRC hB hUB) ▸ mem_connectedComponentIn hx)

set_option maxHeartbeats 1000000 in
/-- The compactly supported integral filling of a Lipschitz loop embedded
modulo its endpoints is the signed indicator of the bounded component. -/
theorem exists_signed_indicator_of_planarJordan_boundary
    {F v : ℝ → Plane} {K : ℝ≥0} (hF : LipschitzWith K F) (hC : F 0 = F 1)
    (hInj : InjOn F (Ico 0 1))
    (hv : ∀ᵐ t ∂(volume : Measure ℝ), HasDerivAt F (v t) t)
    (hIv : IntervalIntegrable v volume 0 1)
    {u : Plane → ℝ} (hu : Integrable u volume)
    (hInt : ∀ᵐ x ∂(volume : Measure Plane), ∃ k : ℤ, u x = k)
    (center : Plane) (radius : ℝ)
    (hSupp : ∀ᵐ x ∂(volume : Measure Plane), x ∉ closedBall center radius → u x = 0)
    (hBoundary : ∀ ω : Plane → Plane →L[ℝ] ℝ, ContDiff ℝ 1 ω →
      (∫ x, u x * planarExteriorDerivativeCoefficient ω x) = ∫ t in (0 : ℝ)..1, ω (F t) (v t)) :
    ∃ V U : Set Plane, IsOpen V ∧ IsOpen U ∧ IsConnected V ∧ IsConnected U ∧
      IsBounded V ∧ (¬ IsBounded U) ∧ Disjoint V U ∧ V ∪ U = (F '' Icc 0 1)ᶜ ∧
      ∃ k : ℤ, (k = 1 ∨ k = -1) ∧ u =ᵐ[volume] V.indicator (fun _ => (k : ℝ)) := by
  obtain ⟨V, U, hV, hU, hVC, hUC, hVB, hUB, hDisj, hCover⟩ :=
    exists_jordan_components_of_planar_path hF.continuous.continuousOn hC hInj
  obtain ⟨k, hk⟩ := exists_int_planarFilling_eq_indicator_of_two_components hF hV hU hVC hUC
    hUB hDisj hCover hu hInt center radius hSupp hBoundary
  have hLen : eVariationOn F (Icc 0 1) ≠ 0 := by
    intro he
    have hd := eVariationOn.edist_le F (show (0 : ℝ) ∈ Icc 0 1 by norm_num)
      (show (1 / 2 : ℝ) ∈ Icc 0 1 by norm_num)
    rw [he, le_zero_iff, edist_eq_zero] at hd
    exact (by norm_num : (0 : ℝ) ≠ 1 / 2)
      (hInj (by norm_num : (0 : ℝ) ∈ Ico 0 1) (by norm_num : (1 / 2 : ℝ) ∈ Ico 0 1) hd)
  obtain ⟨s, hs, hD, hNZ⟩ := exists_hasDerivAt_ne_zero_of_planarPath_length_pos hF hLen
  obtain ⟨L, hL⟩ := exists_linearIsometryEquiv_map_planarVelocity hNZ
  let b := -L (F s)
  let e := L.toHomeomorph.trans (Homeomorph.addLeft b)
  let H (t : ℝ) := e (F t)
  let w (t : ℝ) := L (v t)
  let δ := LinearMap.det L.toLinearEquiv.toLinearMap
  let d (x : Plane) := δ * u (e.symm x)
  have hmp : MeasurePreserving e.toMeasurableEquiv (volume : Measure Plane) volume := by
    change MeasurePreserving ((fun x => b + x) ∘ L) volume volume
    exact (measurePreserving_add_left volume b).comp L.measurePreserving
  have hLips : LipschitzWith K H := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    change dist (b + L (F x)) (b + L (F y)) ≤ _
    rw [dist_add_left, L.isometry.dist_eq]
    exact hF.dist_le_mul x y
  have hZero : H s = 0 := neg_add_cancel _
  have hAt (t : ℝ) (r : Plane) (ht : HasDerivAt F r t) : HasDerivAt H (L r) t :=
    (((L.toContinuousLinearEquiv.toContinuousLinearMap).hasFDerivAt
      (x := F t)).comp_hasDerivAt t ht).const_add b
  have hDeriv : HasDerivAt H (‖deriv F s‖ • coordinateVector 0) s := hL ▸ hAt s _ hD
  have hw : ∀ᵐ t ∂(volume : Measure ℝ), HasDerivAt H (w t) t := hv.mono fun t ht => hAt t _ ht
  have hIw : IntervalIntegrable w volume 0 1 :=
    ⟨L.toContinuousLinearEquiv.toContinuousLinearMap.integrable_comp hIv.1,
      L.toContinuousLinearEquiv.toContinuousLinearMap.integrable_comp hIv.2⟩
  have hUnique (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : H t = 0 ↔ t = s := by
    refine ⟨fun h => ?_, fun he => he.symm ▸ hZero⟩
    have hEq : F t = F s := e.injective (h.trans hZero.symm)
    have hSI : s ∈ Ico (0 : ℝ) 1 := ⟨hs.1.le, hs.2⟩
    by_cases he : t = 1
    · rw [he, ← hC] at hEq
      exact (hs.1.ne' (hInj (by norm_num : (0 : ℝ) ∈ Ico 0 1) hSI hEq).symm).elim
    · exact hInj ⟨ht.1, ht.2.lt_of_ne he⟩ hSI hEq
  obtain ⟨A, B, ω, hA, hB, hAC, hBC, hAB, hAOff, hBOff, hω, hωC, hωCross, hωS, hIntA, hIntB⟩ :=
    exists_planar_unit_crossing_test hLips hw hIw hs.1 hs.2 (norm_pos_iff.mpr hNZ) hZero hUnique hDeriv
  let V' := e.symm ⁻¹' V
  let U' := e.symm ⁻¹' U
  have hTrace : e.symm ⁻¹' (F '' Icc 0 1) = H '' Icc 0 1 := by
    ext x
    constructor
    · rintro ⟨t, ht, he⟩
      exact ⟨t, ht, (congrArg e he).trans (e.apply_symm_apply x)⟩
    · rintro ⟨t, ht, rfl⟩
      exact ⟨t, ht, (e.symm_apply_apply (F t)).symm⟩
  have hCover' : V' ∪ U' = (H '' Icc 0 1)ᶜ := by
    change e.symm ⁻¹' V ∪ e.symm ⁻¹' U = _
    rw [← preimage_union, hCover, preimage_compl, hTrace]
  have hBd' := planarBoundary_affineIsometry hBoundary L b
  have hSign : δ = 1 ∨ δ = -1 := det_isometry_eq_one_or_neg_one L
  have hkCast : ∃ j : ℤ, (j : ℝ) = δ * (k : ℝ) := by
    rcases hSign with h | h
    · exact ⟨k, by rw [h, one_mul]⟩
    · exact ⟨-k, by rw [h, neg_one_mul, Int.cast_neg]⟩
  obtain ⟨j, hj⟩ := hkCast
  have hd : d =ᵐ[volume] V'.indicator (fun _ => (j : ℝ)) := by
    filter_upwards [hmp.symm.quasiMeasurePreserving.ae hk] with x hx
    change u (e.symm x) = V.indicator (fun _ => (k : ℝ)) (e.symm x) at hx
    change δ * u (e.symm x) = V'.indicator (fun _ => (j : ℝ)) x
    rw [hx]
    by_cases h : e.symm x ∈ V
    · have hv' : x ∈ V' := h
      rw [indicator_of_mem h, indicator_of_mem hv']
      exact hj.symm
    · have hv' : x ∉ V' := h
      rw [indicator_of_notMem h, indicator_of_notMem hv', mul_zero]
  have hjSign := planarFilling_multiplicity_eq_one_or_neg_one_of_crossing
    (hV.preimage e.symm.continuous) (hU.preimage e.symm.continuous)
    (hDisj.preimage e.symm) hCover' hA hB hAB hAC.isPreconnected hBC.isPreconnected
    hAOff hBOff j hd hBd' ω hω hωC hωCross hωS hIntA hIntB
  have hkSign : k = 1 ∨ k = -1 := by
    rcases hSign with h | h <;> rw [h] at hj <;> rcases hjSign with rfl | rfl
    · left
      simp only [one_mul, Int.cast_one] at hj
      exact_mod_cast hj.symm
    · right
      simp only [one_mul, Int.cast_neg, Int.cast_one] at hj
      exact_mod_cast hj.symm
    · right
      have he : (k : ℝ) = -1 := by norm_num at hj; linarith
      exact_mod_cast he
    · left
      have he : (k : ℝ) = 1 := by norm_num at hj; linarith
      exact_mod_cast he
  exact ⟨V, U, hV, hU, hVC, hUC, hVB, hUB, hDisj, hCover, k, hkSign, hk⟩

/-- The canonical integral filling of a closed Lipschitz planar path
embedded modulo its endpoints is its signed bounded Jordan region. -/
theorem closedPlanePathFilling_eq_signed_jordanIndicator
    {F : C(I, Plane)} {K : ℝ≥0} (hF : LipschitzWith K F) (hC : F 0 = F 1)
    (hInj : InjOn F {t : I | t.val < 1}) :
    ∃ V U : Set Plane, IsOpen V ∧ IsOpen U ∧ IsConnected V ∧ IsConnected U ∧
      IsBounded V ∧ (¬ IsBounded U) ∧ Disjoint V U ∧ V ∪ U = (range F)ᶜ ∧
      ∃ k : ℤ, (k = 1 ∨ k = -1) ∧
        (⇑(closedPlanePathFilling hF hC) : Plane → ℝ) =ᵐ[volume] V.indicator (fun _ => (k : ℝ)) := by
  let G := pathExtension F
  have hG : LipschitzWith K G := lipschitzWith_pathExtension hF
  have hGC : G 0 = G 1 := (pathExtension_zero F).trans (hC.trans (pathExtension_one F).symm)
  have hGI : InjOn G (Ico 0 1) := by
    intro s hs t ht he
    have hs' : s ∈ Icc 0 1 := Ico_subset_Icc_self hs
    have ht' : t ∈ Icc 0 1 := Ico_subset_Icc_self ht
    let a : I := ⟨s, hs'⟩
    let b : I := ⟨t, ht'⟩
    have hEq : F a = F b := by
      change F (projIcc 0 1 zero_le_one s) = F (projIcc 0 1 zero_le_one t) at he
      rwa [projIcc_of_mem zero_le_one hs', projIcc_of_mem zero_le_one ht'] at he
    exact congrArg Subtype.val (hInj hs.2 ht.2 hEq)
  have hRange : G '' Icc 0 1 = range F := by
    ext p
    constructor
    · rintro ⟨t, ht, rfl⟩
      exact ⟨projIcc 0 1 zero_le_one t, rfl⟩
    · rintro ⟨t, rfl⟩
      refine ⟨t.val, t.property, ?_⟩
      change F (projIcc 0 1 zero_le_one t.val) = F t
      rw [projIcc_of_mem zero_le_one t.property]
  let w := closedPlanePathFilling hF hC
  have hw : Integrable w (volume : Measure Plane) := L1.integrable_coeFn w
  obtain ⟨hInt, _, hBd⟩ := closedPlanePathFilling_spec hF hC
  have hBd' (ω : Plane → Plane →L[ℝ] ℝ) (hω : ContDiff ℝ 1 ω) :
      (∫ x, w x * planarExteriorDerivativeCoefficient ω x) =
        ∫ t in (0 : ℝ)..1, ω (G t) (planePathVelocity F t) := by
    rw [hBd ω hω, planePathOneFormEval, ← intervalIntegral.integral_of_le zero_le_one]
    rfl
  rw [← hRange]
  exact exists_signed_indicator_of_planarJordan_boundary hG hGC hGI (ae_hasDerivAt_planePathVelocity hF)
    ⟨integrable_planePathVelocity hF, by simp⟩ hw hInt (F 0) (eVariationOn F univ).toReal
    (closedPlanePathFilling_eq_zero_outside hF hC) hBd'

end MinMax.FlatTorus
