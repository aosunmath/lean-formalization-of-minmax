import MinMax.FlatTorus.RegularFourierBoundary
import MinMax.FlatTorus.TorusSimpleLoopDecomposition

/-!
# Simple-loop representation of a regular Fourier boundary

The orbit is parametrized in the boundary direction on the unit interval.
Its vector measure is the boundary tangent times Hausdorff length on
its carrier. The disjoint finite orbit carriers give exact additivity.
-/

namespace MinMax.FlatTorus

open Filter Function MeasureTheory Set
open scoped ENNReal NNReal Topology unitInterval

variable {basis : LatticeBasis} {P : LatticePolygon basis}

private theorem projectedPlanePathMeasure_eq_map_velocity
    {G : ℝ → Plane} {v : ℝ → Plane} (hG : Continuous G) {K : ℝ≥0}
    (hLip : LipschitzWith K G)
    (hv : ∀ t ∈ Ioo (0 : ℝ) 1, HasDerivAt G (v t) t) :
    projectedPlanePathMeasure (basis := basis) (⟨fun t : I => G t, hG.comp continuous_subtype_val⟩ : C(I, Plane)) =
      (((volume : Measure ℝ).restrict (Icc 0 1)).withDensityᵥ v).map (fun t => (G t : Torus basis)) := by
  let F : C(I, Plane) := ⟨fun t : I => G t, hG.comp continuous_subtype_val⟩
  have hF : LipschitzWith K F := fun t u => hLip t.val u.val
  let μ : Measure ℝ := volume.restrict (Ioo (0 : ℝ) 1)
  have hμ : (volume : Measure ℝ).restrict (Ioc (0 : ℝ) 1) = μ := restrict_Ioo_eq_restrict_Ioc.symm
  have hμ' : (volume : Measure ℝ).restrict (Icc (0 : ℝ) 1) = μ :=
    (Measure.restrict_congr_set Ioo_ae_eq_Icc).symm
  have hSame (t : ℝ) (ht : t ∈ Ioo (0 : ℝ) 1) : pathExtension F t = G t := by
    change G (projIcc 0 1 zero_le_one t) = G t
    rw [projIcc_of_mem zero_le_one (Ioo_subset_Icc_self ht)]
  have hMem : ∀ᵐ t ∂μ, t ∈ Ioo (0 : ℝ) 1 := ae_restrict_mem measurableSet_Ioo
  have hVel : planePathVelocity F =ᵐ[μ] v := by
    filter_upwards [ae_mono Measure.restrict_le_self (ae_hasDerivAt_planePathVelocity hF), hMem] with t hd ht
    apply hd.unique ((hv t ht).congr_of_eventuallyEq ?_)
    exact Filter.mem_of_superset (isOpen_Ioo.mem_nhds ht) (fun s hs => hSame s hs)
  have hRaw : Integrable (planePathVelocity F) ((volume : Measure ℝ).restrict (Ioc (0 : ℝ) 1)) :=
    integrable_planePathVelocity hF
  have hV : Integrable v μ := (hμ ▸ hRaw).congr hVel
  let π : Plane → Torus basis := (lattice basis).toAddSubgroup.normedMk
  have hπ : Measurable π := (lattice basis).toAddSubgroup.normedMk.continuous.measurable
  have hExt : Measurable (pathExtension F) := (lipschitzWith_pathExtension hF).continuous.measurable
  have hq : Measurable (π ∘ G) := hπ.comp hG.measurable
  change ((((volume : Measure ℝ).restrict (Ioc (0 : ℝ) 1)).withDensityᵥ (planePathVelocity F)).map
      (pathExtension F)).map π =
    (((volume : Measure ℝ).restrict (Icc (0 : ℝ) 1)).withDensityᵥ v).map (π ∘ G)
  rw [hμ, hμ', WithDensityᵥEq.congr_ae hVel]
  apply VectorMeasure.ext
  intro A hA
  rw [VectorMeasure.map_apply _ hπ hA, VectorMeasure.map_apply _ hExt (hπ hA),
    VectorMeasure.map_apply _ hq hA, withDensityᵥ_apply hV (hExt (hπ hA)), withDensityᵥ_apply hV (hq hA),
    ← integral_indicator (hExt (hπ hA)), ← integral_indicator (hq hA)]
  apply integral_congr_ae
  filter_upwards [hMem] with t ht
  by_cases h : π (G t) ∈ A
  · have h' : t ∈ pathExtension F ⁻¹' (π ⁻¹' A) := by simpa only [mem_preimage, hSame t ht] using h
    rw [indicator_of_mem h', indicator_of_mem (show t ∈ (π ∘ G) ⁻¹' A from h)]
  · have h' : t ∉ pathExtension F ⁻¹' (π ⁻¹' A) := by simpa only [mem_preimage, hSame t ht] using h
    rw [indicator_of_notMem h', indicator_of_notMem (show t ∉ (π ∘ G) ⁻¹' A from h)]

set_option maxHeartbeats 700000 in
/-- A lifted path with constant positive speed realizes the prescribed
unit tangent times Hausdorff length when its projection is a simple loop. -/
theorem exists_oriented_loop_of_constSpeedLift {G : ℝ → Plane} {T : Torus basis → Plane} {B : ℝ}
    {S : Set (Torus basis)} (hB : 0 < B) (hT : Continuous T) (hBound : ∀ q, ‖T q‖ ≤ 1)
    (hUnit : ∀ t : ℝ, ‖T (G t : Torus basis)‖ = 1)
    (hDeriv : ∀ t : ℝ, HasDerivAt G (B • T (G t : Torus basis)) t)
    (hEnd : (G 1 : Torus basis) = (G 0 : Torus basis))
    (hJ : InjOn (fun t : ℝ => (G t : Torus basis)) (Ioo 0 1))
    (hImage : (fun t : ℝ => (G t : Torus basis)) '' Icc 0 1 = S)
    (hS : (μH[1] : Measure (Torus basis)) S < ⊤) :
    ∃ (x : Plane) (γ : Path (x : Torus basis) (x : Torus basis)) (K : ℝ≥0),
      LipschitzWith K γ ∧ InjOn γ {t : I | 0 < t.val ∧ t.val < 1} ∧ range γ = S ∧
      torusLoopVectorMeasure x γ = ((μH[1] : Measure (Torus basis)).restrict S).withDensityᵥ T := by
  let q (t : ℝ) : Torus basis := G t
  let v (t : ℝ) := B • T (q t)
  have hNorm (t : ℝ) : ‖v t‖ = B := by
    simp only [v, q, norm_smul, Real.norm_eq_abs, abs_of_pos hB, hUnit, mul_one]
  have hLip : LipschitzWith B.toNNReal G := by
    apply lipschitzWith_of_nnnorm_deriv_le (fun t => (hDeriv t).differentiableAt)
    intro t
    change ‖deriv G t‖ ≤ (B.toNNReal : ℝ)
    rw [(hDeriv t).deriv, ← show v t = B • T (G t : Torus basis) by rfl, hNorm t, Real.coe_toNNReal B hB.le]
  let F : C(I, Plane) := ⟨fun t => G t, hLip.continuous.comp continuous_subtype_val⟩
  have hFLip : LipschitzWith B.toNNReal F := fun t u => hLip t.val u.val
  have hDisp : F 1 - F 0 ∈ lattice basis := QuotientAddGroup.eq_iff_sub_mem.mp hEnd
  let γ := projectedPlanarLoop (basis := basis) hDisp
  have hγ : InjOn γ {t : I | 0 < t.val ∧ t.val < 1} :=
    fun t ht u hu he => Subtype.ext (hJ ht hu he)
  have hRange : range γ = S := by
    rw [← hImage]
    ext x
    exact ⟨fun ⟨t, ht⟩ => ⟨t.val, t.property, ht⟩, fun ⟨t, ht, hx⟩ => ⟨⟨t, ht⟩, hx⟩⟩
  refine ⟨F 0, γ, B.toNNReal, lipschitzWith_projectedPlanarLoop hDisp hFLip, hγ, hRange, ?_⟩
  rw [torusLoopVectorMeasure, ← projectedPlanePathMeasure_eq_loop hDisp]
  have hVec := projectedPlanePathMeasure_eq_map_velocity (basis := basis) hLip.continuous hLip (fun t _ => hDeriv t)
  change projectedPlanePathMeasure F = _ at hVec
  rw [hVec]
  let μ := (volume : Measure ℝ).restrict (Icc (0 : ℝ) 1)
  let ν := (μ.withDensity fun _ => (B.toNNReal : ℝ≥0∞)).map q
  have hν : ν = (μH[1] : Measure (Torus basis)).restrict S := by
    change q '' Icc 0 1 = S at hImage
    have h := map_lengthMeasure_eq_hausdorff_restrict_projectedArc_of_lipschitzOn (basis := basis)
      (by norm_num : (0 : ℝ) ≤ 1) hLip.lipschitzOnWith (fun t _ => hDeriv t) hJ
    have hSpeed (t : ℝ) : ‖v t‖ₑ = (B.toNNReal : ℝ≥0∞) := by
      rw [← ofReal_norm, hNorm, ENNReal.ofReal]
    change (μ.withDensity (fun t => ‖v t‖ₑ)).map q =
      (μH[1] : Measure (Torus basis)).restrict (q '' Icc 0 1) at h
    simpa only [hSpeed, hImage] using h
  have hQc : Continuous q := (lattice basis).toAddSubgroup.normedMk.continuous.comp hLip.continuous
  have hV : Integrable v μ := Integrable.of_bound
    ((hT.comp hQc).const_smul B).aestronglyMeasurable B (Eventually.of_forall fun t => (hNorm t).le)
  let _ : IsFiniteMeasure ν := ⟨by
    rw [hν, Measure.restrict_apply MeasurableSet.univ, univ_inter]
    exact hS⟩
  have hI : Integrable T ν := Integrable.of_bound hT.aestronglyMeasurable 1 (Eventually.of_forall hBound)
  rw [← hν]
  exact map_withDensityVector_eq_withDensity_lengthMeasure_of_velocity hQc.measurable hV
    measurable_const hI (Eventually.of_forall fun t => by rw [Real.coe_toNNReal B hB.le])

/-- The boundary-oriented parametrization of a regular orbit is a simple loop
with vector measure given by the boundary tangent density on its carrier. -/
theorem RegularFourierOrbit.exists_oriented_loop {f : P.continuousRealFourierSpace}
    (o : RegularFourierOrbit f 0) (hs : IsRegularFourierLevel f 0) :
    ∃ (x : Plane) (γ : Path (x : Torus basis) (x : Torus basis)) (K : ℝ≥0),
      LipschitzWith K γ ∧ InjOn γ {t : I | 0 < t.val ∧ t.val < 1} ∧ range γ = o.carrier ∧
      torusLoopVectorMeasure x γ = ((μH[1] : Measure (Torus basis)).restrict o.carrier).withDensityᵥ
        (fun q => -fourierTangentField f 0 q) := by
  let B := o.period
  have hB : 0 < B := o.period_pos
  let φ (t : ℝ) := -B * t
  let G := o.curve ∘ φ
  let q (t : ℝ) : Torus basis := G t
  let Q (t : ℝ) : Torus basis := o.curve t
  have hPer : Periodic Q B := o.periodic_proj
  let T (x : Torus basis) := -fourierTangentField f 0 x
  have hD (t : ℝ) : HasDerivAt G (B • T (q t)) t := by
    have hφ : HasDerivAt φ (-B) t := by
      simpa only [mul_one] using (hasDerivAt_id' t).const_mul (-B)
    have h := (o.hasDerivAt_curve (φ t)).scomp t hφ
    change HasDerivAt G (-B • fourierTangentField f 0 (q t)) t at h
    simpa only [T, smul_neg, neg_smul] using h
  have hJ : InjOn q (Ioo (0 : ℝ) 1) := by
    intro t ht u hu he
    have hAt (r : ℝ) (hr : r ∈ Ioo (0 : ℝ) 1) : φ r + B ∈ Ico 0 B := by
      have h1 : 0 < B * r := mul_pos hB hr.1
      have h2 : B * r < B := by simpa only [mul_one] using mul_lt_mul_of_pos_left hr.2 hB
      dsimp [φ]
      constructor <;> linarith
    have he' : Q (φ t + B) = Q (φ u + B) := by
      rw [hPer, hPer]
      exact he
    have ht' := o.simple (hAt t ht) (hAt u hu) he'
    have ht'' : -B * t = -B * u := add_right_cancel ht'
    exact mul_left_cancel₀ (neg_ne_zero.mpr hB.ne') ht''
  have hImage : φ '' Icc (0 : ℝ) 1 = Icc (-B) 0 := by
    apply subset_antisymm
    · rintro _ ⟨t, ht, rfl⟩
      change -B ≤ -B * t ∧ -B * t ≤ 0
      exact ⟨by simpa only [mul_one] using mul_le_mul_of_nonpos_left ht.2 (neg_nonpos.mpr hB.le),
        mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hB.le) ht.1⟩
    · intro t ht
      refine ⟨-t / B, ⟨div_nonneg (neg_nonneg.mpr ht.2) hB.le,
        (div_le_iff₀ hB).mpr (by linarith [ht.1])⟩, ?_⟩
      change -B * (-t / B) = t
      rw [neg_mul, mul_div_cancel₀ _ hB.ne', neg_neg]
  have hImageQ : q '' Icc (0 : ℝ) 1 = o.carrier := by
    change (Q ∘ φ) '' Icc (0 : ℝ) 1 = range Q
    rw [image_comp, hImage]
    simpa only [neg_add_cancel] using hPer.image_Icc hB (-B)
  have hEnd : (G 1 : Torus basis) = (G 0 : Torus basis) := by
    change Q (-B * 1) = Q (-B * 0)
    simpa only [mul_one, mul_zero, neg_add_cancel] using (hPer (-B)).symm
  have hFinite := (o.hausdorffMeasure_carrier hs).trans_lt ENNReal.ofReal_lt_top
  exact exists_oriented_loop_of_constSpeedLift hB (continuous_fourierTangentField f hs).neg
    (fun x => by simpa only [T, norm_neg] using norm_fourierTangentField_le f hs x)
    (fun t => by simpa only [T, G, Function.comp_apply, norm_neg] using
      norm_fourierTangentField_of_level f hs (o.on_level (φ t)))
    hD hEnd hJ hImageQ hFinite

end MinMax.FlatTorus
