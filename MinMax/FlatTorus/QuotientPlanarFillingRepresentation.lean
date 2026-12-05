import MinMax.FlatTorus.QuotientIntrinsicPlanarFilling

/-! # A planar-sheet representation of every projected filling -/

namespace MinMax.FlatTorus.AffineTorusAction

open Filter Function MeasureTheory Set
open MinMax.MetricCurrent
open scoped ENNReal

variable {G : Type*} [Group G] [Fintype G] {basis : LatticeBasis} (A : AffineTorusAction G basis)

/-- Every projected integer torus filling has an independently described
planar determinant representative on an injective Borel section of the
regular quotient, with no larger area cost. -/
theorem exists_bounded_planarFilling_representation_of_projectedDensity
    (hEffective : ∀ g : G, A.linear g = 1 → A.translation g = 0 → g = 1)
    (u : torusIntegerAreaDensities basis) :
    letI := A.torusMulAction
    letI := A.orbitMetric
    let p := fun x : Plane => torusOrbitProjection G basis (x : Torus basis)
    ∃ (V : Set Plane) (a : Lp ℝ 1 ((volume : Measure Plane).restrict V)),
      Bornology.IsBounded V ∧ MeasurableSet V ∧ (volume : Measure Plane) V ≠ ∞ ∧
      InjOn p V ∧ p '' V = A.regularOrbitLocus ∧
      (∀ᵐ x ∂((volume : Measure Plane).restrict V), ∃ k : ℤ, a x = k) ∧ ‖a‖ ≤ ‖u.val‖ ∧
      ∀ (f π ρ : LipschitzTest (TorusOrbit G basis)),
        A.quotientMetricAreaAction u.val f π ρ = ∫ x : Plane,
          a x * f (p x) * planeWedge (fderiv ℝ (π.toFun ∘ p) x) (fderiv ℝ (ρ.toFun ∘ p) x)
          ∂((volume : Measure Plane).restrict V) := by
  let _ := A.torusMulAction
  let _ := A.orbitMetric
  intro p
  let q := torusOrbitProjection G basis
  let r : Plane → Torus basis := fun x => (x : Torus basis)
  have hr : Measurable r := QuotientAddGroup.continuous_mk.measurable
  obtain ⟨F, hF, hFInj, hFImage, v, hVSupport, hVNorm, hVAction, hVInt⟩ :=
    A.exists_borel_singleSheetDensity hEffective u.val
  let B := ZSpan.fundamentalDomain basis
  let V := B ∩ r ⁻¹' F
  have hV : MeasurableSet V := (ZSpan.fundamentalDomain_measurableSet basis).inter (hF.preimage hr)
  have hBFin : (volume : Measure Plane) B ≠ ∞ := by
    have he := congrArg (fun μ : Measure (Torus basis) => μ univ) (latticeArea_eq_map_fundamentalDomain basis)
    rw [Measure.map_apply hr MeasurableSet.univ, preimage_univ, Measure.restrict_apply_univ] at he
    exact he ▸ measure_ne_top _ _
  have hVFin : (volume : Measure Plane) V ≠ ∞ :=
    ne_of_lt ((measure_mono inter_subset_left).trans_lt hBFin.lt_top)
  have hRInj : InjOn r V := by
    intro x hx y hy hxy
    have h := congrArg (torusFractionalLift basis) hxy
    rw [torusFractionalLift_coe_of_mem_fundamentalDomain basis hx.1,
      torusFractionalLift_coe_of_mem_fundamentalDomain basis hy.1] at h
    exact h
  have hRImage : r '' V = F := by
    apply Subset.antisymm
    · rintro _ ⟨x, hx, rfl⟩
      exact hx.2
    · intro z hz
      refine ⟨torusFractionalLift basis z, ⟨torusFractionalLift_mem_fundamentalDomain basis z, ?_⟩, ?_⟩
      · change (torusFractionalLift basis z : Torus basis) ∈ F
        simpa only [coe_torusFractionalLift] using hz
      · exact coe_torusFractionalLift basis z
  let ν := (volume : Measure Plane).restrict V
  have hMP : MeasurePreserving r ν ((latticeArea basis).restrict F) := by
    refine ⟨hr, ?_⟩
    rw [map_volume_restrict_torusProjection_of_injOn V hV hVFin hRInj, hRImage]
  have hvI : Integrable (fun x => v (r x)) ν :=
    hMP.integrable_comp_of_integrable (L1.integrable_coeFn v).restrict
  let a := hvI.toL1 (fun x => v (r x))
  have hAgree : (fun x => v (r x)) =ᵐ[ν] a := (Integrable.coeFn_toL1 hvI).symm
  have hInt : ∀ᵐ x ∂ν, ∃ k : ℤ, a x = k := by
    have hOn := hMP.quasiMeasurePreserving.ae (ae_restrict_of_ae (hVInt u.property))
    filter_upwards [hAgree, hOn] with x hx hxInt
    rwa [← hx]
  have hCost : ‖a‖ = ‖v‖ := by
    change lpNorm (fun x => a x) 1 ν = _
    have hSM : AEStronglyMeasurable (fun q => ‖v q‖) (Measure.map r ν) := by
      rw [hMP.map_eq]
      exact (Lp.aestronglyMeasurable v).restrict.norm
    have hIntegral : (∫ x, ‖v (r x)‖ ∂ν) = ∫ y in F, ‖v y‖ ∂latticeArea basis := by
      rw [← integral_map hr.aemeasurable hSM, hMP.map_eq]
    rw [lpNorm_one_eq_integral_norm (Lp.aestronglyMeasurable a),
      integral_congr_ae (hAgree.symm.mono fun _ hx => congrArg norm hx),
      hIntegral, ← norm_densityRestrict F hF,
      densityRestrict_eq_self_of_ae_zero_compl F hF v hVSupport]
  refine ⟨V, a, (ZSpan.fundamentalDomain_isBounded basis).subset inter_subset_left,
    hV, hVFin, ?_, ?_, hInt, hCost.trans_le hVNorm, ?_⟩
  · intro x hx y hy hxy
    exact hRInj hx hy (hFInj hx.2 hy.2 hxy)
  · change (q ∘ r) '' V = _
    rwa [image_comp, hRImage]
  · intro f π ρ
    rw [← hVAction f π ρ]
    apply torusDensityCurrentAction_eq_planar_of_supported_lift V hV hVFin hRInj a v hAgree
    change ∀ᵐ y ∂latticeArea basis, y ∉ r '' V → v y = 0
    rwa [hRImage]


/-- Every projected integer filling admits a regular planar determinant
representation of no greater area cost. -/
theorem exists_planarFilling_representation_of_projectedDensity
    (hEffective : ∀ g : G, A.linear g = 1 → A.translation g = 0 → g = 1)
    (u : torusIntegerAreaDensities basis) :
    letI := A.torusMulAction
    letI := A.orbitMetric
    let p := fun x : Plane => torusOrbitProjection G basis (x : Torus basis)
    ∃ (V : Set Plane) (a : Lp ℝ 1 ((volume : Measure Plane).restrict V)),
      MeasurableSet V ∧ (volume : Measure Plane) V ≠ ∞ ∧
      InjOn p V ∧ p '' V = A.regularOrbitLocus ∧
      (∀ᵐ x ∂((volume : Measure Plane).restrict V), ∃ k : ℤ, a x = k) ∧ ‖a‖ ≤ ‖u.val‖ ∧
      ∀ (f π ρ : LipschitzTest (TorusOrbit G basis)),
        A.quotientMetricAreaAction u.val f π ρ = ∫ x : Plane,
          a x * f (p x) * planeWedge (fderiv ℝ (π.toFun ∘ p) x) (fderiv ℝ (ρ.toFun ∘ p) x)
          ∂((volume : Measure Plane).restrict V) := by
  let _ := A.torusMulAction
  let _ := A.orbitMetric
  obtain ⟨V, a, _, hV, hFin, hInj, hImage, hInt, hNorm, hAction⟩ :=
    A.exists_bounded_planarFilling_representation_of_projectedDensity hEffective u
  exact ⟨V, a, hV, hFin, hInj, hImage, hInt, hNorm, hAction⟩

end MinMax.FlatTorus.AffineTorusAction
