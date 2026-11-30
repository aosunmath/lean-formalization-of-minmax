import MinMax.FlatTorus.TorusDensityProjection
import MinMax.FlatTorus.Winding
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct

/-!
# Recovering a bounded torus density from a planar chart

Periodizing a density supported in a set where the covering projection
is injective recovers the original density there. A compactly supported
cutoff of the periodic lift therefore recovers a bounded density locally.
-/

namespace MinMax.FlatTorus

open Filter Function MeasureTheory Metric Set Topology

variable {basis : LatticeBasis}

/-- On an injective covering chart, only the untranslated term of the
periodization can contribute. -/
theorem projectPlanarDensity_coe_eq_of_injOn_support
    (f : Plane → ℝ) (S : Set Plane) (hS : support f ⊆ S)
    (hPi : InjOn (fun x : Plane => (x : Torus basis)) S) {x : Plane} (hx : x ∈ S) :
    projectPlanarDensity basis f (x : Torus basis) = f x := by
  rw [projectPlanarDensity_coe, tsum_eq_single (0 : lattice basis)]
  · simp only [Submodule.coe_zero, zero_add]
  · intro z hz
    by_contra hzF
    have hzS : (z : Plane) + x ∈ S := hS hzF
    have hzZero : ((z : Plane) : Torus basis) = 0 := (QuotientAddGroup.eq_zero_iff _).mpr z.property
    have hEqual : ((↑z + x : Plane) : Torus basis) = (x : Torus basis) := by
      rw [QuotientAddGroup.mk_add, hzZero, zero_add]
    have he := hPi hzS hx hEqual
    exact hz (Subtype.ext ((add_right_cancel (he.trans (zero_add x).symm)) : (z : Plane) = 0))

/-- An indicator on an injective sheet periodizes to the indicator of its image. -/
theorem projectPlanarDensity_indicator_one_of_injOn (S : Set Plane)
    (hPi : InjOn (fun x : Plane => (x : Torus basis)) S) :
    projectPlanarDensity basis (S.indicator fun _ => (1 : ℝ)) =
      ((fun x : Plane => (x : Torus basis)) '' S).indicator fun _ => (1 : ℝ) := by
  classical
  let π (x : Plane) := (x : Torus basis)
  let f := S.indicator fun _ => (1 : ℝ)
  have hf : support f ⊆ S := support_indicator_subset
  funext q
  by_cases h : q ∈ π '' S
  · obtain ⟨x, hx, rfl⟩ := h
    rw [indicator_of_mem (mem_image_of_mem π hx), projectPlanarDensity_coe_eq_of_injOn_support f S hf hPi hx]
    exact indicator_of_mem hx _
  · obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective q
    rw [indicator_of_notMem h, projectPlanarDensity_coe]
    have hz (z : lattice basis) : S.indicator (fun _ => (1 : ℝ)) ((z : Plane) + x) = 0 := by
      apply indicator_of_notMem
      intro hm
      apply h
      refine ⟨(z : Plane) + x, hm, ?_⟩
      change (((z : Plane) + x : Plane) : Torus basis) = (x : Torus basis)
      rw [QuotientAddGroup.mk_add, (QuotientAddGroup.eq_zero_iff _).mpr z.property, zero_add]
    simp only [hz, tsum_zero]

/-- The torus covering projection carries planar area on an injective
Borel sheet to flat area restricted to the projected sheet. -/
theorem map_volume_restrict_torusProjection_of_injOn (S : Set Plane) (hS : MeasurableSet S)
    (hFinite : (volume : Measure Plane) S ≠ ⊤)
    (hPi : InjOn (fun x : Plane => (x : Torus basis)) S) :
    let π := fun x : Plane => (x : Torus basis)
    (volume.restrict S).map π = (latticeArea basis).restrict (π '' S) := by
  let π := fun x : Plane => (x : Torus basis)
  have hM : Measurable π := QuotientAddGroup.continuous_mk.measurable
  have hArea (E : Set Plane) (hE : MeasurableSet E) (hES : E ⊆ S) :
      (latticeArea basis) (π '' E) = volume E := by
    let _ : StandardBorelSpace E := hE.standardBorel
    let e : E → Torus basis := fun x => π x.val
    have he : MeasurableEmbedding e := (hM.comp measurable_subtype_coe).measurableEmbedding
      (fun x y hxy => Subtype.ext (hPi (hES x.property) (hES y.property) hxy))
    have hm : MeasurableSet (π '' E) := by
      have hRange : range e = π '' E := by
        ext y
        constructor
        · rintro ⟨x, rfl⟩
          exact ⟨x.val, x.property, rfl⟩
        · rintro ⟨x, hx, rfl⟩
          exact ⟨⟨x, hx⟩, rfl⟩
      exact hRange ▸ he.measurableSet_range
    have hFinE := ne_top_of_le_ne_top hFinite (measure_mono hES)
    let f := E.indicator fun _ => (1 : ℝ)
    have hf : Integrable f (volume : Measure Plane) :=
      (integrable_indicator_iff hE).mpr (integrableOn_const hFinE)
    have h := integral_projectPlanarDensity_mul basis hf (measurable_const.indicator hE)
      (1 : C(Torus basis, ℝ))
    simp only [ContinuousMap.one_apply, mul_one, f,
      projectPlanarDensity_indicator_one_of_injOn E (hPi.mono hES)] at h
    change (∫ q, (π '' E).indicator (fun _ => (1 : ℝ)) q ∂latticeArea basis) =
      ∫ x, E.indicator (fun _ => (1 : ℝ)) x at h
    simp only [integral_indicator hm, integral_indicator hE, setIntegral_const, smul_eq_mul] at h
    apply_fun ENNReal.ofReal at h
    simpa only [mul_one, Measure.real_def, ENNReal.ofReal_toReal hFinE,
      ENNReal.ofReal_toReal (measure_ne_top (latticeArea basis) (π '' E))] using h
  apply Measure.ext
  intro T hT
  rw [Measure.map_apply hM hT, Measure.restrict_apply (hT.preimage hM), Measure.restrict_apply hT,
    ← image_preimage_inter]
  exact (hArea _ ((hT.preimage hM).inter hS) inter_subset_right).symm

/-- A planar cutoff equal to one on a smaller set recovers the torus
density on the image of that set after periodization. -/
theorem ae_projectPlanarDensityL1_eq_on_cutoff_chart
    (f : Torus basis → ℝ) (χ : Plane → ℝ) (S T : Set Plane)
    (hχ : support χ ⊆ S) (hTS : T ⊆ S) (hOne : ∀ x ∈ T, χ x = 1)
    (hPi : InjOn (fun x : Plane => (x : Torus basis)) S)
    (v : Lp ℝ 1 (volume : Measure Plane))
    (hv : ∀ᵐ x ∂(volume : Measure Plane), v x = χ x * f (x : Torus basis)) :
    ∀ᵐ q ∂latticeArea basis, q ∈ (fun x : Plane => (x : Torus basis)) '' T →
      projectPlanarDensityL1 basis v q = f q := by
  let d (x : Plane) := χ x * f (x : Torus basis)
  have hd : support d ⊆ S := by
    intro x hx
    apply hχ
    intro h
    exact hx (by simp [d, h])
  filter_upwards [ae_projectPlanarDensityL1 basis v, ae_projectPlanarDensity_congr basis hv] with q hProj hdq
  rintro ⟨x, hx, rfl⟩
  rw [hProj, hdq, projectPlanarDensity_coe_eq_of_injOn_support d S hd hPi (hTS hx)]
  change χ x * f (x : Torus basis) = _
  rw [hOne x hx, one_mul]

/-- The torus projection is injective on balls of one fixed radius around
every planar center. -/
theorem exists_uniform_torusProjection_injOn_ball (basis : LatticeBasis) :
    ∃ R : ℝ, 0 < R ∧ ∀ x : Plane,
      InjOn (fun y : Plane => (y : Torus basis)) (ball x R) := by
  obtain ⟨δ, hδ, hLocal⟩ := exists_torusProjection_edist_eq_of_lt basis
  refine ⟨δ / 3, by positivity, ?_⟩
  intro x y hy z hz he
  have hy' : dist y x < δ / 3 := hy
  have hz' : dist z x < δ / 3 := hz
  have hTriangle := dist_triangle y x z
  rw [dist_comm x z] at hTriangle
  have hSmall : dist y z < δ := by linarith
  have h := hLocal y z hSmall
  change (y : Torus basis) = (z : Torus basis) at he
  rw [he, edist_self] at h
  exact edist_eq_zero.mp h.symm

/-- A prescribed smooth bump on an injective sheet gives a compactly
supported planar representative of every bounded measurable torus density. -/
theorem exists_planar_density_cutoff_chart_of_bump
    (f : Torus basis → ℝ) (hf : Measurable f) (hBound : ∀ q, ‖f q‖ ≤ 1)
    (x : Plane) (χ : ContDiffBump x)
    (hPi : InjOn (fun y : Plane => (y : Torus basis)) (ball x χ.rOut)) :
    ∃ v : Lp ℝ 1 (volume : Measure Plane),
      (∀ᵐ y ∂(volume : Measure Plane), v y = χ y * f (y : Torus basis)) ∧
      (∀ᵐ y ∂(volume : Measure Plane),
        y ∉ closedBall (0 : Plane) (‖x‖ + χ.rOut) → v y = 0) ∧
      (∀ᵐ y ∂(volume : Measure Plane), ‖v y‖ ≤ 1) ∧
      (∀ᵐ y ∂latticeArea basis,
        y ∈ (fun z : Plane => (z : Torus basis)) '' ball x χ.rIn →
          projectPlanarDensityL1 basis v y = f y) := by
  let d (y : Plane) := χ y * f (y : Torus basis)
  have hdM : AEStronglyMeasurable d (volume : Measure Plane) :=
    (χ.continuous.measurable.mul
      (hf.comp QuotientAddGroup.continuous_mk.measurable)).aestronglyMeasurable
  have hdNorm (y : Plane) : ‖d y‖ ≤ ‖χ y‖ := by
    rw [show d y = χ y * f (y : Torus basis) from rfl, norm_mul]
    exact mul_le_of_le_one_right (norm_nonneg _) (hBound _)
  have hdI : Integrable d (volume : Measure Plane) :=
    (χ.continuous.integrable_of_hasCompactSupport χ.hasCompactSupport).mono' hdM
      (Eventually.of_forall fun y => (hdNorm y).trans_eq (Real.norm_of_nonneg χ.nonneg))
  let hLp := memLp_one_iff_integrable.mpr hdI
  let v := hLp.toLp d
  have hv : (⇑v : Plane → ℝ) =ᵐ[volume] d := hLp.coeFn_toLp
  refine ⟨v, hv, ?_, ?_, ?_⟩
  · filter_upwards [hv] with y hy hOutside
    have hFar : y ∉ ball x χ.rOut := by
      intro h
      apply hOutside
      have ht := dist_triangle y x (0 : Plane)
      rw [dist_zero_right, dist_zero_right] at ht
      have hh : dist y x < χ.rOut := h
      have hNorm : ‖y‖ ≤ ‖x‖ + χ.rOut := ht.trans (by linarith)
      exact mem_closedBall.mpr (by rwa [dist_zero_right])
    have hNot : y ∉ support (χ : Plane → ℝ) := by simpa only [χ.support_eq] using hFar
    have hz : χ y = 0 := not_not.mp hNot
    rw [hy, show d y = χ y * f (y : Torus basis) from rfl, hz, zero_mul]
  · filter_upwards [hv] with y hy
    rw [hy]
    exact (hdNorm y).trans (by rw [Real.norm_of_nonneg χ.nonneg]; exact χ.le_one)
  · exact ae_projectPlanarDensityL1_eq_on_cutoff_chart f χ (ball x χ.rOut) (ball x χ.rIn)
      (by rw [χ.support_eq]) (ball_subset_ball χ.rIn_lt_rOut.le)
      (fun y hy => χ.one_of_mem_closedBall (ball_subset_closedBall hy)) hPi v hv

/-- A measurable bounded torus density has compactly supported planar
representatives agreeing with it after periodization on an open cover. -/
theorem exists_planar_density_cutoff_chart
    (f : Torus basis → ℝ) (hf : Measurable f) (hBound : ∀ q, ‖f q‖ ≤ 1)
    (x : Plane) (R : ℝ) (hR : 0 < R) :
    ∃ (r : ℝ) (χ : ContDiffBump x) (v : Lp ℝ 1 (volume : Measure Plane)),
      0 < r ∧ χ.rIn = r ∧ χ.rOut < R ∧
      (∀ᵐ y ∂(volume : Measure Plane), v y = χ y * f (y : Torus basis)) ∧
      (∀ᵐ y ∂(volume : Measure Plane), y ∉ closedBall (0 : Plane) (‖x‖ + χ.rOut) → v y = 0) ∧
      (∀ᵐ y ∂(volume : Measure Plane), ‖v y‖ ≤ 1) ∧
      (∀ᵐ y ∂latticeArea basis, y ∈ (fun z : Plane => (z : Torus basis)) '' ball x r →
        projectPlanarDensityL1 basis v y = f y) := by
  obtain ⟨δ, hδ, hInj⟩ := exists_uniform_torusProjection_injOn_ball basis
  let ρ := min δ R
  have hρ : 0 < ρ := lt_min hδ hR
  have hρδ : ρ ≤ δ := min_le_left _ _
  have hρR : ρ ≤ R := min_le_right _ _
  let r := ρ / 4
  have hr : 0 < r := by dsimp [r]; positivity
  let χ : ContDiffBump x := ⟨r, ρ / 3, hr, by dsimp [r]; linarith⟩
  have hOut : χ.rOut < R := by change ρ / 3 < R; linarith
  have hPi : InjOn (fun y : Plane => (y : Torus basis)) (ball x χ.rOut) := by
    apply (hInj x).mono
    exact ball_subset_ball (by change ρ / 3 ≤ δ; linarith)
  obtain ⟨v, hv, hCompact, hvNorm, hAgree⟩ :=
    exists_planar_density_cutoff_chart_of_bump f hf hBound x χ hPi
  exact ⟨r, χ, v, hr, rfl, hOut, hv, hCompact, hvNorm, hAgree⟩

end MinMax.FlatTorus
