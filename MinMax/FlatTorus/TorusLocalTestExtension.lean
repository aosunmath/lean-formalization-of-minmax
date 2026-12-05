import MinMax.FlatTorus.TorusPlanarDensityCharts
import MinMax.FlatTorus.TorusLocalBoundaryFromPlanar

/-!
# Extending a test from one covering sheet

A compact smooth one-form supported within an injective open planar
sheet descends to a smooth torus form by extension by zero.
-/

namespace MinMax.FlatTorus

open Filter Function MeasureTheory Metric Set Topology

variable {basis : LatticeBasis}

/-- A compactly supported scalar test inside an injective covering sheet
extends by zero while preserving its differentiability class and bound. -/
theorem exists_contDiffTorusTest_extending_planar {n : WithTop ℕ∞} (V : Set Plane) (hV : IsOpen V)
    (hInj : InjOn (fun p : Plane => (p : Torus basis)) V)
    (ψ : Plane → ℝ) (hψ : ContDiff ℝ n ψ) (hψC : HasCompactSupport ψ)
    (hSupp : tsupport ψ ⊆ V) (B : ℝ) (hB : 0 ≤ B) (hBound : ∀ p, ‖ψ p‖ ≤ B) :
    ∃ η : C(Torus basis, ℝ), ContDiff ℝ n (fun p : Plane => η (p : Torus basis)) ∧
      (∀ p ∈ V, η (p : Torus basis) = ψ p) ∧
      tsupport (fun q => η q) ⊆ (fun p : Plane => (p : Torus basis)) '' tsupport ψ ∧
      (∀ q, ‖η q‖ ≤ B) := by
  classical
  let π (p : Plane) := (p : Torus basis)
  let K := π '' tsupport ψ
  have hπ : Continuous π := QuotientAddGroup.continuous_mk
  have hK : IsClosed K := (hψC.isCompact.image hπ).isClosed
  let η (q : Torus basis) : ℝ :=
    if h : q ∈ π '' V then ψ (Classical.choose h) else 0
  have hIn (p : Plane) (hp : p ∈ V) : η (π p) = ψ p := by
    have he : π p ∈ π '' V := mem_image_of_mem π hp
    have hChoice := Classical.choose_spec he
    dsimp only [η]
    rw [dite_eq_left he, hInj hChoice.1 hp hChoice.2]
  have hOut (q : Torus basis) (hq : q ∉ K) : η q = 0 := by
    by_cases h : q ∈ π '' V
    · have hChoice := Classical.choose_spec h
      have hOff : Classical.choose h ∉ tsupport ψ := fun hOn => hq ⟨_, hOn, hChoice.2⟩
      dsimp only [η]
      rw [dite_eq_left h]
      exact notMem_support.mp (fun he => hOff (subset_tsupport ψ he))
    · exact dite_eq_right h
  have hη : ContDiff ℝ n (η ∘ π) := by
    apply contDiff_iff_contDiffAt.mpr
    intro x
    by_cases hx : π x ∈ K
    · obtain ⟨y, hy, he⟩ := hx
      let d := y - x
      have hDiag : x + d = y := by dsimp [d]; abel
      have hz : π d = 0 := by
        change (y : Torus basis) = (x : Torus basis) at he
        change ((y - x : Plane) : Torus basis) = 0
        rw [QuotientAddGroup.mk_sub, he, sub_self]
      have hπd (p : Plane) : π (p + d) = π p := by
        change ((p + d : Plane) : Torus basis) = (p : Torus basis)
        rw [QuotientAddGroup.mk_add, show (d : Torus basis) = 0 from hz, add_zero]
      have hL : ContDiff ℝ n (fun p => ψ (p + d)) := hψ.comp (contDiff_id.add contDiff_const)
      apply hL.contDiffAt.congr_of_eventuallyEq
      have hNear := (continuous_id.add continuous_const).continuousAt (x := x).eventually
        (hV.mem_nhds (hDiag.symm ▸ hSupp hy))
      filter_upwards [hNear] with p hp
      change η (π p) = ψ (p + d)
      rw [← hπd p, hIn (p + d) hp]
    · apply (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq
      filter_upwards [hπ.continuousAt (x := x).eventually (hK.isOpen_compl.mem_nhds hx)] with p hp
      exact hOut (π p) hp
  have hCont : Continuous η :=
    (QuotientAddGroup.isQuotientMap_mk (lattice basis).toAddSubgroup).continuous_iff.mpr hη.continuous
  refine ⟨⟨η, hCont⟩, hη, hIn, ?_, ?_⟩
  · apply hK.closure_subset_iff.mpr
    intro q hq
    by_contra h
    exact hq (hOut q h)
  · intro q
    change ‖η q‖ ≤ B
    by_cases h : q ∈ π '' V
    · obtain ⟨p, hp, rfl⟩ := h
      rw [hIn p hp]
      exact hBound p
    · rw [hOut q (fun hK => h ((image_mono (f := π) hSupp) hK)), norm_zero]
      exact hB

/-- A compactly supported differentiable test inside an injective covering
sheet extends by zero to a differentiable torus test. -/
theorem exists_differentiableTorusTest_extending_planar (V : Set Plane) (hV : IsOpen V)
    (hInj : InjOn (fun p : Plane => (p : Torus basis)) V)
    (ψ : Plane → ℝ) (hψ : ContDiff ℝ 1 ψ) (hψC : HasCompactSupport ψ)
    (hSupp : tsupport ψ ⊆ V) (B : ℝ) (hB : 0 ≤ B) (hBound : ∀ p, ‖ψ p‖ ≤ B) :
    ∃ η : C(Torus basis, ℝ), η ∈ differentiableTestAlgebra basis ∧
      (∀ p ∈ V, η (p : Torus basis) = ψ p) ∧
      tsupport (fun q => η q) ⊆ (fun p : Plane => (p : Torus basis)) '' tsupport ψ ∧
      (∀ q, ‖η q‖ ≤ B) :=
  exists_contDiffTorusTest_extending_planar V hV hInj ψ hψ hψC hSupp B hB hBound

/-- A compactly supported test inside an injective covering sheet extends by
zero to a smooth torus test with the same pointwise bound. -/
theorem exists_smoothTorusOneForm_extending_planar_test (V : Set Plane) (hV : IsOpen V)
    (hInj : InjOn (fun p : Plane => (p : Torus basis)) V)
    (ω : Plane → Plane →L[ℝ] ℝ) (hω : ContDiff ℝ 1 ω) (hωC : HasCompactSupport ω)
    (hSupp : tsupport ω ⊆ V) (B : ℝ) (hB : 0 ≤ B) (hBound : ∀ p, ‖ω p‖ ≤ B) :
    ∃ η : SmoothTorusOneForm basis,
      (∀ p ∈ V, η.val (p : Torus basis) = ω p) ∧
      tsupport (fun q => η.val q) ⊆ (fun p : Plane => (p : Torus basis)) '' tsupport ω ∧
      (∀ q, ‖η.val q‖ ≤ B) := by
  classical
  let π (p : Plane) := (p : Torus basis)
  let K := π '' tsupport ω
  have hπ : Continuous π := QuotientAddGroup.continuous_mk
  have hK : IsClosed K := (hωC.isCompact.image hπ).isClosed
  let η (q : Torus basis) : Plane →L[ℝ] ℝ :=
    if h : q ∈ π '' V then ω (Classical.choose h) else 0
  have hIn (p : Plane) (hp : p ∈ V) : η (π p) = ω p := by
    have he : π p ∈ π '' V := mem_image_of_mem π hp
    have hChoice := Classical.choose_spec he
    dsimp only [η]
    rw [dite_eq_left he, hInj hChoice.1 hp hChoice.2]
  have hOut (q : Torus basis) (hq : q ∉ K) : η q = 0 := by
    by_cases h : q ∈ π '' V
    · have hChoice := Classical.choose_spec h
      have hOff : Classical.choose h ∉ tsupport ω := fun hOn => hq ⟨_, hOn, hChoice.2⟩
      dsimp only [η]
      rw [dite_eq_left h]
      exact notMem_support.mp (fun he => hOff (subset_tsupport ω he))
    · exact dite_eq_right h
  have hη : ContDiff ℝ 1 (η ∘ π) := by
    apply contDiff_iff_contDiffAt.mpr
    intro x
    by_cases hx : π x ∈ K
    · obtain ⟨y, hy, he⟩ := hx
      let d := y - x
      have hDiag : x + d = y := by dsimp [d]; abel
      have hz : π d = 0 := by
        change (y : Torus basis) = (x : Torus basis) at he
        change ((y - x : Plane) : Torus basis) = 0
        rw [QuotientAddGroup.mk_sub, he, sub_self]
      have hπd (p : Plane) : π (p + d) = π p := by
        change ((p + d : Plane) : Torus basis) = (p : Torus basis)
        rw [QuotientAddGroup.mk_add, show (d : Torus basis) = 0 from hz, add_zero]
      have hL : ContDiff ℝ 1 (fun p => ω (p + d)) := hω.comp (contDiff_id.add contDiff_const)
      apply hL.contDiffAt.congr_of_eventuallyEq
      have hNear := (continuous_id.add continuous_const).continuousAt (x := x).eventually
        (hV.mem_nhds (hDiag.symm ▸ hSupp hy))
      filter_upwards [hNear] with p hp
      change η (π p) = ω (p + d)
      rw [← hπd p, hIn (p + d) hp]
    · apply (contDiffAt_const (c := (0 : Plane →L[ℝ] ℝ))).congr_of_eventuallyEq
      filter_upwards [hπ.continuousAt (x := x).eventually (hK.isOpen_compl.mem_nhds hx)] with p hp
      exact hOut (π p) hp
  have hCont : Continuous η :=
    (QuotientAddGroup.isQuotientMap_mk (lattice basis).toAddSubgroup).continuous_iff.mpr hη.continuous
  refine ⟨⟨⟨η, hCont⟩, hη⟩, hIn, ?_, ?_⟩
  · apply hK.closure_subset_iff.mpr
    intro q hq
    by_contra h
    exact hq (hOut q h)
  · intro q
    change ‖η q‖ ≤ B
    by_cases h : q ∈ π '' V
    · obtain ⟨p, hp, rfl⟩ := h
      rw [hIn p hp]
      exact hBound p
    · rw [hOut q (fun hK => h ((image_mono (f := π) hSupp) hK)), norm_zero]
      exact hB

set_option maxHeartbeats 1000000 in
/-- A test on an injective planar covering sheet pairs with the same
boundary as its extension to the torus. -/
theorem exists_smoothTorusOneForm_eval_eq_local_cover_boundary
    (V : Set Plane) (hV : IsOpen V) (hFinite : (volume : Measure Plane) V ≠ ⊤)
    (hInj : InjOn (fun p : Plane => (p : Torus basis)) V)
    (ω : Plane → Plane →L[ℝ] ℝ) (hω : ContDiff ℝ 1 ω) (hωC : HasCompactSupport ω)
    (hSupp : tsupport ω ⊆ V) (B : ℝ) (hB : 0 ≤ B) (hBound : ∀ p, ‖ω p‖ ≤ B)
    (u : Lp ℝ 1 (latticeArea basis)) (f : Torus basis → ℝ) (hf : Measurable f)
    (hu : u =ᵐ[latticeArea basis] f) :
    ∃ η : SmoothTorusOneForm basis, (∀ p ∈ V, η.val (p : Torus basis) = ω p) ∧
      tsupport (fun q => η.val q) ⊆ (fun p : Plane => (p : Torus basis)) '' tsupport ω ∧
      (∀ q, ‖η.val q‖ ≤ B) ∧
      areaDensityBoundary η.val η.property u = ∫ p : Plane, f (p : Torus basis) *
        planarExteriorDerivativeCoefficient ω p := by
  obtain ⟨η, hAgree, hSupport, hNorm⟩ :=
    exists_smoothTorusOneForm_extending_planar_test V hV hInj ω hω hωC hSupp B hB hBound
  refine ⟨η, hAgree, hSupport, hNorm, ?_⟩
  let π (p : Plane) := (p : Torus basis)
  let K := π '' V
  have hπ : Continuous π := QuotientAddGroup.continuous_mk
  let d (q : Torus basis) := exteriorDerivativeCoefficient η.val q
  have hd : Continuous d := LatticePolygon.continuous_exteriorDerivativeCoefficient _ η.property
  have hDeriv (p : Plane) (hp : p ∈ V) : d (π p) = planarExteriorDerivativeCoefficient ω p := by
    have hNear : ∀ᶠ y in 𝓝 p, y ∈ V := hV.mem_nhds hp
    have he : (fun y => η.val (π y)) =ᶠ[𝓝 p] ω := hNear.mono fun y hy => hAgree y hy
    change exteriorDerivativeCoefficient η.val (p : Torus basis) = _
    rw [exteriorDerivativeCoefficient, testDerivative_coe, he.fderiv_eq, planarExteriorDerivativeCoefficient]
  have hOffV (p : Plane) (hp : p ∉ V) : planarExteriorDerivativeCoefficient ω p = 0 := by
    have hOff : p ∉ tsupport ω := fun h => hp (hSupp h)
    rw [planarExteriorDerivativeCoefficient, (notMem_tsupport_iff_eventuallyEq.mp hOff).fderiv_eq]
    simp
  have hOffK (q : Torus basis) (hq : q ∉ K) : d q = 0 :=
    exteriorDerivativeCoefficient_eq_zero_off_tsupport η.val fun h => hq ((image_mono (f := π) hSupp) (hSupport h))
  have hArea : (volume.restrict V).map π = (latticeArea basis).restrict K :=
    map_volume_restrict_torusProjection_of_injOn V hV.measurableSet hFinite hInj
  calc
    areaDensityBoundary η.val η.property u = ∫ q, f q * d q ∂latticeArea basis := by
      rw [areaDensityBoundary_apply]
      exact integral_congr_ae (hu.mono fun q h => congrArg (· * d q) h)
    _ = ∫ q in K, f q * d q ∂latticeArea basis := by
      symm
      exact setIntegral_eq_integral_of_forall_compl_eq_zero fun q h => by rw [hOffK q h, mul_zero]
    _ = ∫ p in V, f (π p) * d (π p) := by
      rw [← hArea]
      exact integral_map hπ.measurable.aemeasurable (hf.mul hd.measurable).aestronglyMeasurable
    _ = ∫ p in V, f (π p) * planarExteriorDerivativeCoefficient ω p := by
      apply setIntegral_congr_fun hV.measurableSet
      intro p hp
      change f (π p) * d (π p) = f (π p) * planarExteriorDerivativeCoefficient ω p
      rw [hDeriv p hp]
    _ = ∫ p : Plane, f (π p) * planarExteriorDerivativeCoefficient ω p :=
      setIntegral_eq_integral_of_forall_compl_eq_zero fun p hp => by rw [hOffV p hp, mul_zero]

end MinMax.FlatTorus
