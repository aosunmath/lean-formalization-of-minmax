import MinMax.FlatTorus.TorusLocalTestExtension

/-! # Directional derivatives on injective torus sheets -/

namespace MinMax.FlatTorus

open Filter Function MeasureTheory Metric Set Topology

variable {basis : LatticeBasis}

set_option maxHeartbeats 1000000 in
/-- A scalar test on an injective planar covering sheet has the same
directional-derivative pairing as its torus extension. -/
theorem exists_differentiableTorusTest_integral_eq_local_cover
    (V : Set Plane) (hV : IsOpen V) (hFinite : (volume : Measure Plane) V ≠ ⊤)
    (hInj : InjOn (fun p : Plane => (p : Torus basis)) V)
    (ψ : Plane → ℝ) (hψ : ContDiff ℝ 1 ψ) (hψC : HasCompactSupport ψ)
    (hSupp : tsupport ψ ⊆ V) (B : ℝ) (hB : 0 ≤ B) (hBound : ∀ p, ‖ψ p‖ ≤ B)
    (f : Torus basis → ℝ) (hf : Measurable f) :
    ∃ η : C(Torus basis, ℝ), η ∈ differentiableTestAlgebra basis ∧
      (∀ p ∈ V, η (p : Torus basis) = ψ p) ∧
      tsupport (fun q => η q) ⊆ (fun p : Plane => (p : Torus basis)) '' tsupport ψ ∧
      (∀ q, ‖η q‖ ≤ B) ∧ ∀ w : Plane,
        (∫ p : Plane, f (p : Torus basis) * fderiv ℝ ψ p w) =
          ∫ q : Torus basis, f q * testDerivative η q w ∂latticeArea basis := by
  obtain ⟨η, hη, hAgree, hSupport, hNorm⟩ :=
    exists_differentiableTorusTest_extending_planar V hV hInj ψ hψ hψC hSupp B hB hBound
  refine ⟨η, hη, hAgree, hSupport, hNorm, fun w => ?_⟩
  let π (p : Plane) := (p : Torus basis)
  let K := π '' V
  have hπ : Continuous π := QuotientAddGroup.continuous_mk
  let d (q : Torus basis) := testDerivative η q w
  have hd : Continuous d :=
    (continuous_testDerivative
      (show ContDiff ℝ 1 (fun p : Plane => η (p : Torus basis)) from hη)).clm_apply
        continuous_const
  have hDeriv (p : Plane) (hp : p ∈ V) : d (π p) = fderiv ℝ ψ p w := by
    have hNear : ∀ᶠ y in 𝓝 p, y ∈ V := hV.mem_nhds hp
    have he : (fun y => η (π y)) =ᶠ[𝓝 p] ψ := hNear.mono fun y hy => hAgree y hy
    change testDerivative η (p : Torus basis) w = fderiv ℝ ψ p w
    rw [testDerivative_coe, he.fderiv_eq]
  have hOffV (p : Plane) (hp : p ∉ V) : fderiv ℝ ψ p w = 0 := by
    have hOff : p ∉ tsupport ψ := fun h => hp (hSupp h)
    rw [(notMem_tsupport_iff_eventuallyEq.mp hOff).fderiv_eq]
    simp
  have hOffK (q : Torus basis) (hq : q ∉ K) : d q = 0 := by
    have hq' : q ∉ tsupport fun y => η y := fun h =>
      hq ((image_mono (f := π) hSupp) (hSupport h))
    obtain ⟨p, rfl⟩ := QuotientAddGroup.mk_surjective q
    have hzero : (fun y : Plane => η (y : Torus basis)) =ᶠ[𝓝 p] fun _ => 0 :=
      QuotientAddGroup.continuous_mk.continuousAt.eventually
        (notMem_tsupport_iff_eventuallyEq.mp hq')
    change testDerivative η (p : Torus basis) w = 0
    rw [testDerivative_coe, hzero.fderiv_eq]
    simp
  have hArea : (volume.restrict V).map π = (latticeArea basis).restrict K :=
    map_volume_restrict_torusProjection_of_injOn V hV.measurableSet hFinite hInj
  calc
    (∫ p : Plane, f (π p) * fderiv ℝ ψ p w) =
        ∫ p in V, f (π p) * fderiv ℝ ψ p w := by
      symm
      exact setIntegral_eq_integral_of_forall_compl_eq_zero fun p hp => by
        rw [hOffV p hp, mul_zero]
    _ = ∫ p in V, f (π p) * d (π p) := by
      apply setIntegral_congr_fun hV.measurableSet
      intro p hp
      change f (π p) * fderiv ℝ ψ p w = f (π p) * d (π p)
      rw [hDeriv p hp]
    _ = ∫ q in K, f q * d q ∂latticeArea basis := by
      rw [← hArea]
      exact (integral_map (μ := volume.restrict V) hπ.measurable.aemeasurable
        (hf.mul hd.measurable).aestronglyMeasurable).symm
    _ = ∫ q : Torus basis, f q * d q ∂latticeArea basis :=
      setIntegral_eq_integral_of_forall_compl_eq_zero fun q hq => by
        rw [hOffK q hq, mul_zero]

end MinMax.FlatTorus
