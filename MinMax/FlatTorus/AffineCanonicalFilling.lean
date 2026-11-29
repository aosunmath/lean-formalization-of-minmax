import MinMax.FlatTorus.AffineVectorMeasure
import MinMax.FlatTorus.CanonicalLoopFilling
import MinMax.FlatTorus.PlanarAffineBoundary

/-!
# Affine covariance of canonical planar loop fillings

The affine map of a lifted loop transports its canonical filling with the
determinant sign. Periodization keeps its flat-area integral.
-/

namespace MinMax.FlatTorus

open Filter Function MeasureTheory Set unitInterval
open scoped NNReal

/-- The canonical signed density of a plane loop transports by a planar
affine isometry, with the sign of its determinant. -/
theorem closedPlanePathFilling_affineIsometry
    {F G : C(I, Plane)} {K₁ K₂ : ℝ≥0} (hF : LipschitzWith K₁ F) (hG : LipschitzWith K₂ G)
    (hFc : F 0 = F 1) (hGc : G 0 = G 1)
    (L : Plane ≃ₗᵢ[ℝ] Plane) (b : Plane)
    (h : ∀ t, G t = b + L (F t)) :
    let e := L.toHomeomorph.trans (Homeomorph.addLeft b)
    let δ := LinearMap.det L.toLinearEquiv.toLinearMap
    (⇑(closedPlanePathFilling hG hGc) : Plane → ℝ) =ᵐ[volume]
      fun x => δ * closedPlanePathFilling hF hFc (e.symm x) := by
  intro e δ
  let u := closedPlanePathFilling hF hFc
  have hmp : MeasurePreserving e.toMeasurableEquiv (volume : Measure Plane) volume := by
    change MeasurePreserving ((fun x => b + x) ∘ L) volume volume
    exact (measurePreserving_add_left volume b).comp L.measurePreserving
  let w := δ • Lp.compMeasurePreserving e.symm hmp.symm u
  have hw : (⇑w : Plane → ℝ) =ᵐ[volume] fun x => δ * u (e.symm x) := by
    have hc := Lp.coeFn_compMeasurePreserving u hmp.symm
    filter_upwards [hc, Lp.coeFn_smul δ (Lp.compMeasurePreserving e.symm hmp.symm u)] with x hx hs
    exact hs.trans (congrArg (δ * ·) hx)
  suffices hEq : w = closedPlanePathFilling hG hGc by exact hEq ▸ hw
  apply eq_closedPlanePathFilling_of_boundary hG hGc
  intro ω hω _
  have hFbd : ∀ η : Plane → Plane →L[ℝ] ℝ, ContDiff ℝ 1 η →
      (∫ x, u x * planarExteriorDerivativeCoefficient η x) =
        ∫ t in (0 : ℝ)..1, η (pathExtension F t) (planePathVelocity F t) := by
    intro η hη
    rw [(closedPlanePathFilling_spec hF hFc).2.2 η hη, planePathOneFormEval,
      ← intervalIntegral.integral_of_le zero_le_one]
    rfl
  have hGeom (t : ℝ) : pathExtension G t = e (pathExtension F t) := h _
  have hVel : ∀ᵐ t ∂(volume : Measure ℝ), planePathVelocity G t = L (planePathVelocity F t) := by
    filter_upwards [ae_hasDerivAt_planePathVelocity hF, ae_hasDerivAt_planePathVelocity hG] with t ht htG
    have htL := (((L.toContinuousLinearEquiv.toContinuousLinearMap).hasFDerivAt
      (x := pathExtension F t)).comp_hasDerivAt t ht).const_add b
    have ht' : HasDerivAt (pathExtension G) (L (planePathVelocity F t)) t := by
      convert htL using 1
      · funext s
        exact hGeom s
      · rfl
    exact htG.unique ht'
  calc
    _ = ∫ x, (δ * u (e.symm x)) * planarExteriorDerivativeCoefficient ω x :=
      integral_congr_ae (hw.mono fun x hx => congrArg (· * planarExteriorDerivativeCoefficient ω x) hx)
    _ = ∫ t in (0 : ℝ)..1, ω (e (pathExtension F t)) (L (planePathVelocity F t)) :=
      planarBoundary_affineIsometry hFbd L b ω hω
    _ = _ := by
      rw [planePathOneFormEval, ← intervalIntegral.integral_of_le zero_le_one]
      apply intervalIntegral.integral_congr_ae_restrict
      filter_upwards [ae_mono Measure.restrict_le_self hVel] with t ht
      change ω (e (pathExtension F t)) (L (planePathVelocity F t)) =
        ω (pathExtension G t) (planePathVelocity G t)
      rw [hGeom, ht]

/-- The signed area of the canonical filling gains the determinant sign. -/
theorem integral_closedPlanePathFilling_affineIsometry
    {F G : C(I, Plane)} {K₁ K₂ : ℝ≥0} (hF : LipschitzWith K₁ F) (hG : LipschitzWith K₂ G)
    (hFc : F 0 = F 1) (hGc : G 0 = G 1)
    (L : Plane ≃ₗᵢ[ℝ] Plane) (b : Plane) (h : ∀ t, G t = b + L (F t)) :
    (∫ x, closedPlanePathFilling hG hGc x) =
      LinearMap.det L.toLinearEquiv.toLinearMap * ∫ x, closedPlanePathFilling hF hFc x := by
  let e := L.toHomeomorph.trans (Homeomorph.addLeft b)
  have hmp : MeasurePreserving e.toMeasurableEquiv (volume : Measure Plane) volume := by
    change MeasurePreserving ((fun x => b + x) ∘ L) volume volume
    exact (measurePreserving_add_left volume b).comp L.measurePreserving
  rw [integral_congr_ae (closedPlanePathFilling_affineIsometry hF hG hFc hGc L b h),
    integral_const_mul]
  congr 1
  exact hmp.symm.integral_comp' (closedPlanePathFilling hF hFc)

namespace AffineTorusAction

variable {basis : LatticeBasis} {G : Type*} [Group G] (A : AffineTorusAction G basis)

/-- A lift of an affine image of a torus path is the affine image of its lift. -/
theorem liftTorusPath_affineImage (g : G) (b : Plane) (hb : (b : Torus basis) = A.translation g)
    {a c : Torus basis} (γ : Path a c) {x : Plane} (hx : (x : Torus basis) = a)
    (hy : ((b + A.linear g x : Plane) : Torus basis) = A.smulHomeomorph g a)
    (t : I) :
    liftTorusPath basis (b + A.linear g x) (γ.map (A.smulHomeomorph g).continuous) hy t =
      b + A.linear g (liftTorusPath basis x γ hx t) := by
  let F := liftTorusPath basis x γ hx
  let L := A.linear g
  let Q : C(I, Plane) := ⟨fun t => b + L (F t), continuous_const.add (L.continuous.comp F.continuous)⟩
  let cov := (torusProjection_isAddQuotientCoveringMap basis).isCoveringMap
  have he : Q = liftTorusPath basis (b + L x) (γ.map (A.smulHomeomorph g).continuous) hy := by
    apply (cov.eq_liftPath_iff' _).mpr
    refine ⟨funext fun s => ?_, ?_⟩
    · change ((b + L (F s) : Plane) : Torus basis) = A.smulHomeomorph g (γ s)
      rw [← congrFun (liftTorusPath_lifts basis x γ hx) s, A.smul_homeomorph_lift g b hb, add_comm]
    · change b + L (F 0) = b + L x
      rw [show F 0 = x from liftTorusPath_zero basis x γ hx]
  exact congrArg (fun f : C(I, Plane) => f t) he.symm

/-- The signed area of a canonical projected loop filling gains the
determinant sign under every affine torus isometry. -/
theorem integral_projectedLoopFilling_affineImage (g : G) (b : Plane)
    (hb : (b : Torus basis) = A.translation g)
    {a : Torus basis} (γ : Path a a) {x : Plane} (hx : (x : Torus basis) = a)
    {K K' : ℝ≥0} (hγ : LipschitzWith K γ)
    (hγ' : LipschitzWith K' (γ.map (A.smulHomeomorph g).continuous))
    (hy : ((b + A.linear g x : Plane) : Torus basis) = A.smulHomeomorph g a)
    (hc : liftTorusPath basis x γ hx 0 = liftTorusPath basis x γ hx 1)
    (hc' : liftTorusPath basis (b + A.linear g x) (γ.map (A.smulHomeomorph g).continuous) hy 0 =
      liftTorusPath basis (b + A.linear g x) (γ.map (A.smulHomeomorph g).continuous) hy 1) :
    (∫ q, projectedLoopFilling (b + A.linear g x) (γ.map (A.smulHomeomorph g).continuous) hy hγ' hc' q
      ∂latticeArea basis) =
      LinearMap.det (A.linear g).toLinearMap * ∫ q, projectedLoopFilling x γ hx hγ hc q ∂latticeArea basis := by
  have hProj (u : Lp ℝ 1 (volume : Measure Plane)) :
      (∫ q, projectPlanarDensityL1 basis u q ∂latticeArea basis) = ∫ x, u x := by
    simpa only [ContinuousMap.one_apply, mul_one] using
      integral_projectPlanarDensityL1_mul basis u (1 : C(Torus basis, ℝ))
  simp only [projectedLoopFilling, hProj]
  exact integral_closedPlanePathFilling_affineIsometry
    (lipschitzWith_liftTorusPath basis x γ hx hγ)
    (lipschitzWith_liftTorusPath basis (b + A.linear g x) (γ.map (A.smulHomeomorph g).continuous) hy hγ')
    hc hc' (A.linear g) b (A.liftTorusPath_affineImage g b hb γ hx hy)

end AffineTorusAction

end MinMax.FlatTorus
