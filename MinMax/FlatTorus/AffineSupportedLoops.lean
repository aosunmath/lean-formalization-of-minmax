import MinMax.FlatTorus.AffineCanonicalFilling
import MinMax.FlatTorus.LoopFamilyFilling
import MinMax.FlatTorus.PlanarBoundaryMeasure

/-!
# Affine transport of supported loop families

An affine symmetry carries a loop measure to the measure of the
transported loop. For an inessential carrier, the normalized signed
area of a summable family gains the determinant sign.
-/

namespace MinMax.FlatTorus.AffineTorusAction

open Filter Function MeasureTheory Set unitInterval
open scoped ENNReal NNReal

variable {basis : LatticeBasis} {G : Type*} [Group G] (A : AffineTorusAction G basis)

/-- The affine image of a Lipschitz torus path has the pushed-forward
vector measure. -/
theorem pushVectorMeasure_torusPathVectorMeasure_affineImage (g : G)
    (b : Plane) (hb : (b : Torus basis) = A.translation g)
    {x : Plane} {a c : Torus basis} (γ : Path a c) (hx : (x : Torus basis) = a)
    (hy : ((b + A.linear g x : Plane) : Torus basis) = A.smulHomeomorph g a)
    {K : ℝ≥0} (hγ : LipschitzWith K γ) :
    A.pushVectorMeasure g (torusPathVectorMeasure x γ hx) =
      torusPathVectorMeasure (b + A.linear g x) (γ.map (A.smulHomeomorph g).continuous) hy := by
  let e := A.smulHomeomorph g
  let L := A.linear g
  let η := γ.map e.continuous
  have he : Isometry e := A.isometry_smul g
  have hη : LipschitzWith K η := by
    change LipschitzWith K (e ∘ γ)
    simpa only [one_mul] using he.lipschitzWith.comp hγ
  let F := liftTorusPath basis x γ hx
  let F' := liftTorusPath basis (b + L x) η hy
  have hF := lipschitzWith_liftTorusPath basis x γ hx hγ
  have hF' := lipschitzWith_liftTorusPath basis (b + L x) η hy hη
  have hLift (t : I) : F' t = b + L (F t) := A.liftTorusPath_affineImage g b hb γ hx hy t
  have hVel : ∀ᵐ t ∂(volume : Measure ℝ), planePathVelocity F' t = L (planePathVelocity F t) := by
    filter_upwards [ae_hasDerivAt_planePathVelocity hF, ae_hasDerivAt_planePathVelocity hF'] with t ht ht'
    have hDeriv := ((L.toContinuousLinearEquiv.toContinuousLinearMap.hasFDerivAt
      (x := pathExtension F t)).comp_hasDerivAt t ht).const_add b
    have hDeriv' : HasDerivAt (pathExtension F') (L (planePathVelocity F t)) t := by
      convert hDeriv using 1
      · funext r
        exact hLift (projIcc 0 1 zero_le_one r)
      · rfl
    exact ht'.unique hDeriv'
  let μ := (volume : Measure ℝ).restrict (Ioc 0 1)
  let V := μ.withDensityᵥ (planePathVelocity F)
  let _ : IsFiniteMeasure V.variation := by
    rw [show V = μ.withDensityᵥ (planePathVelocity F) from rfl,
      Measure.variation_withDensityᵥ (integrable_planePathVelocity hF)]
    exact isFiniteMeasure_withDensity (integrable_planePathVelocity hF).2.ne
  let _ : IsFiniteMeasure (torusPathVectorMeasure x γ hx).variation :=
    inferInstanceAs (IsFiniteMeasure (V.map γ.extend).variation)
  apply torusVectorMeasure_ext_of_smooth_tests
  intro ω _
  rw [A.vectorMeasureOneFormEval_pushVectorMeasure, vectorMeasureOneFormEval_torusPath x γ hx hγ,
    vectorMeasureOneFormEval_torusPath (b + L x) η hy hη]
  apply integral_congr_ae
  filter_upwards [ae_mono Measure.restrict_le_self hVel] with t ht
  change ω (e (γ.extend t)) (L (planePathVelocity F t)) =
    ω (e (γ.extend t)) (planePathVelocity F' t)
  rw [ht]

/-- Transport an oriented loop family and its carrier by an affine isometry. -/
def mapLoopFamily (g : G) {H : Set (Torus basis)} (D : SupportedLoopFamily H) :
    SupportedLoopFamily ((A.smulHomeomorph g) '' H) where
  Index := D.Index
  countable := D.countable
  base := fun j => A.smulHomeomorph g (D.base j)
  loop := fun j => (D.loop j).map (A.smulHomeomorph g).continuous
  lipschitzBound := D.lipschitzBound
  lipschitz := fun j => by
    let e := A.smulHomeomorph g
    have he : Isometry e := A.isometry_smul g
    change LipschitzWith (D.lipschitzBound j) (e ∘ D.loop j)
    simpa only [one_mul] using he.lipschitzWith.comp (D.lipschitz j)
  simple := fun j a ha b hb h => D.simple j ha hb ((A.smulHomeomorph g).injective h)
  supported := fun j _ ⟨t, ht⟩ => ⟨D.loop j t, D.supported j (mem_range_self t), ht⟩
  summableLength := by
    have he : Isometry (A.smulHomeomorph g) := A.isometry_smul g
    conv =>
      arg 1
      intro j
      change (eVariationOn ((A.smulHomeomorph g) ∘ D.loop j) univ).toReal
      simp only [eVariationOn, Function.comp_apply, he.edist_eq]
    exact D.summableLength

private theorem pushVectorMeasure_loopMeasure (g : G) {H : Set (Torus basis)} (D : SupportedLoopFamily H)
    (j : D.Index) : A.pushVectorMeasure g (D.loopMeasure j) = (A.mapLoopFamily g D).loopMeasure j := by
  obtain ⟨b, hb⟩ := QuotientAddGroup.mk_surjective (A.translation g)
  let x := D.initialLift j
  let y := b + A.linear g x
  let η := (D.loop j).map (A.smulHomeomorph g).continuous
  have hy : (y : Torus basis) = A.smulHomeomorph g (D.base j) := by
    rw [← D.initialLift_coe j, A.smul_homeomorph_lift g b hb]
    change ((b + A.linear g x : Plane) : Torus basis) = _
    rw [add_comm]
  exact (A.pushVectorMeasure_torusPathVectorMeasure_affineImage g b hb (D.loop j)
    (D.initialLift_coe j) hy (D.lipschitz j)).trans
    (torusPathVectorMeasure_eq_of_same_source y ((A.mapLoopFamily g D).initialLift j) η hy
      ((A.mapLoopFamily g D).initialLift_coe j))

/-- A transported family represents the affine pushforward of its measure. -/
theorem mapLoopFamily_represents (g : G) {H : Set (Torus basis)} {D : SupportedLoopFamily H}
    {U : VectorMeasure (Torus basis) Plane} (hD : D.Represents U) :
    (A.mapLoopFamily g D).Represents (A.pushVectorMeasure g U) := by
  intro s hs
  let e := A.smulHomeomorph g
  have hp := hs.preimage e.continuous.measurable
  have hSum := (hD (e ⁻¹' s) hp).map (A.linear g).toLinearEquiv.toAddMonoidHom (A.linear g).continuous
  rw [A.pushVectorMeasure_apply g U hs]
  change HasSum (fun j : D.Index => ((A.mapLoopFamily g D).loopMeasure j) s)
    (A.linear g (U (e ⁻¹' s)))
  have he : (fun j : D.Index => ((A.mapLoopFamily g D).loopMeasure j) s) =
      fun j => A.linear g (D.loopMeasure j (e ⁻¹' s)) := by
    funext j
    rw [← A.pushVectorMeasure_loopMeasure g D j, A.pushVectorMeasure_apply g (D.loopMeasure j) hs]
  rw [he]
  exact hSum

/-- The signed integral of a transported summable loop filling gains the
determinant sign. The two carriers are assumed inessential here. -/
theorem integral_mapLoopFamily_filling (g : G) {H : Set (Torus basis)} (D : SupportedLoopFamily H)
    (hH : (μH[1] : Measure (Torus basis)) H < ∞) (hI : ArcInessential H)
    (hH' : (μH[1] : Measure (Torus basis)) ((A.smulHomeomorph g) '' H) < ∞)
    (hI' : ArcInessential ((A.smulHomeomorph g) '' H)) :
    (∫ q, (A.mapLoopFamily g D).filling hH' hI' q ∂latticeArea basis) =
      LinearMap.det (A.linear g).toLinearMap * ∫ q, D.filling hH hI q ∂latticeArea basis := by
  obtain ⟨b, hb⟩ := QuotientAddGroup.mk_surjective (A.translation g)
  let M := A.mapLoopFamily g D
  let δ := LinearMap.det (A.linear g).toLinearMap
  have hTerm (j : D.Index) :
      (∫ q, M.fillingTerm hH' hI' j q ∂latticeArea basis) =
        δ * ∫ q, D.fillingTerm hH hI j q ∂latticeArea basis := by
    let x := D.initialLift j
    let y := b + A.linear g x
    let η := (D.loop j).map (A.smulHomeomorph g).continuous
    have hy : (y : Torus basis) = A.smulHomeomorph g (D.base j) := by
      rw [← D.initialLift_coe j, A.smul_homeomorph_lift g b hb]
      change ((b + A.linear g x : Plane) : Torus basis) = _
      rw [add_comm]
    have hClosed : liftTorusPath basis y η hy 0 = liftTorusPath basis y η hy 1 := by
      rw [A.liftTorusPath_affineImage g b hb (D.loop j) (D.initialLift_coe j) hy 0,
        A.liftTorusPath_affineImage g b hb (D.loop j) (D.initialLift_coe j) hy 1, D.closedLift hH hI j]
    change (∫ q, projectedLoopFilling (M.initialLift j) η (M.initialLift_coe j)
      (M.lipschitz j) (M.closedLift hH' hI' j) q ∂latticeArea basis) = _
    rw [projectedLoopFilling_eq_of_same_source (M.initialLift j) y η (M.initialLift_coe j) hy
      (M.lipschitz j) (M.lipschitz j) (M.closedLift hH' hI' j) hClosed]
    exact A.integral_projectedLoopFilling_affineImage g b hb (D.loop j) (D.initialLift_coe j)
      (D.lipschitz j) (M.lipschitz j) hy (D.closedLift hH hI j) hClosed
  let J : Lp ℝ 1 (latticeArea basis) →L[ℝ] ℝ := L1.integralCLM
  have hJ (u : Lp ℝ 1 (latticeArea basis)) : J u = ∫ q, u q ∂latticeArea basis := by
    rw [← L1.integral_eq_integral u, L1.integral_eq]
  have hDsum := (D.hasSum_filling hH hI).map J J.continuous
  have hMsum := (M.hasSum_filling hH' hI').map J J.continuous
  have hDsum' := hDsum.mul_left δ
  rw [← hJ, ← hJ]
  apply hMsum.unique
  change HasSum (fun j : D.Index => J (M.fillingTerm hH' hI' j)) (δ * J (D.filling hH hI))
  have he : (fun j : D.Index => J (M.fillingTerm hH' hI' j)) =
      fun j => δ * J (D.fillingTerm hH hI j) := by
    funext j
    simpa only [hJ] using hTerm j
  rw [he]
  exact hDsum'

end MinMax.FlatTorus.AffineTorusAction
