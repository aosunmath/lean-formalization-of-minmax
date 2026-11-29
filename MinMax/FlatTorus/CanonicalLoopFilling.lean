import MinMax.FlatTorus.CoherentLoopFamilies

/-!
# Canonical fillings of individual loops

Planar constancy identifies any two integrable fillings of the same
lifted loop. Translating a lift translates its filling, and lattice
projection removes that dependence.
-/

namespace MinMax.FlatTorus

open Filter Function MeasureTheory Set unitInterval
open scoped ENNReal NNReal

private noncomputable def translatePlanarDensity (z : Plane) (U : Lp ℝ 1 (volume : Measure Plane)) :
    Lp ℝ 1 (volume : Measure Plane) :=
  Lp.compMeasurePreserving (fun x => -z + x) (measurePreserving_add_left volume (-z)) U

private theorem ae_translatePlanarDensity (z : Plane) (U : Lp ℝ 1 (volume : Measure Plane)) :
    (⇑(translatePlanarDensity z U) : Plane → ℝ) =ᵐ[(volume : Measure Plane)] fun x => U (-z + x) :=
  Lp.coeFn_compMeasurePreserving U (measurePreserving_add_left volume (-z))

private theorem integral_translatePlanarDensity_mul (z : Plane) (U : Lp ℝ 1 (volume : Measure Plane))
    (ψ : Plane → ℝ) :
    (∫ x, translatePlanarDensity z U x * ψ x) = ∫ x, U x * ψ (z + x) := by
  rw [integral_congr_ae ((ae_translatePlanarDensity z U).mono fun x hx => congrArg (· * ψ x) hx)]
  have h := integral_add_left_eq_self (μ := (volume : Measure Plane))
    (fun x => U (-z + x) * ψ x) z
  simpa only [← add_assoc, neg_add_cancel, zero_add] using h.symm

private theorem projectPlanarDensity_translate (basis : LatticeBasis) (z : lattice basis)
    (U : Lp ℝ 1 (volume : Measure Plane)) :
    projectPlanarDensityL1 basis (translatePlanarDensity z U) = projectPlanarDensityL1 basis U := by
  have hfun : projectPlanarDensity basis (fun x => U (-(z : Plane) + x)) = projectPlanarDensity basis U := by
    funext q
    obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective q
    rw [projectPlanarDensity_coe, projectPlanarDensity_coe]
    calc
      _ = ∑' w : lattice basis, U (((Equiv.addLeft (-z)) w : Plane) + x) := by
        congr 1
        funext w
        change U (-(z : Plane) + ((w : Plane) + x)) = U ((-(z : Plane) + w) + x)
        rw [add_assoc]
      _ = _ := (Equiv.addLeft (-z)).tsum_eq (fun w : lattice basis => U ((w : Plane) + x))
  apply Lp.ext
  exact (ae_projectPlanarDensityL1 basis _).trans
    ((ae_projectPlanarDensity_congr basis (ae_translatePlanarDensity z U)).trans
      ((EventuallyEq.of_eq hfun).trans (ae_projectPlanarDensityL1 basis U).symm))

private theorem planarCurl_translate {ω : Plane → Plane →L[ℝ] ℝ} (hω : ContDiff ℝ 1 ω) (z x : Plane) :
    planarExteriorDerivativeCoefficient (fun y => ω (z + y)) x = planarExteriorDerivativeCoefficient ω (z + x) := by
  have hD : fderiv ℝ (fun y => ω (z + y)) x = fderiv ℝ ω (z + x) := by
    have h := ((hω.differentiable one_ne_zero (z + x)).hasFDerivAt.comp x ((hasFDerivAt_id x).const_add z)).fderiv
    simpa only [ContinuousLinearMap.comp_id, Function.comp_def, id_eq] using h
  simp only [planarExteriorDerivativeCoefficient, hD]

/-- The unique planar density that fills a closed Lipschitz path. -/
noncomputable def closedPlanePathFilling {F : C(I, Plane)} {K : ℝ≥0}
    (hF : LipschitzWith K F) (hclosed : F 0 = F 1) : Lp ℝ 1 (volume : Measure Plane) :=
  (exists_integralDensity_of_closed_planePath_length hF hclosed).choose

theorem closedPlanePathFilling_spec {F : C(I, Plane)} {K : ℝ≥0}
    (hF : LipschitzWith K F) (hclosed : F 0 = F 1) :
    let U := closedPlanePathFilling hF hclosed
    (∀ᵐ p ∂(volume : Measure Plane), ∃ k : ℤ, U p = k) ∧
    ‖U‖ ≤ (eVariationOn F univ).toReal ^ 2 / (4 * Real.pi) ∧
    ∀ ω : Plane → Plane →L[ℝ] ℝ, ContDiff ℝ 1 ω →
      (∫ p, U p * planarExteriorDerivativeCoefficient ω p) = planePathOneFormEval F ω := by
  obtain ⟨hi, hm, _, hbd⟩ := (exists_integralDensity_of_closed_planePath_length hF hclosed).choose_spec
  exact ⟨hi, hm, hbd⟩

theorem closedPlanePathFilling_eq_zero_outside {F : C(I, Plane)} {K : ℝ≥0}
    (hF : LipschitzWith K F) (hclosed : F 0 = F 1) :
    ∀ᵐ p ∂(volume : Measure Plane), p ∉ Metric.closedBall (F 0) (eVariationOn F univ).toReal →
      closedPlanePathFilling hF hclosed p = 0 :=
  (exists_integralDensity_of_closed_planePath_length hF hclosed).choose_spec.2.2.1

/-- Any integrable density with the distributional boundary of the path
is its canonical planar filling. -/
theorem eq_closedPlanePathFilling_of_boundary {F : C(I, Plane)} {K : ℝ≥0}
    (hF : LipschitzWith K F) (hclosed : F 0 = F 1) {U : Lp ℝ 1 (volume : Measure Plane)}
    (hU : ∀ ω : Plane → Plane →L[ℝ] ℝ, ContDiff ℝ 1 ω → HasCompactSupport ω →
      (∫ p, U p * planarExteriorDerivativeCoefficient ω p) = planePathOneFormEval F ω) :
    U = closedPlanePathFilling hF hclosed :=
  eq_planarDensity_of_same_boundary fun ω hω hωs =>
    (hU ω hω hωs).trans ((closedPlanePathFilling_spec hF hclosed).2.2 ω hω).symm

private theorem closedPlanePathFilling_translate {F G : C(I, Plane)} {K₁ K₂ : ℝ≥0}
    (hF : LipschitzWith K₁ F) (hG : LipschitzWith K₂ G) (hFc : F 0 = F 1) (hGc : G 0 = G 1)
    {z : Plane} (h : ∀ t, G t = F t + z) :
    translatePlanarDensity z (closedPlanePathFilling hF hFc) = closedPlanePathFilling hG hGc := by
  apply eq_closedPlanePathFilling_of_boundary hG hGc
  intro ω hω _
  let ωz (x : Plane) := ω (z + x)
  have hωz : ContDiff ℝ 1 ωz := hω.comp (contDiff_const.add contDiff_id)
  rw [integral_translatePlanarDensity_mul]
  simp_rw [← planarCurl_translate hω z]
  change (∫ p, closedPlanePathFilling hF hFc p * planarExteriorDerivativeCoefficient ωz p) =
    planePathOneFormEval G ω
  rw [(closedPlanePathFilling_spec hF hFc).2.2 ωz hωz, planePathOneFormEval, planePathOneFormEval,
    planePathVelocity_eq_of_add_const h]
  simp_rw [h, ωz, add_comm z]

variable {basis : LatticeBasis}

/-- The projected filling of a torus loop with a closed lift. -/
noncomputable def projectedLoopFilling (x : Plane) {a : Torus basis} (γ : Path a a)
    (hx : (x : Torus basis) = a) {K : ℝ≥0} (hγ : LipschitzWith K γ)
    (hc : liftTorusPath basis x γ hx 0 = liftTorusPath basis x γ hx 1) : Lp ℝ 1 (latticeArea basis) :=
  projectPlanarDensityL1 basis (closedPlanePathFilling (lipschitzWith_liftTorusPath basis x γ hx hγ) hc)

/-- The projected filling is independent of the starting point of the
lift and of the Lipschitz bound used to construct it. -/
theorem projectedLoopFilling_eq_of_same_source (x y : Plane) {a : Torus basis} (γ : Path a a)
    (hx : (x : Torus basis) = a) (hy : (y : Torus basis) = a)
    {K₁ K₂ : ℝ≥0} (hγ₁ : LipschitzWith K₁ γ) (hγ₂ : LipschitzWith K₂ γ)
    (hc₁ : liftTorusPath basis x γ hx 0 = liftTorusPath basis x γ hx 1)
    (hc₂ : liftTorusPath basis y γ hy 0 = liftTorusPath basis y γ hy 1) :
    projectedLoopFilling x γ hx hγ₁ hc₁ = projectedLoopFilling y γ hy hγ₂ hc₂ := by
  let z : lattice basis := ⟨y - x, QuotientAddGroup.eq_iff_sub_mem.mp (hy.trans hx.symm)⟩
  have h := closedPlanePathFilling_translate
    (lipschitzWith_liftTorusPath basis x γ hx hγ₁) (lipschitzWith_liftTorusPath basis y γ hy hγ₂)
    hc₁ hc₂ (liftTorusPath_add_of_same_source basis x y γ hx hy)
  unfold projectedLoopFilling
  rw [← h]
  exact (projectPlanarDensity_translate basis z _).symm

set_option maxHeartbeats 450000 in
/-- The projected loop filling is integer valued, has the sharp length
bound, and gives the loop vector measure on smooth periodic one-forms. -/
theorem projectedLoopFilling_spec (x : Plane) {a : Torus basis} (γ : Path a a)
    (hx : (x : Torus basis) = a) {K : ℝ≥0} (hγ : LipschitzWith K γ)
    (hc : liftTorusPath basis x γ hx 0 = liftTorusPath basis x γ hx 1) :
    let U := projectedLoopFilling x γ hx hγ hc
    (∀ᵐ q ∂latticeArea basis, ∃ k : ℤ, U q = k) ∧
    ‖U‖ ≤ (eVariationOn γ univ).toReal ^ 2 / (4 * Real.pi) ∧
    ∀ ω : ContinuousOneForm basis, ContDiff ℝ 1 (fun p : Plane => ω (p : Torus basis)) →
      (∫ q, U q * exteriorDerivativeCoefficient ω q ∂latticeArea basis) =
        vectorMeasureOneFormEval (torusPathVectorMeasure x γ hx) ω := by
  let F := liftTorusPath basis x γ hx
  let hF := lipschitzWith_liftTorusPath basis x γ hx hγ
  let u := closedPlanePathFilling hF hc
  obtain ⟨hi, hm, hb⟩ := closedPlanePathFilling_spec hF hc
  have hm' : ‖u‖ ≤ (eVariationOn γ univ).toReal ^ 2 / (4 * Real.pi) := by
    simpa only [F, eVariationOn_liftTorusPath] using hm
  refine ⟨ae_projectPlanarDensityL1_integer basis u hi, (norm_projectPlanarDensityL1_le basis u).trans hm', ?_⟩
  intro ω hω
  let ω₀ (p : Plane) := ω (p : Torus basis)
  let ψ : C(Torus basis, ℝ) := ⟨exteriorDerivativeCoefficient ω,
    LatticePolygon.continuous_exteriorDerivativeCoefficient ω hω⟩
  have hD (p : Plane) : ψ (p : Torus basis) = planarExteriorDerivativeCoefficient ω₀ p := by
    simp only [ψ, ContinuousMap.coe_mk, exteriorDerivativeCoefficient, testDerivative_coe,
      planarExteriorDerivativeCoefficient, ω₀]
  change (∫ q, projectPlanarDensityL1 basis u q * ψ q ∂latticeArea basis) = _
  rw [integral_projectPlanarDensityL1_mul basis u ψ]
  simp_rw [hD]
  rw [hb ω₀ hω, vectorMeasureOneFormEval_torusPath x γ hx hγ, planePathOneFormEval]
  apply integral_congr_ae
  filter_upwards with t
  exact congrArg (fun q : Torus basis => ω q (planePathVelocity F t))
    (congrFun (liftTorusPath_lifts basis x γ hx) (projIcc 0 1 zero_le_one t))

set_option maxHeartbeats 550000 in
/-- Cancellation on an arc-inessential set holds for the canonical
projected fillings from arbitrary initial lifts. -/
theorem hasSum_projectedLoopFillings_eq_zero {H : Set (Torus basis)}
    (hH : (μH[1] : Measure (Torus basis)) H < ∞) (hI : ArcInessential H)
    {J : Type*} [Countable J] {z : J → Torus basis} (γ : ∀ j, Path (z j) (z j)) {K : J → ℝ≥0}
    (hγ : ∀ j, LipschitzWith (K j) (γ j))
    (hinj : ∀ j, InjOn (γ j) {t : I | 0 < t.val ∧ t.val < 1}) (hsupp : ∀ j, range (γ j) ⊆ H)
    (c : J → ℤ) (hLength : Summable fun j => |(c j : ℝ)| * (eVariationOn (γ j) univ).toReal)
    (x : J → Plane) (hx : ∀ j, (x j : Torus basis) = z j)
    (hc : ∀ j, liftTorusPath basis (x j) (γ j) (hx j) 0 = liftTorusPath basis (x j) (γ j) (hx j) 1)
    (hZero : ∀ s : Set (Torus basis), MeasurableSet s →
      HasSum (fun j => ((c j : ℝ) • torusPathVectorMeasure (x j) (γ j) (hx j)) s) 0) :
    HasSum (fun j => (c j : ℝ) • projectedLoopFilling (x j) (γ j) (hx j) (hγ j) (hc j)) 0 := by
  obtain ⟨L, y, hy, u, _, hcoh, _, _, hb, hsum⟩ :=
    exists_coherent_lifts_and_cancelling_fillings hH hI z γ K hγ hinj hsupp c hLength x hx hZero
  have hClosed (j : J) : liftTorusPath basis (y j) (γ j) (hy j) 0 =
      liftTorusPath basis (y j) (γ j) (hy j) 1 := by
    rw [← hcoh j, Function.comp_apply, Function.comp_apply, (γ j).source, (γ j).target]
  have hu (j : J) : u j = closedPlanePathFilling (lipschitzWith_liftTorusPath basis (y j) (γ j) (hy j) (hγ j))
      (hClosed j) :=
    eq_closedPlanePathFilling_of_boundary _ _ (fun ω hω _ => hb j ω hω)
  have he (j : J) : projectPlanarDensityL1 basis (u j) =
      projectedLoopFilling (x j) (γ j) (hx j) (hγ j) (hc j) := by
    rw [hu]
    exact projectedLoopFilling_eq_of_same_source (y j) (x j) (γ j) (hy j) (hx j) (hγ j) (hγ j) (hClosed j) (hc j)
  simpa only [he] using hsum

end MinMax.FlatTorus
