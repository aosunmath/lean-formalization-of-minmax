import MinMax.FlatTorus.PlanarLoopSplitting
import MinMax.FlatTorus.TorusArcGeneratedAmbient

/-! # Subdivision additivity of Lipschitz torus arc currents -/

namespace MinMax.FlatTorus

open Function MeasureTheory Metric Set Topology unitInterval
open scoped ENNReal Interval NNReal

variable {basis : LatticeBasis}

/-- Affinely reparametrize a subinterval of the unit interval. -/
def arcIntervalParameter (s t : I) : C(I, I) :=
  ⟨Icc.convexComb s t, Icc.continuous_convexComb s t⟩

theorem arcIntervalParameter_mem_interior {s t u : I} (hst : s < t) (hu : u ∈ Ioo (0 : I) 1) :
    arcIntervalParameter s t u ∈ Ioo (0 : I) 1 := by
  have hst' : (s : ℝ) < t := hst
  have hd := sub_pos.mpr hst'
  change (0 : ℝ) < (u : ℝ) ∧ (u : ℝ) < 1 at hu
  change 0 < (1 - (u : ℝ)) * s + (u : ℝ) * t ∧ (1 - (u : ℝ)) * s + (u : ℝ) * t < 1
  constructor
  · nlinarith [s.property.1, mul_pos hu.1 hd]
  · nlinarith [t.property.2, mul_lt_mul_of_pos_right hu.2 hd]

/-- The affine change of parameter has Lipschitz constant the interval length. -/
theorem lipschitzWith_arcIntervalParameter (s t : I) :
    LipschitzWith (nndist s t) (arcIntervalParameter s t) := by
  apply LipschitzWith.of_dist_le_mul
  intro u v
  rw [coe_nndist, Subtype.dist_eq, Subtype.dist_eq, Subtype.dist_eq, Real.dist_eq, Real.dist_eq, Real.dist_eq]
  change |(1 - (u : ℝ)) * s + (u : ℝ) * t - ((1 - (v : ℝ)) * s + (v : ℝ) * t)| ≤
    |(s : ℝ) - t| * |(u : ℝ) - v|
  rw [show (1 - (u : ℝ)) * s + (u : ℝ) * t - ((1 - (v : ℝ)) * s + (v : ℝ) * t) =
    ((s : ℝ) - t) * ((v : ℝ) - u) by ring, abs_mul, abs_sub_comm (v : ℝ) u]

/-- The part of a torus path between two parameters, affinely reparametrized. -/
def torusPathSubarc {a b : Torus basis} (γ : Path a b) (s t : I) : Path (γ s) (γ t) where
  toContinuousMap := γ.toContinuousMap.comp (arcIntervalParameter s t)
  source' := by simp [arcIntervalParameter]
  target' := by simp [arcIntervalParameter]

theorem lipschitzWith_torusPathSubarc {a b : Torus basis} {γ : Path a b} {K : ℝ≥0}
    (hγ : LipschitzWith K γ) (s t : I) : LipschitzWith K (torusPathSubarc γ s t) := by
  change LipschitzWith K (γ ∘ arcIntervalParameter s t)
  have hLen : nndist s t ≤ 1 := by
    change dist s t ≤ (1 : ℝ)
    rw [Subtype.dist_eq, Real.dist_eq, abs_le]
    exact ⟨by linarith [s.property.1, t.property.2], by linarith [s.property.2, t.property.1]⟩
  apply (hγ.comp (lipschitzWith_arcIntervalParameter s t)).weaken
  calc
    K * nndist s t ≤ K * 1 := by gcongr
    _ = K := mul_one _

/-- The lift of a subarc is the corresponding part of the lifted path. -/
theorem liftTorusPath_torusPathSubarc (x : Plane) {a b : Torus basis}
    (γ : Path a b) (hx : (x : Torus basis) = a) (s t : I) :
    let F := liftTorusPath basis x γ hx
    liftTorusPath basis (F s) (torusPathSubarc γ s t) (congrFun (liftTorusPath_lifts basis x γ hx) s) =
      F.comp (arcIntervalParameter s t) := by
  intro F
  symm
  apply ((torusProjection_isAddQuotientCoveringMap basis).isCoveringMap.eq_liftPath_iff' _).mpr
  refine ⟨funext fun u => ?_, ?_⟩
  · exact congrFun (liftTorusPath_lifts basis x γ hx) (arcIntervalParameter s t u)
  · simp [arcIntervalParameter]

/-- Every Lipschitz torus path vector measure has finite variation. -/
theorem isFiniteMeasure_variation_torusPathVectorMeasure (x : Plane) {a b : Torus basis}
    (γ : Path a b) (hx : (x : Torus basis) = a) {K : ℝ≥0} (hγ : LipschitzWith K γ) :
    IsFiniteMeasure (torusPathVectorMeasure x γ hx).variation := by
  rw [← map_planePathVectorMeasure_liftTorusPath]
  let F := liftTorusPath basis x γ hx
  have hF := lipschitzWith_liftTorusPath basis x γ hx hγ
  let _ : IsFiniteMeasure (planePathVectorMeasure F).variation := ⟨
    (variation_planePathVectorMeasure_univ_le_length hF).trans_lt (by
      rw [← ofReal_integral_planePathVelocity_norm_eq_length hF]
      exact ENNReal.ofReal_lt_top)⟩
  exact isFiniteMeasure_of_le _ VectorMeasure.variation_map_le

private theorem vectorMeasureOneFormEval_torusPath_eq_planePathOneFormEval (x : Plane)
    {a b : Torus basis} (γ : Path a b) (hx : (x : Torus basis) = a) {K : ℝ≥0} (hγ : LipschitzWith K γ)
    (ω : ContinuousOneForm basis) :
    vectorMeasureOneFormEval (torusPathVectorMeasure x γ hx) ω =
      planePathOneFormEval (liftTorusPath basis x γ hx) (fun y : Plane => ω (y : Torus basis)) := by
  rw [vectorMeasureOneFormEval_torusPath x γ hx hγ ω]
  have hPt (u : ℝ) : γ.extend u =
      ((liftTorusPath basis x γ hx (projIcc 0 1 zero_le_one u) : Plane) : Torus basis) :=
    (congrFun (liftTorusPath_lifts basis x γ hx) (projIcc 0 1 zero_le_one u)).symm
  simp_rw [hPt]
  rfl

/-- Integrating a subarc current gives the velocity integral over its original parameter interval. -/
theorem vectorMeasureOneFormEval_torusPathSubarc (x : Plane) {a b : Torus basis}
    (γ : Path a b) (hx : (x : Torus basis) = a) {K : ℝ≥0} (hγ : LipschitzWith K γ)
    (s t : I) (ω : ContinuousOneForm basis) :
    let F := liftTorusPath basis x γ hx
    vectorMeasureOneFormEval (torusPathVectorMeasure (F s) (torusPathSubarc γ s t)
        (congrFun (liftTorusPath_lifts basis x γ hx) s)) ω =
      ∫ u in (s : ℝ)..(t : ℝ), ω ((pathExtension F u : Plane) : Torus basis) (deriv (pathExtension F) u) := by
  intro F
  rw [vectorMeasureOneFormEval_torusPath_eq_planePathOneFormEval _ _ _ (lipschitzWith_torusPathSubarc hγ s t),
    liftTorusPath_torusPathSubarc]
  apply planePathOneFormEval_affine_signed
    (lipschitzWith_pathExtension (lipschitzWith_liftTorusPath basis x γ hx hγ))
  intro u
  change F (arcIntervalParameter s t u) = pathExtension F (((t : ℝ) - s) * u.val + s)
  have he : (((t : ℝ) - s) * u.val + s) = ((arcIntervalParameter s t u : I) : ℝ) := by
    change _ = (1 - (u : ℝ)) * s + (u : ℝ) * t
    ring
  rw [he]
  change F (arcIntervalParameter s t u) = F (projIcc 0 1 zero_le_one (arcIntervalParameter s t u).val)
  rw [projIcc_of_mem zero_le_one (arcIntervalParameter s t u).property]

/-- Splitting a Lipschitz torus arc at an intermediate parameter adds its two oriented vector measures exactly. -/
theorem torusPathVectorMeasure_subarc_add (x : Plane) {a b : Torus basis}
    (γ : Path a b) (hx : (x : Torus basis) = a) {K : ℝ≥0} (hγ : LipschitzWith K γ)
    (s t u : I) :
    let F := liftTorusPath basis x γ hx
    let H := congrFun (liftTorusPath_lifts basis x γ hx)
    torusPathVectorMeasure (F s) (torusPathSubarc γ s u) (H s) =
      torusPathVectorMeasure (F s) (torusPathSubarc γ s t) (H s) +
      torusPathVectorMeasure (F t) (torusPathSubarc γ t u) (H t) := by
  intro F H
  let V := torusPathVectorMeasure (F s) (torusPathSubarc γ s u) (H s)
  let W := torusPathVectorMeasure (F s) (torusPathSubarc γ s t) (H s)
  let Z := torusPathVectorMeasure (F t) (torusPathSubarc γ t u) (H t)
  let _ : IsFiniteMeasure V.variation := isFiniteMeasure_variation_torusPathVectorMeasure _ _ _
    (lipschitzWith_torusPathSubarc hγ s u)
  let _ : IsFiniteMeasure W.variation := isFiniteMeasure_variation_torusPathVectorMeasure _ _ _
    (lipschitzWith_torusPathSubarc hγ s t)
  let _ : IsFiniteMeasure Z.variation := isFiniteMeasure_variation_torusPathVectorMeasure _ _ _
    (lipschitzWith_torusPathSubarc hγ t u)
  let _ : IsFiniteMeasure (W + Z).variation := isFiniteMeasure_of_le _ VectorMeasure.variation_add_le
  change V = W + Z
  apply torusVectorMeasure_ext_of_smooth_tests
  intro ω _
  rw [vectorMeasureOneFormEval_add W Z ω.continuous.measurable ω.norm_coe_le_norm]
  have hEval (p q : I) : vectorMeasureOneFormEval
      (torusPathVectorMeasure (F p) (torusPathSubarc γ p q) (H p)) ω =
      ∫ r in (p : ℝ)..(q : ℝ), ω ((pathExtension F r : Plane) : Torus basis) (deriv (pathExtension F) r) :=
    vectorMeasureOneFormEval_torusPathSubarc x γ hx hγ p q ω
  change vectorMeasureOneFormEval (torusPathVectorMeasure (F s) (torusPathSubarc γ s u) (H s)) ω =
    vectorMeasureOneFormEval (torusPathVectorMeasure (F s) (torusPathSubarc γ s t) (H s)) ω +
      vectorMeasureOneFormEval (torusPathVectorMeasure (F t) (torusPathSubarc γ t u) (H t)) ω
  rw [hEval s u, hEval s t, hEval t u]
  have hF := lipschitzWith_pathExtension (lipschitzWith_liftTorusPath basis x γ hx hγ)
  have hω : Continuous (fun y : Plane => ω (y : Torus basis)) := ω.continuous.comp QuotientAddGroup.continuous_mk
  have hωB (y : Plane) : ‖ω (y : Torus basis)‖ ≤ ‖ω‖ := ω.norm_coe_le_norm _
  have hInt (p q : ℝ) := intervalIntegrable_form_velocity hF.continuous hω hωB
    (intervalIntegrable_deriv_of_lipschitz hF p q)
  exact (intervalIntegral.integral_add_adjacent_intervals (hInt s t) (hInt t u)).symm

/-- Reversing the parameter direction negates the oriented subarc measure. -/
theorem torusPathVectorMeasure_subarc_reverse (x : Plane) {a b : Torus basis}
    (γ : Path a b) (hx : (x : Torus basis) = a) {K : ℝ≥0} (hγ : LipschitzWith K γ) (s t : I) :
    let F := liftTorusPath basis x γ hx
    let H := congrFun (liftTorusPath_lifts basis x γ hx)
    torusPathVectorMeasure (F s) (torusPathSubarc γ s t) (H s) =
      -torusPathVectorMeasure (F t) (torusPathSubarc γ t s) (H t) := by
  intro F H
  let V := torusPathVectorMeasure (F s) (torusPathSubarc γ s t) (H s)
  let W := torusPathVectorMeasure (F t) (torusPathSubarc γ t s) (H t)
  let _ : IsFiniteMeasure V.variation := isFiniteMeasure_variation_torusPathVectorMeasure _ _ _
    (lipschitzWith_torusPathSubarc hγ s t)
  let _ : IsFiniteMeasure W.variation := isFiniteMeasure_variation_torusPathVectorMeasure _ _ _
    (lipschitzWith_torusPathSubarc hγ t s)
  let _ : IsFiniteMeasure (-W).variation := by rw [VectorMeasure.variation_neg]; infer_instance
  change V = -W
  apply torusVectorMeasure_ext_of_smooth_tests
  intro ω _
  rw [vectorMeasureOneFormEval_neg]
  change vectorMeasureOneFormEval (torusPathVectorMeasure (F s) (torusPathSubarc γ s t) (H s)) ω =
    -vectorMeasureOneFormEval (torusPathVectorMeasure (F t) (torusPathSubarc γ t s) (H t)) ω
  rw [vectorMeasureOneFormEval_torusPathSubarc x γ hx hγ s t ω,
    vectorMeasureOneFormEval_torusPathSubarc x γ hx hγ t s ω]
  exact intervalIntegral.integral_symm (t : ℝ) (s : ℝ)

/-- Taking the subarc over the whole unit interval preserves the oriented vector measure. -/
theorem torusPathVectorMeasure_subarc_unitInterval (x : Plane) {a b : Torus basis}
    (γ : Path a b) (hx : (x : Torus basis) = a) :
    let F := liftTorusPath basis x γ hx
    torusPathVectorMeasure (F 0) (torusPathSubarc γ 0 1)
        (congrFun (liftTorusPath_lifts basis x γ hx) 0) = torusPathVectorMeasure x γ hx := by
  intro F
  let Q := γ.cast γ.source γ.target
  have hQ : torusPathSubarc γ 0 1 = Q := by
    ext t
    change γ (arcIntervalParameter 0 1 t) = γ t
    have ht : arcIntervalParameter 0 1 t = t := by
      apply Subtype.ext
      change (1 - (t : ℝ)) * 0 + (t : ℝ) * 1 = (t : ℝ)
      ring
    rw [ht]
  rw [hQ]
  let hX : (x : Torus basis) = γ 0 := hx.trans γ.source.symm
  exact (torusPathVectorMeasure_eq_of_same_source (F 0) x Q _ hX).trans
    (torusPathVectorMeasure_cast x γ hx γ.source γ.target)

/-- A nondegenerate subinterval of a simple torus arc is again simple on its interior. -/
theorem injOn_torusPathSubarc {a b : Torus basis} {γ : Path a b}
    (hInj : InjOn γ (Ioo (0 : I) 1)) {s t : I} (hst : s < t) :
    InjOn (torusPathSubarc γ s t) (Ioo (0 : I) 1) := by
  have hst' : (s : ℝ) < t := hst
  have hΔ := sub_pos.mpr hst'
  let p := arcIntervalParameter s t
  have hp (u : I) : (p u : ℝ) = (s : ℝ) + u.val * ((t : ℝ) - s) := by
    change (1 - (u : ℝ)) * s + (u : ℝ) * t = _
    ring
  intro u hu v hv he
  have h := congrArg Subtype.val (hInj (arcIntervalParameter_mem_interior hst hu)
    (arcIntervalParameter_mem_interior hst hv) he)
  change (p u : ℝ) = (p v : ℝ) at h
  rw [hp u, hp v] at h
  exact Subtype.ext ((mul_left_inj' hΔ.ne').mp (add_left_cancel h))

/-- Subdivision of a simple torus arc is additive in the mod-two ambient completion. -/
theorem torusArcGeneratedInAmbientCompletion_eq_add_of_subarc_split (x : Plane)
    {a b : Torus basis} (γ : Path a b) (hx : (x : Torus basis) = a) {K : ℝ≥0}
    (hγ : LipschitzWith K γ) (hInj : InjOn γ (Ioo (0 : I) 1)) (t : I) (ht : t ∈ Ioo (0 : I) 1) :
    letI := torusAmbientPolyhedralFlatGroup basis
    let F := liftTorusPath basis x γ hx
    let H := congrFun (liftTorusPath_lifts basis x γ hx)
    ∃ U V W : torusArcGeneratedOneChains basis,
      U.val = torusPathVectorMeasure x γ hx ∧
      V.val = torusPathVectorMeasure (F 0) (torusPathSubarc γ 0 t) (H 0) ∧
      W.val = torusPathVectorMeasure (F t) (torusPathSubarc γ t 1) (H t) ∧
      torusArcGeneratedInAmbientCompletion basis U = torusArcGeneratedInAmbientCompletion basis V +
        torusArcGeneratedInAmbientCompletion basis W := by
  let _ := torusAmbientPolyhedralFlatGroup basis
  intro F H
  let U : torusArcGeneratedOneChains basis :=
    ⟨_, .arc x hx hγ hInj (subset_univ _)⟩
  let V : torusArcGeneratedOneChains basis :=
    ⟨_, .arc (F 0) (H 0) (lipschitzWith_torusPathSubarc hγ 0 t) (injOn_torusPathSubarc hInj ht.1) (subset_univ _)⟩
  let W : torusArcGeneratedOneChains basis :=
    ⟨_, .arc (F t) (H t) (lipschitzWith_torusPathSubarc hγ t 1) (injOn_torusPathSubarc hInj ht.2) (subset_univ _)⟩
  refine ⟨U, V, W, rfl, rfl, rfl, ?_⟩
  have h : U = V + W := Subtype.ext ((torusPathVectorMeasure_subarc_unitInterval x γ hx).symm.trans
    (torusPathVectorMeasure_subarc_add x γ hx hγ 0 t 1))
  rw [h, map_add]

/-- Reversing a subarc preserves its mod-two ambient class. -/
theorem torusArcGeneratedInAmbientCompletion_eq_of_subarc_reverse (x : Plane)
    {a b : Torus basis} (γ : Path a b) (hx : (x : Torus basis) = a) {K : ℝ≥0}
    (hγ : LipschitzWith K γ) (s t : I) :
    letI := torusAmbientPolyhedralFlatGroup basis
    let F := liftTorusPath basis x γ hx
    let H := congrFun (liftTorusPath_lifts basis x γ hx)
    ∀ U V : torusArcGeneratedOneChains basis,
      U.val = torusPathVectorMeasure (F s) (torusPathSubarc γ s t) (H s) →
      V.val = torusPathVectorMeasure (F t) (torusPathSubarc γ t s) (H t) →
      torusArcGeneratedInAmbientCompletion basis U = torusArcGeneratedInAmbientCompletion basis V := by
  let _ := torusAmbientPolyhedralFlatGroup basis
  intro F H U V hU hV
  have h : U = -V := Subtype.ext (hU.trans ((torusPathVectorMeasure_subarc_reverse x γ hx hγ s t).trans
    (congrArg Neg.neg hV.symm)))
  rw [h, map_neg]
  let z := torusArcGeneratedInAmbientCompletion basis V
  change -z = z
  calc
    -z = -z + (z + z) := by rw [torusAmbientFlatChains_add_self z, add_zero]
    _ = z := by abel

end MinMax.FlatTorus
