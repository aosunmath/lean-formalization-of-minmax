import MinMax.FlatTorus.TorusLoopCurrent
import Mathlib.MeasureTheory.Integral.CurveIntegral.Basic
import Mathlib.Topology.Subpath

/-!
# Concatenation of Lipschitz torus paths

Concatenation doubles the speed on each half of the unit interval.  This file
records the resulting Lipschitz bound, proves that extended variation is
additive, and proves additivity of the oriented torus path vector measure when
the second lift starts at the endpoint of the first lift.
-/

namespace MinMax.FlatTorus

open MeasureTheory Set Topology unitInterval
open scoped ENNReal NNReal

variable {basis : LatticeBasis}

/-- Concatenating a `K`-Lipschitz path and an `L`-Lipschitz path gives a
`2 * max K L`-Lipschitz path. -/
theorem lipschitzWith_path_trans {X : Type*} [PseudoMetricSpace X] {a b c : X}
    (γ : Path a b) (δ : Path b c) {K L : ℝ≥0} (hγ : LipschitzWith K γ)
    (hδ : LipschitzWith L δ) : LipschitzWith (2 * max K L) (γ.trans δ) := by
  apply LipschitzWith.of_dist_le_mul
  have hforward (s t : I) (hst : (s : ℝ) ≤ t) :
      dist ((γ.trans δ) s) ((γ.trans δ) t) ≤
        ((2 * max K L : ℝ≥0) : ℝ) * dist s t := by
    by_cases hs : (s : ℝ) ≤ 1 / 2
    · by_cases ht : (t : ℝ) ≤ 1 / 2
      · rw [Path.trans_apply, Path.trans_apply, dite_eq_left hs, dite_eq_left ht]
        have H := hγ.dist_le_mul
          (⟨2 * (s : ℝ), (mul_pos_mem_iff zero_lt_two).2 ⟨s.2.1, hs⟩⟩ : I)
          (⟨2 * (t : ℝ), (mul_pos_mem_iff zero_lt_two).2 ⟨t.2.1, ht⟩⟩ : I)
        have hK : (K : ℝ) ≤ max (K : ℝ) (L : ℝ) := le_max_left _ _
        simp only [Subtype.dist_eq, Real.dist_eq] at H ⊢
        rw [abs_of_nonpos (by linarith : 2 * (s : ℝ) - 2 * t ≤ 0)] at H
        rw [abs_of_nonpos (by linarith : (s : ℝ) - t ≤ 0)]
        norm_num only [NNReal.coe_mul, NNReal.coe_ofNat, NNReal.coe_max] at H ⊢
        nlinarith
      · have ht' : 1 / 2 < (t : ℝ) := lt_of_not_ge ht
        calc
          dist ((γ.trans δ) s) ((γ.trans δ) t) ≤
              dist ((γ.trans δ) s) b + dist b ((γ.trans δ) t) := dist_triangle _ _ _
          _ = dist (γ ⟨2 * (s : ℝ), (mul_pos_mem_iff zero_lt_two).2 ⟨s.2.1, hs⟩⟩) (γ 1) +
              dist (δ 0) (δ ⟨2 * (t : ℝ) - 1,
                two_mul_sub_one_mem_iff.2 ⟨ht'.le, t.2.2⟩⟩) := by
                rw [Path.trans_apply, Path.trans_apply, dite_eq_left hs, dite_eq_right ht]
                simp
          _ ≤ (K : ℝ) * dist
                (⟨2 * (s : ℝ), (mul_pos_mem_iff zero_lt_two).2 ⟨s.2.1, hs⟩⟩ : I) 1 +
              (L : ℝ) * dist 0
                (⟨2 * (t : ℝ) - 1, two_mul_sub_one_mem_iff.2 ⟨ht'.le, t.2.2⟩⟩ : I) :=
                add_le_add (hγ.dist_le_mul _ _) (hδ.dist_le_mul _ _)
          _ ≤ ((2 * max K L : ℝ≥0) : ℝ) * dist s t := by
            have hK : (K : ℝ) ≤ max (K : ℝ) (L : ℝ) := le_max_left _ _
            have hL : (L : ℝ) ≤ max (K : ℝ) (L : ℝ) := le_max_right _ _
            simp only [Subtype.dist_eq, Real.dist_eq]
            rw [show ((1 : I) : ℝ) = 1 by rfl, show ((0 : I) : ℝ) = 0 by rfl]
            rw [abs_of_nonpos (by linarith : 2 * (s : ℝ) - 1 ≤ 0),
              abs_of_nonpos (by linarith : (0 : ℝ) - (2 * t - 1) ≤ 0),
              abs_of_nonpos (by linarith : (s : ℝ) - t ≤ 0)]
            norm_num only [NNReal.coe_mul, NNReal.coe_ofNat, NNReal.coe_max]
            nlinarith
    · have hs' : 1 / 2 < (s : ℝ) := lt_of_not_ge hs
      have ht' : 1 / 2 < (t : ℝ) := lt_of_lt_of_le hs' hst
      rw [Path.trans_apply, Path.trans_apply, dite_eq_right hs,
        dite_eq_right (not_le.mpr ht')]
      have H := hδ.dist_le_mul
        (⟨2 * (s : ℝ) - 1, two_mul_sub_one_mem_iff.2 ⟨hs'.le, s.2.2⟩⟩ : I)
        (⟨2 * (t : ℝ) - 1, two_mul_sub_one_mem_iff.2 ⟨ht'.le, t.2.2⟩⟩ : I)
      have hL : (L : ℝ) ≤ max (K : ℝ) (L : ℝ) := le_max_right _ _
      simp only [Subtype.dist_eq, Real.dist_eq] at H ⊢
      rw [abs_of_nonpos
        (by linarith : (2 * (s : ℝ) - 1) - (2 * t - 1) ≤ 0)] at H
      rw [abs_of_nonpos (by linarith : (s : ℝ) - t ≤ 0)]
      norm_num only [NNReal.coe_mul, NNReal.coe_ofNat, NNReal.coe_max] at H ⊢
      nlinarith
  intro s t
  rcases le_total (s : ℝ) (t : ℝ) with hst | hts
  · exact hforward s t hst
  · simpa only [dist_comm] using hforward t s hts

private theorem eVariationOn_path_subpath_of_le {X : Type*} [PseudoEMetricSpace X]
    {a b : X} (γ : Path a b) (s t : I) (hst : s ≤ t) :
    eVariationOn (γ.subpath s t) univ = eVariationOn γ (Icc s t) := by
  change eVariationOn (γ ∘ Icc.convexComb s t) univ = eVariationOn γ (Icc s t)
  rw [eVariationOn.comp_eq_of_monotoneOn]
  · rw [image_univ, Path.range_subpathAux, uIcc_of_le hst]
  · intro u _ v _ huv
    change (1 - (u : ℝ)) * s + u * t ≤ (1 - (v : ℝ)) * s + v * t
    have huv' : (u : ℝ) ≤ v := huv
    have hst' : (s : ℝ) ≤ t := hst
    nlinarith

/-- Extended variation, hence path length, is additive under concatenation. -/
theorem eVariationOn_path_trans {X : Type*} [PseudoEMetricSpace X] {a b c : X}
    (γ : Path a b) (δ : Path b c) :
    eVariationOn (γ.trans δ) univ = eVariationOn γ univ + eVariationOn δ univ := by
  let m : I := ⟨1 / 2, by norm_num⟩
  have hm : (γ.trans δ) m = b := by
    rw [Path.trans_apply, dite_eq_left (by simp [m])]
    have harg : (⟨2 * (m : ℝ), (mul_pos_mem_iff zero_lt_two).2 ⟨m.2.1,
        show (m : ℝ) ≤ 1 / 2 by simp [m]⟩⟩ : I) = 1 := by
      apply Subtype.ext
      norm_num [m]
    rw [harg]
    exact γ.target
  have hleft : (γ.trans δ).subpath 0 m = γ.cast (γ.trans δ).source hm := by
    apply Path.ext
    funext t
    change (γ.trans δ) (Icc.convexComb 0 m t) = γ t
    rw [Path.trans_apply, dite_eq_left]
    · congr 1
      apply Subtype.ext
      simp [Icc.convexComb, m]
      ring
    · simp [Icc.convexComb, m]
      exact t.2.2
  have hright : (γ.trans δ).subpath m 1 = δ.cast hm (γ.trans δ).target := by
    apply Path.ext
    funext t
    change (γ.trans δ) (Icc.convexComb m 1 t) = δ t
    by_cases ht : (t : ℝ) = 0
    · have : t = 0 := Subtype.ext ht
      subst t
      simpa [Icc.convexComb, m] using hm
    · rw [Path.trans_apply, dite_eq_right]
      · congr 1
        apply Subtype.ext
        simp [Icc.convexComb, m]
        ring
      · apply not_le.mpr
        have htp : 0 < (t : ℝ) := lt_of_le_of_ne t.2.1 (Ne.symm ht)
        change 1 / 2 < (1 - (t : ℝ)) * (1 / 2) + t * 1
        nlinarith
  have hsplit := eVariationOn.Icc_add_Icc (γ.trans δ) (s := univ)
    (a := (0 : I)) (b := m) (c := (1 : I)) (by norm_num [m])
      (by change (1 / 2 : ℝ) ≤ 1; norm_num) (mem_univ m)
  have h01 : Icc (0 : I) 1 = univ := by
    ext t
    exact iff_of_true ⟨t.2.1, t.2.2⟩ trivial
  simp only [univ_inter, h01] at hsplit
  have hvleft := eVariationOn_path_subpath_of_le (γ.trans δ) 0 m (by norm_num [m])
  have hvright := eVariationOn_path_subpath_of_le (γ.trans δ) m 1
    (by change (1 / 2 : ℝ) ≤ 1; norm_num)
  rw [← hvleft, ← hvright, hleft, hright] at hsplit
  exact hsplit.symm

private noncomputable def liftedPath (x : Plane) {a b : Torus basis} (γ : Path a b)
    (hx : (x : Torus basis) = a) : Path x (liftTorusPath basis x γ hx 1) where
  toContinuousMap := liftTorusPath basis x γ hx
  source' := liftTorusPath_zero basis x γ hx
  target' := rfl

@[simp] private theorem liftedPath_apply (x : Plane) {a b : Torus basis} (γ : Path a b)
    (hx : (x : Torus basis) = a) (t : I) :
    liftedPath (basis := basis) x γ hx t = liftTorusPath basis x γ hx t := rfl

private theorem liftedPath_trans (x : Plane) {a b c : Torus basis} (γ : Path a b)
    (δ : Path b c) (hx : (x : Torus basis) = a) :
    (liftedPath (basis := basis) x (γ.trans δ) hx).cast rfl
        (liftTorusPath_trans_one basis x γ δ hx).symm =
      (liftedPath (basis := basis) x γ hx).trans
        (liftedPath (basis := basis) (liftTorusPath basis x γ hx 1) δ
          (coe_liftTorusPath_one basis x γ hx)) := by
  apply Path.ext
  funext t
  let cov := (torusProjection_isAddQuotientCoveringMap basis).isCoveringMap
  let G := ((liftedPath (basis := basis) x γ hx).trans
    (liftedPath (basis := basis) (liftTorusPath basis x γ hx 1) δ
      (coe_liftTorusPath_one basis x γ hx))).toContinuousMap
  have hG : G = liftTorusPath basis x (γ.trans δ) hx := by
    apply (cov.eq_liftPath_iff' _).mpr
    constructor
    · funext u
      change (((liftedPath (basis := basis) x γ hx).trans
        (liftedPath (basis := basis) (liftTorusPath basis x γ hx 1) δ
          (coe_liftTorusPath_one basis x γ hx))) u : Plane) = (γ.trans δ) u
      rw [Path.trans_apply, Path.trans_apply]
      split_ifs
      · exact congrFun (liftTorusPath_lifts basis x γ hx) _
      · exact congrFun (liftTorusPath_lifts basis (liftTorusPath basis x γ hx 1) δ
          (coe_liftTorusPath_one basis x γ hx)) _
    · change (liftedPath (basis := basis) x γ hx).trans
        (liftedPath (basis := basis) (liftTorusPath basis x γ hx 1) δ
          (coe_liftTorusPath_one basis x γ hx)) 0 = x
      exact Path.source _
  change liftTorusPath basis x (γ.trans δ) hx t = G t
  exact congrArg (fun F : C(I, Plane) => F t) hG.symm

private noncomputable def torusSetOneForm (s : Set (Torus basis))
    (p : Plane) : Plane →L[ℝ] Plane := by
  classical
  exact if (p : Torus basis) ∈ s then ContinuousLinearMap.id ℝ Plane else 0

private theorem torusPathVectorMeasure_apply_eq_curveIntegral (x : Plane)
    {a b : Torus basis} (γ : Path a b) (hx : (x : Torus basis) = a) {K : ℝ≥0}
    (hγ : LipschitzWith K γ) {s : Set (Torus basis)} (hs : MeasurableSet s) :
    torusPathVectorMeasure x γ hx s =
      ∫ᶜ p in liftedPath (basis := basis) x γ hx,
        torusSetOneForm (basis := basis) s p := by
  have hF : LipschitzWith K (liftTorusPath basis x γ hx) :=
    lipschitzWith_liftTorusPath basis x γ hx hγ
  rw [torusPathVectorMeasure, VectorMeasure.map_apply _ γ.extend.continuous.measurable hs,
    withDensityᵥ_apply (integrable_planePathVelocity hF)
      (γ.extend.continuous.measurable hs)]
  rw [curveIntegral_eq_intervalIntegral_deriv]
  rw [intervalIntegral.integral_of_le zero_le_one]
  have hpre : MeasurableSet (γ.extend ⁻¹' s) := γ.extend.continuous.measurable hs
  rw [← integral_indicator hpre]
  change (∫ t, (γ.extend ⁻¹' s).indicator
      (planePathVelocity (liftTorusPath basis x γ hx)) t ∂(volume.restrict (Ioc 0 1))) =
    ∫ t, torusSetOneForm (basis := basis) s
      ((liftedPath (basis := basis) x γ hx).extend t)
      (deriv (liftedPath (basis := basis) x γ hx).extend t) ∂(volume.restrict (Ioc 0 1))
  apply integral_congr_ae
  apply (ae_restrict_iff' measurableSet_Ioc).2
  filter_upwards [ae_hasDerivAt_planePathVelocity hF] with t ht _
  have hderiv : deriv (liftedPath (basis := basis) x γ hx).extend t =
      planePathVelocity (liftTorusPath basis x γ hx) t := ht.deriv
  have hproj : ((liftedPath (basis := basis) x γ hx).extend t : Torus basis) =
      γ.extend t := by
    exact congrFun (liftTorusPath_lifts basis x γ hx) (projIcc 0 1 zero_le_one t)
  rw [hderiv]
  classical
  simp only [torusSetOneForm, hproj]
  by_cases h : γ.extend t ∈ s <;> simp [Set.indicator, h]

private theorem curveIntegrable_torusSetOneForm_liftedPath (x : Plane)
    {a b : Torus basis} (γ : Path a b) (hx : (x : Torus basis) = a) {K : ℝ≥0}
    (hγ : LipschitzWith K γ) {s : Set (Torus basis)} (hs : MeasurableSet s) :
    CurveIntegrable (torusSetOneForm (basis := basis) s)
      (liftedPath (basis := basis) x γ hx) := by
  have hF : LipschitzWith K (liftTorusPath basis x γ hx) :=
    lipschitzWith_liftTorusPath basis x γ hx hγ
  have hpre : MeasurableSet (γ.extend ⁻¹' s) := γ.extend.continuous.measurable hs
  have hInt : Integrable
      ((γ.extend ⁻¹' s).indicator (planePathVelocity (liftTorusPath basis x γ hx)))
      ((volume : Measure ℝ).restrict (Ioc 0 1)) := by
    exact (integrable_planePathVelocity hF).indicator hpre
  rw [CurveIntegrable]
  apply ((intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).2 hInt).congr_ae
  apply (ae_restrict_iff' measurableSet_Ioc).2
  filter_upwards [ae_hasDerivAt_planePathVelocity hF] with t ht hmem
  rw [curveIntegralFun_def]
  have htIcc : t ∈ Icc (0 : ℝ) 1 := by
    norm_num at hmem ⊢
    exact ⟨hmem.1.le, hmem.2⟩
  have hderiv : derivWithin (liftedPath (basis := basis) x γ hx).extend I t =
      planePathVelocity (liftTorusPath basis x γ hx) t :=
    ht.hasDerivWithinAt.derivWithin (uniqueDiffOn_Icc_zero_one.uniqueDiffWithinAt htIcc)
  have hproj : ((liftedPath (basis := basis) x γ hx).extend t : Torus basis) =
      γ.extend t := by
    exact congrFun (liftTorusPath_lifts basis x γ hx) (projIcc 0 1 zero_le_one t)
  rw [hderiv]
  classical
  simp only [torusSetOneForm, hproj]
  by_cases h : γ.extend t ∈ s <;> simp [Set.indicator, h]

/-- The oriented vector measure of a concatenated Lipschitz torus path is the
sum of the measures of its two pieces.  The lift of the second piece starts at
the endpoint of the lift of the first piece. -/
theorem torusPathVectorMeasure_trans (x : Plane) {a b c : Torus basis}
    (γ : Path a b) (δ : Path b c) (hx : (x : Torus basis) = a) {K L : ℝ≥0}
    (hγ : LipschitzWith K γ) (hδ : LipschitzWith L δ) :
    torusPathVectorMeasure x (γ.trans δ) hx =
      torusPathVectorMeasure x γ hx +
        torusPathVectorMeasure (liftTorusPath basis x γ hx 1) δ
          (coe_liftTorusPath_one basis x γ hx) := by
  apply VectorMeasure.ext
  intro s hs
  change torusPathVectorMeasure x (γ.trans δ) hx s =
    torusPathVectorMeasure x γ hx s +
      torusPathVectorMeasure (liftTorusPath basis x γ hx 1) δ
        (coe_liftTorusPath_one basis x γ hx) s
  rw [torusPathVectorMeasure_apply_eq_curveIntegral x (γ.trans δ) hx
      (lipschitzWith_path_trans γ δ hγ hδ) hs,
    torusPathVectorMeasure_apply_eq_curveIntegral x γ hx hγ hs,
    torusPathVectorMeasure_apply_eq_curveIntegral (liftTorusPath basis x γ hx 1) δ
      (coe_liftTorusPath_one basis x γ hx) hδ hs]
  let ω := torusSetOneForm (basis := basis) s
  calc
    (∫ᶜ p in liftedPath (basis := basis) x (γ.trans δ) hx, ω p) =
        ∫ᶜ p in (liftedPath (basis := basis) x (γ.trans δ) hx).cast rfl
          (liftTorusPath_trans_one basis x γ δ hx).symm, ω p := by
            rw [curveIntegral_cast]
    _ = ∫ᶜ p in (liftedPath (basis := basis) x γ hx).trans
          (liftedPath (basis := basis) (liftTorusPath basis x γ hx 1) δ
            (coe_liftTorusPath_one basis x γ hx)), ω p := by
          rw [liftedPath_trans]
    _ = (∫ᶜ p in liftedPath (basis := basis) x γ hx, ω p) +
        ∫ᶜ p in liftedPath (basis := basis) (liftTorusPath basis x γ hx 1) δ
          (coe_liftTorusPath_one basis x γ hx), ω p :=
      curveIntegral_trans
        (curveIntegrable_torusSetOneForm_liftedPath x γ hx hγ hs)
        (curveIntegrable_torusSetOneForm_liftedPath
          (liftTorusPath basis x γ hx 1) δ (coe_liftTorusPath_one basis x γ hx) hδ hs)

end MinMax.FlatTorus
