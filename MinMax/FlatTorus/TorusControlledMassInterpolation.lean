import MinMax.FlatTorus.TorusDiscreteInterpolation
import MinMax.FlatTorus.TorusMassPathGluing
import MinMax.FlatTorus.TorusSmallSquareCover

/-!
# Controlled mass interpolation between two torus indicators

Localized discrete splice chains can be turned into continuous paths as
soon as one uniform square scale works for their modifications.
-/

namespace MinMax.FlatTorus

open Filter MeasureTheory Metric Set
open scoped ENNReal

variable {basis : LatticeBasis}

/-- Every two finite-perimeter torus indicator classes are joined by a
mass-continuous path. -/
theorem pathConnectedSpace_torusIndicatorMassMetric (basis : LatticeBasis) :
    letI := torusIndicatorMassMetric (basis := basis)
    PathConnectedSpace (FinitePerimeterIndicatorClass basis) := by
  let _ := torusIndicatorMassMetric (basis := basis)
  obtain ⟨R, hR, hUniform⟩ := exists_uniform_torusMass_dyadicSquare_paths basis
  let r := R / 4
  have hr : 0 < r := by dsimp [r]; positivity
  have hSmall : 2 * r < R := by dsimp [r]; linarith
  obtain ⟨s, hs⟩ := exists_finite_torusDyadicSquare_cover basis hr
  apply torusMass_pathConnected_of_square_paths r s hs
  intro o _ u
  obtain ⟨U, hUfin, hU⟩ := (torusAreaDensityPerimeter_ne_top_iff u.val.val).mp u.property
  let _ := hUfin
  obtain ⟨z, hz, γ, _⟩ := hUniform r hr hSmall u.val U hU o
  exact ⟨z, hz, ⟨γ⟩⟩

/-- At any scale with uniform square paths, each jump in the localized
discrete construction can be interpolated through the same perimeter and
flat sublevel, with one additional interface allowance. -/
theorem exists_indicatorMassPath_of_small_mismatch_of_square_paths {r ε : ℝ}
    (hr : 0 < r) (hε : 0 < ε) :
    letI := torusIndicatorMassMetric (basis := basis)
    (∀ (d : IndicatorFilling (latticeArea basis)) (D : VectorMeasure (Torus basis) Plane),
      ∀ [IsFiniteMeasure D.variation],
        (∀ ω : SmoothTorusOneForm basis, areaDensityBoundary ω.val ω.property d.val =
          vectorMeasureOneFormEval D ω.val) →
        ∀ o : Plane, ∃ z : FinitePerimeterIndicatorClass basis,
          z.val = IndicatorFilling.project (latticeArea basis) (torusDyadicPrefixFilling d o (2 * r) 0 1) ∧
          ∃ γ : Path (finitePerimeterIndicatorClass (emptyFinitePerimeterFilling basis)) z,
            ∀ t, torusFinitePerimeterClassPerimeter (γ t) ≤
              D.variation.real univ + (2 * planarBoxRestrictionConstant) * (3 * (2 * r))) →
    ∃ η > 0, η ≤ ε ∧ ∀ (f g : FinitePerimeterFilling basis) (U V : VectorMeasure (Torus basis) Plane),
      ∀ [IsFiniteMeasure U.variation] [IsFiniteMeasure V.variation],
        (∀ ω : SmoothTorusOneForm basis, areaDensityBoundary ω.val ω.property f.val.val =
          vectorMeasureOneFormEval U ω.val) →
        (∀ ω : SmoothTorusOneForm basis, areaDensityBoundary ω.val ω.property g.val.val =
          vectorMeasureOneFormEval V ω.val) →
        (∀ x, U.variation (ball x r) ≤ ENNReal.ofReal (ε / 4)) →
        (∀ x, V.variation (ball x r) ≤ ENNReal.ofReal (ε / 4)) →
        (∫ x, |g.val.val x - f.val.val x| ∂latticeArea basis) < η →
        let J := (2 * planarBoxRestrictionConstant) * (3 * (2 * r))
        let K := max 1 (torusFillingPoincareConstant basis)
        ∃ γ : Path (finitePerimeterIndicatorClass f) (finitePerimeterIndicatorClass g),
          ∀ t, torusFinitePerimeterClassPerimeter (γ t) ≤
              max (U.variation.real univ) (V.variation.real univ) + 2 * ε + J ∧
            torusIndicatorFlatDist (γ t).val (finitePerimeterIndicatorClass f).val ≤ η + K * (ε + J) := by
  classical
  let _ := torusIndicatorMassMetric (basis := basis)
  let _ := torusIndicatorFlatMetric (basis := basis)
  intro hSquarePaths
  obtain ⟨η, hη, hηLe, hLocalized⟩ := exists_indicatorSpliceChain_of_small_mismatch_localized (basis := basis) hr hε
  refine ⟨η, hη, hηLe, fun f g U V hUfin hVfin hU hV hUBall hVBall hMismatch => ?_⟩
  let J := (2 * planarBoxRestrictionConstant) * (3 * (2 * r))
  let K := max 1 (torusFillingPoincareConstant basis)
  let M := max (U.variation.real univ) (V.variation.real univ)
  let a := finitePerimeterIndicatorClass f
  let S := {z : FinitePerimeterIndicatorClass basis | torusFinitePerimeterClassPerimeter z ≤ M + 2 * ε + J ∧
    torusIndicatorFlatDist z.val a.val ≤ η + K * (ε + J)}
  have hJ : 0 ≤ J := by
    exact mul_nonneg (mul_nonneg two_pos.le planarBoxRestrictionConstant_nonneg) (by positivity)
  have hK : 0 ≤ K := zero_le_one.trans (le_max_left _ _)
  let F (p : IndicatorFilling (latticeArea basis)) : FinitePerimeterIndicatorClass basis :=
    if hp : torusAreaDensityPerimeter p.val ≠ ∞ then finitePerimeterIndicatorClass ⟨p, hp⟩ else a
  have hF (p : FinitePerimeterFilling basis) : F p.val = finitePerimeterIndicatorClass p := by
    simp only [F, dite_eq_left p.property, Subtype.coe_eta]
  have ha : a ∈ S := by
    refine ⟨?_, ?_⟩
    · change (torusAreaDensityPerimeter f.val.val).toReal ≤ M + 2 * ε + J
      rw [torusAreaDensityPerimeter_eq_variation_univ f.val.val U hU]
      have h := le_max_left (U.variation.real univ) (V.variation.real univ)
      change U.variation.real univ ≤ _
      linarith
    · change dist a.val a.val ≤ η + K * (ε + J)
      rw [dist_self]
      positivity
  have hLift (p q : IndicatorFilling (latticeArea basis))
      (hp : torusAreaDensityPerimeter p.val ≤ ENNReal.ofReal (M + ε))
      (hq : torusAreaDensityPerimeter q.val ≤ ENNReal.ofReal (M + ε))
      (hJump : torusAreaDensityPerimeter (densityParity (q.val - p.val)) ≤ ENNReal.ofReal ε)
      (hNear : ‖p.val - f.val.val‖ < η)
      (hSupport : ∃ x, ∀ᵐ y ∂latticeArea basis, y ∉ ball x r → p.val y = q.val y) :
      JoinedIn S (F p) (F q) := by
    let p' : FinitePerimeterFilling basis := ⟨p, ne_top_of_le_ne_top ENNReal.ofReal_ne_top hp⟩
    let q' : FinitePerimeterFilling basis := ⟨q, ne_top_of_le_ne_top ENNReal.ofReal_ne_top hq⟩
    rw [show F p = finitePerimeterIndicatorClass p' from hF p',
      show F q = finitePerimeterIndicatorClass q' from hF q']
    obtain ⟨x, hx⟩ := hSupport
    obtain ⟨o, ho⟩ := exists_ball_subset_torusDyadicSquare x r
    let d := torusFillingSymmetricDifference q p
    obtain ⟨D, hDfin, hD⟩ := (torusAreaDensityPerimeter_ne_top_iff d.val).mp
      (ne_top_of_le_ne_top ENNReal.ofReal_ne_top hJump)
    let _ := hDfin
    have hDmass : D.variation.real univ ≤ ε := by
      have h := torusAreaDensityPerimeter_eq_variation_univ d.val D hD
      change torusAreaDensityPerimeter d.val ≤ ENNReal.ofReal ε at hJump
      rw [h] at hJump
      simpa only [Measure.real_def, ENNReal.toReal_ofReal hε.le] using ENNReal.toReal_mono ENNReal.ofReal_ne_top hJump
    obtain ⟨z, hz, γ, hγ⟩ := hSquarePaths d D hD o
    obtain ⟨γ', hγ'⟩ := exists_torusMass_path_of_square_difference p' q' o (by positivity : 0 ≤ 2 * r)
      (hx.mono fun _ hy hOut => hy (fun hm => hOut (ho hm))) (ε + J)
      ⟨z, hz, γ, fun t => (hγ t).trans (add_le_add hDmass le_rfl)⟩
    refine ⟨γ', fun t => ⟨?_, ?_⟩⟩
    · have hP := (abs_le.mp (abs_classPerimeter_sub_le_massDist (γ' t) (finitePerimeterIndicatorClass p'))).2
      have hp' : torusFinitePerimeterClassPerimeter (finitePerimeterIndicatorClass p') ≤ M + ε := by
        have hM : 0 ≤ M + ε := add_nonneg (measureReal_nonneg.trans (le_max_left _ _)) hε.le
        simpa only [torusFinitePerimeterClassPerimeter, finitePerimeterIndicatorClass,
          torusIndicatorClassPerimeter_project, ENNReal.toReal_ofReal hM] using ENNReal.toReal_mono ENNReal.ofReal_ne_top hp
      have hd : torusIndicatorMassDist (γ' t) (finitePerimeterIndicatorClass p') ≤ ε + J := by
        change dist (γ' t) (finitePerimeterIndicatorClass p') ≤ ε + J
        rw [dist_comm]
        exact hγ' t
      linarith
    · have hFlatP : torusIndicatorFlatDist (finitePerimeterIndicatorClass p').val a.val ≤ η := by
        change torusIndicatorFlatDist (IndicatorFilling.project _ p) (IndicatorFilling.project _ f.val) ≤ η
        rw [torusIndicatorFlatDist_project]
        exact ((torusFillingFlatCost_comparison p f.val).1.trans (min_le_left _ _)).trans hNear.le
      have hFlatStep : torusIndicatorFlatDist (γ' t).val (finitePerimeterIndicatorClass p').val ≤ K * (ε + J) := by
        have hd : torusIndicatorMassDist (γ' t) (finitePerimeterIndicatorClass p') ≤ ε + J := by
          change dist (γ' t) (finitePerimeterIndicatorClass p') ≤ ε + J
          rw [dist_comm]
          exact hγ' t
        have hNonneg : 0 ≤ torusIndicatorMassDist (γ' t) (finitePerimeterIndicatorClass p') :=
          (dist_nonneg : 0 ≤ dist (γ' t) (finitePerimeterIndicatorClass p'))
        exact (torusIndicatorFlatDist_le_massDist _ _).trans
          (mul_le_mul (le_max_right _ _) hd hNonneg hK)
      change dist (γ' t).val a.val ≤ η + K * (ε + J)
      rw [add_comm]
      exact (dist_triangle _ (finitePerimeterIndicatorClass p').val _).trans (add_le_add hFlatStep hFlatP)
  have hChain := hLocalized f.val g.val U V hU hV hUBall hVBall hMismatch
  have hJoin : JoinedIn S (F f.val) (F g.val) := by
    generalize hg : g.val = g₀ at hChain ⊢
    clear hg
    induction hChain with
    | refl => rw [hF f]; exact JoinedIn.refl ha
    | tail _ hStep ih =>
        obtain ⟨hp, hq, hJump, hNear, _, hSupport⟩ := hStep
        exact ih.trans (hLift _ _ hp hq hJump hNear hSupport)
  rw [hF f, hF g] at hJoin
  exact hJoin

/-- At a sufficiently small no-concentration scale, close oriented
fillings can be joined with any prescribed positive perimeter and flat tolerance. -/
theorem exists_indicatorMassPath_of_small_mismatch_at_scale {τ : ℝ} (hτ : 0 < τ) :
    letI := torusIndicatorMassMetric (basis := basis)
    ∃ rMax ε : ℝ, 0 < rMax ∧ 0 < ε ∧ ∀ r : ℝ, 0 < r → r ≤ rMax → ∃ η > 0,
      ∀ (f g : FinitePerimeterFilling basis) (U V : VectorMeasure (Torus basis) Plane),
      ∀ [IsFiniteMeasure U.variation] [IsFiniteMeasure V.variation],
        (∀ ω : SmoothTorusOneForm basis, areaDensityBoundary ω.val ω.property f.val.val =
          vectorMeasureOneFormEval U ω.val) →
        (∀ ω : SmoothTorusOneForm basis, areaDensityBoundary ω.val ω.property g.val.val =
          vectorMeasureOneFormEval V ω.val) →
        (∀ x, U.variation (ball x r) ≤ ENNReal.ofReal (ε / 4)) →
        (∀ x, V.variation (ball x r) ≤ ENNReal.ofReal (ε / 4)) →
        (∫ x, |g.val.val x - f.val.val x| ∂latticeArea basis) < η →
        ∃ γ : Path (finitePerimeterIndicatorClass f) (finitePerimeterIndicatorClass g),
          ∀ t, torusFinitePerimeterClassPerimeter (γ t) ≤
              max (U.variation.real univ) (V.variation.real univ) + τ ∧
            torusIndicatorFlatDist (γ t).val (finitePerimeterIndicatorClass f).val ≤ τ := by
  let _ := torusIndicatorMassMetric (basis := basis)
  obtain ⟨R, hR, hUniform⟩ := exists_uniform_torusMass_dyadicSquare_paths basis
  let K := max 1 (torusFillingPoincareConstant basis)
  let C := (2 * planarBoxRestrictionConstant) * 6
  let ε := τ / (4 * K)
  let rMax := min (R / 8) (ε / (1 + C))
  have hK : 1 ≤ K := le_max_left _ _
  have hC : 0 ≤ C := mul_nonneg (mul_nonneg two_pos.le planarBoxRestrictionConstant_nonneg) (by norm_num)
  have hε : 0 < ε := by dsimp [ε]; positivity
  have hrMax : 0 < rMax := lt_min (div_pos hR (by norm_num)) (div_pos hε (by linarith))
  refine ⟨rMax, ε, hrMax, hε, fun r hr hrLe => ?_⟩
  have hSmall : 2 * (2 * r) < R := by
    have h : r ≤ R / 8 := hrLe.trans (min_le_left _ _)
    linarith
  have hJ : (2 * planarBoxRestrictionConstant) * (3 * (2 * r)) ≤ ε := by
    have h : r ≤ ε / (1 + C) := hrLe.trans (min_le_right _ _)
    have h' := (le_div_iff₀ (by linarith : 0 < (1 : ℝ) + C)).mp h
    have hEq : (2 * planarBoxRestrictionConstant) * (3 * (2 * r)) = r * C := by dsimp [C]; ring
    rw [hEq]
    linarith
  have hMul : K * ε = τ / 4 := by
    have hK0 : K ≠ 0 := by linarith
    dsimp only [ε]
    field_simp
  have hLe : ε ≤ K * ε := by simpa only [one_mul] using mul_le_mul_of_nonneg_right hK hε.le
  obtain ⟨η, hη, hηLe, hPath⟩ := exists_indicatorMassPath_of_small_mismatch_of_square_paths
    (basis := basis) hr hε (fun d D _ hD o => by
      obtain ⟨z, hz, γ, hγ, _⟩ := hUniform (2 * r) (by positivity) hSmall d D hD o
      exact ⟨z, hz, γ, fun t => (hγ t).trans (add_le_add (measureReal_mono (subset_univ _) (measure_ne_top _ _)) le_rfl)⟩)
  refine ⟨η, hη, fun f g U V _ _ hU hV hUb hVb hMismatch => ?_⟩
  obtain ⟨γ, hγ⟩ := hPath f g U V hU hV hUb hVb hMismatch
  refine ⟨γ, fun t => ⟨?_, ?_⟩⟩
  · have h := (hγ t).1
    linarith
  · have h := (hγ t).2
    have hMul' := mul_le_mul_of_nonneg_left hJ (by linarith : 0 ≤ K)
    change torusIndicatorFlatDist (γ t).val (finitePerimeterIndicatorClass f).val ≤
      η + K * (ε + (2 * planarBoxRestrictionConstant) * (3 * (2 * r))) at h
    rw [mul_add] at h
    linarith

/-- At a fixed no-concentration scale, flat-close classes are joined by a
mass-continuous path with arbitrarily small perimeter excess and flat motion. -/
theorem exists_indicatorMassPath_of_small_flatDist_at_scale {τ : ℝ} (hτ : 0 < τ) :
    letI := torusIndicatorMassMetric (basis := basis)
    ∃ rMax ε : ℝ, 0 < rMax ∧ 0 < ε ∧ ∀ r : ℝ, 0 < r → r ≤ rMax → ∃ η > 0,
      ∀ (f g : FinitePerimeterFilling basis) (U V : VectorMeasure (Torus basis) Plane),
      ∀ [IsFiniteMeasure U.variation] [IsFiniteMeasure V.variation],
        (∀ ω : SmoothTorusOneForm basis, areaDensityBoundary ω.val ω.property f.val.val =
          vectorMeasureOneFormEval U ω.val) →
        (∀ ω : SmoothTorusOneForm basis, areaDensityBoundary ω.val ω.property g.val.val =
          vectorMeasureOneFormEval V ω.val) →
        (∀ x, U.variation (ball x r) ≤ ENNReal.ofReal (ε / 4)) →
        (∀ x, V.variation (ball x r) ≤ ENNReal.ofReal (ε / 4)) →
        torusIndicatorFlatDist (finitePerimeterIndicatorClass f).val (finitePerimeterIndicatorClass g).val < η →
        ∃ γ : Path (finitePerimeterIndicatorClass f) (finitePerimeterIndicatorClass g),
          ∀ t, torusFinitePerimeterClassPerimeter (γ t) ≤
              max (U.variation.real univ) (V.variation.real univ) + τ ∧
            torusIndicatorFlatDist (γ t).val (finitePerimeterIndicatorClass f).val ≤ τ := by
  let _ := torusIndicatorMassMetric (basis := basis)
  obtain ⟨rMax, ε, hrMax, hε, hPaths⟩ := exists_indicatorMassPath_of_small_mismatch_at_scale (basis := basis) hτ
  refine ⟨rMax, ε, hrMax, hε, fun r hr hrLe => ?_⟩
  obtain ⟨η, hη, hPath⟩ := hPaths r hr hrLe
  let K := max 1 (torusFillingPoincareConstant basis)
  have hK : 0 < K := zero_lt_one.trans_le (le_max_left _ _)
  refine ⟨η / K, div_pos hη hK, fun f g U V _ _ hU hV hUb hVb hFlat => ?_⟩
  change torusFillingFlatCost f.val g.val < η / K at hFlat
  have hNear := (torusFillingFlatCost_comparison f.val g.val).2.trans_lt
    ((mul_comm K (torusFillingFlatCost f.val g.val)).trans_lt ((lt_div_iff₀ hK).mp hFlat))
  have hMismatch (q : IndicatorFilling (latticeArea basis)) (h : ‖f.val.val - q.val‖ < η) :
      (∫ x, |q.val x - f.val.val x| ∂latticeArea basis) < η := by
    rw [norm_sub_rev, L1.norm_eq_integral_norm] at h
    refine (integral_congr_ae ((Lp.coeFn_sub q.val f.val.val).mono ?_)).symm.trans_lt h
    intro x hx
    rw [hx, Pi.sub_apply, Real.norm_eq_abs]
  rcases min_lt_iff.mp hNear with h | h
  · exact hPath f g U V hU hV hUb hVb (hMismatch g.val h)
  · let b := IndicatorFilling.complement (latticeArea basis) g.val
    let g' : FinitePerimeterFilling basis := ⟨b, by
      change torusAreaDensityPerimeter b.val ≠ ∞
      rw [show torusAreaDensityPerimeter b.val = torusAreaDensityPerimeter g.val.val from
        torusAreaDensityPerimeter_complement g.val]
      exact g.property⟩
    let _ : IsFiniteMeasure (-V).variation := by rw [VectorMeasure.variation_neg]; infer_instance
    have hV' (ω : SmoothTorusOneForm basis) : areaDensityBoundary ω.val ω.property g'.val.val =
        vectorMeasureOneFormEval (-V) ω.val := by
      change areaDensityBoundary ω.val ω.property b.val = _
      rw [areaDensityBoundary_complement, vectorMeasureOneFormEval_neg, hV ω]
    have hVb' (x : Torus basis) : (-V).variation (ball x r) ≤ ENNReal.ofReal (ε / 4) := by
      rw [VectorMeasure.variation_neg]
      exact hVb x
    have hEq : finitePerimeterIndicatorClass g = finitePerimeterIndicatorClass g' := by
      apply FinitePerimeterIndicatorClass.ext
      exact ((IndicatorFilling.project_eq_iff (latticeArea basis)).mpr (Or.inr rfl)).symm
    obtain ⟨γ, hγ⟩ := hPath f g' U (-V) hU hV' hUb hVb' (hMismatch b h)
    refine ⟨γ.cast rfl hEq, fun t => ?_⟩
    simpa only [Path.cast_coe, VectorMeasure.variation_neg] using hγ t

/-- There is a no-concentration scale at which the pairwise path estimate applies. -/
theorem exists_indicatorMassPath_of_small_mismatch {τ : ℝ} (hτ : 0 < τ) :
    letI := torusIndicatorMassMetric (basis := basis)
    ∃ r ε η : ℝ, 0 < r ∧ 0 < ε ∧ 0 < η ∧
      ∀ (f g : FinitePerimeterFilling basis) (U V : VectorMeasure (Torus basis) Plane),
      ∀ [IsFiniteMeasure U.variation] [IsFiniteMeasure V.variation],
        (∀ ω : SmoothTorusOneForm basis, areaDensityBoundary ω.val ω.property f.val.val =
          vectorMeasureOneFormEval U ω.val) →
        (∀ ω : SmoothTorusOneForm basis, areaDensityBoundary ω.val ω.property g.val.val =
          vectorMeasureOneFormEval V ω.val) →
        (∀ x, U.variation (ball x r) ≤ ENNReal.ofReal (ε / 4)) →
        (∀ x, V.variation (ball x r) ≤ ENNReal.ofReal (ε / 4)) →
        (∫ x, |g.val.val x - f.val.val x| ∂latticeArea basis) < η →
        ∃ γ : Path (finitePerimeterIndicatorClass f) (finitePerimeterIndicatorClass g),
          ∀ t, torusFinitePerimeterClassPerimeter (γ t) ≤
              max (U.variation.real univ) (V.variation.real univ) + τ ∧
            torusIndicatorFlatDist (γ t).val (finitePerimeterIndicatorClass f).val ≤ τ := by
  let _ := torusIndicatorMassMetric (basis := basis)
  obtain ⟨r, ε, hr, hε, h⟩ := exists_indicatorMassPath_of_small_mismatch_at_scale (basis := basis) hτ
  obtain ⟨η, hη, hPath⟩ := h r hr le_rfl
  exact ⟨r, ε, η, hr, hε, hη, hPath⟩

/-- There is a no-concentration scale at which the pairwise path estimate applies. -/
theorem exists_indicatorMassPath_of_small_flatDist {τ : ℝ} (hτ : 0 < τ) :
    letI := torusIndicatorMassMetric (basis := basis)
    ∃ r ε η : ℝ, 0 < r ∧ 0 < ε ∧ 0 < η ∧
      ∀ (f g : FinitePerimeterFilling basis) (U V : VectorMeasure (Torus basis) Plane),
      ∀ [IsFiniteMeasure U.variation] [IsFiniteMeasure V.variation],
        (∀ ω : SmoothTorusOneForm basis, areaDensityBoundary ω.val ω.property f.val.val =
          vectorMeasureOneFormEval U ω.val) →
        (∀ ω : SmoothTorusOneForm basis, areaDensityBoundary ω.val ω.property g.val.val =
          vectorMeasureOneFormEval V ω.val) →
        (∀ x, U.variation (ball x r) ≤ ENNReal.ofReal (ε / 4)) →
        (∀ x, V.variation (ball x r) ≤ ENNReal.ofReal (ε / 4)) →
        torusIndicatorFlatDist (finitePerimeterIndicatorClass f).val (finitePerimeterIndicatorClass g).val < η →
        ∃ γ : Path (finitePerimeterIndicatorClass f) (finitePerimeterIndicatorClass g),
          ∀ t, torusFinitePerimeterClassPerimeter (γ t) ≤
              max (U.variation.real univ) (V.variation.real univ) + τ ∧
            torusIndicatorFlatDist (γ t).val (finitePerimeterIndicatorClass f).val ≤ τ := by
  let _ := torusIndicatorMassMetric (basis := basis)
  obtain ⟨r, ε, hr, hε, h⟩ := exists_indicatorMassPath_of_small_flatDist_at_scale (basis := basis) hτ
  obtain ⟨η, hη, hPath⟩ := h r hr le_rfl
  exact ⟨r, ε, η, hr, hε, hη, hPath⟩

end MinMax.FlatTorus
