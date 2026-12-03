import MinMax.FlatTorus.TorusFlatConvergence
import MinMax.FlatTorus.TorusIntegerDensityAmbientBoundary
import MinMax.FlatTorus.TorusIntegerDensityRectifiableBoundary

/-!
# The oriented integral flat norm on rectifiable torus currents

The admissible flat decompositions have an integer rectifiable residual
and an almost-everywhere integer `L¹` density. The
resulting infimum separates currents and convergence to zero supplies
decompositions that imply convergence on every smooth periodic one-form.
-/

namespace MinMax.FlatTorus

open Filter MeasureTheory Set Topology
open scoped ENNReal

variable {basis : LatticeBasis}

attribute [local instance] torusAmbientPolyhedralFlatGroup

/-- Admissible masses for the oriented integral flat norm. -/
def torusOrientedRectifiableFlatCosts
    (U : torusIntegerRectifiableOneMeasures basis) : Set ℝ :=
  {c | ∃ (R : torusIntegerRectifiableOneMeasures basis)
      (u : torusIntegerAreaDensities basis),
    (∀ ω : SmoothTorusOneForm basis,
      vectorMeasureOneFormEval U.val ω.val = vectorMeasureOneFormEval R.val ω.val +
        areaDensityBoundary ω.val ω.property u.val) ∧
    c = R.val.variation.real univ + ‖u.val‖}

/-- The infimum of residual mass plus integral filling mass. -/
noncomputable def torusOrientedRectifiableFlatNorm
    (U : torusIntegerRectifiableOneMeasures basis) : ℝ :=
  sInf (torusOrientedRectifiableFlatCosts U)

private theorem self_cost_mem (U : torusIntegerRectifiableOneMeasures basis) :
    U.val.variation.real univ ∈ torusOrientedRectifiableFlatCosts U := by
  refine ⟨U, 0, fun ω => ?_, ?_⟩
  · simp
  · simp

private theorem flatCosts_nonempty (U : torusIntegerRectifiableOneMeasures basis) :
    (torusOrientedRectifiableFlatCosts U).Nonempty :=
  ⟨_, self_cost_mem U⟩

private theorem flatCost_nonneg {U : torusIntegerRectifiableOneMeasures basis}
    {c : ℝ} (hc : c ∈ torusOrientedRectifiableFlatCosts U) : 0 ≤ c := by
  obtain ⟨R, u, _, rfl⟩ := hc
  exact add_nonneg measureReal_nonneg (norm_nonneg _)

private theorem flatCosts_bddBelow (U : torusIntegerRectifiableOneMeasures basis) :
    BddBelow (torusOrientedRectifiableFlatCosts U) :=
  ⟨0, fun _ hc => flatCost_nonneg hc⟩

theorem torusOrientedRectifiableFlatNorm_le_cost
    (U : torusIntegerRectifiableOneMeasures basis) {c : ℝ}
    (hc : c ∈ torusOrientedRectifiableFlatCosts U) : torusOrientedRectifiableFlatNorm U ≤ c :=
  csInf_le (flatCosts_bddBelow U) hc

/-- The oriented integral flat norm is nonnegative. -/
theorem torusOrientedRectifiableFlatNorm_nonneg
    (U : torusIntegerRectifiableOneMeasures basis) :
    0 ≤ torusOrientedRectifiableFlatNorm U :=
  le_csInf (flatCosts_nonempty U) fun _ hc => flatCost_nonneg hc

/-- The oriented integral flat norm vanishes at zero. -/
@[simp] theorem torusOrientedRectifiableFlatNorm_zero (basis : LatticeBasis) :
    torusOrientedRectifiableFlatNorm (0 : torusIntegerRectifiableOneMeasures basis) = 0 := by
  have hmem : (0 : ℝ) ∈ torusOrientedRectifiableFlatCosts
      (0 : torusIntegerRectifiableOneMeasures basis) := by
    simpa using self_cost_mem (0 : torusIntegerRectifiableOneMeasures basis)
  exact le_antisymm (csInf_le (flatCosts_bddBelow 0) hmem)
    (torusOrientedRectifiableFlatNorm_nonneg 0)

/-- Every positive error admits an oriented flat decomposition within that
error of the infimum. -/
theorem exists_orientedRectifiableFlat_decomposition_lt
    (U : torusIntegerRectifiableOneMeasures basis) {ε : ℝ} (hε : 0 < ε) :
    ∃ (R : torusIntegerRectifiableOneMeasures basis)
      (u : torusIntegerAreaDensities basis),
      (∀ ω : SmoothTorusOneForm basis,
        vectorMeasureOneFormEval U.val ω.val = vectorMeasureOneFormEval R.val ω.val +
          areaDensityBoundary ω.val ω.property u.val) ∧
      R.val.variation.real univ + ‖u.val‖ < torusOrientedRectifiableFlatNorm U + ε := by
  obtain ⟨c, hc, hcε⟩ := exists_lt_of_csInf_lt (flatCosts_nonempty U)
    (lt_add_of_pos_right (torusOrientedRectifiableFlatNorm U) hε)
  obtain ⟨R, u, hEval, rfl⟩ := hc
  exact ⟨R, u, hEval, hcε⟩

private theorem flatCosts_neg {U : torusIntegerRectifiableOneMeasures basis}
    {c : ℝ} (hc : c ∈ torusOrientedRectifiableFlatCosts U) :
    c ∈ torusOrientedRectifiableFlatCosts (-U) := by
  obtain ⟨R, u, hEval, rfl⟩ := hc
  refine ⟨-R, -u, fun ω => ?_, ?_⟩
  · change vectorMeasureOneFormEval (-U.val) ω.val =
      vectorMeasureOneFormEval (-R.val) ω.val +
        areaDensityBoundary ω.val ω.property (-u.val)
    rw [vectorMeasureOneFormEval_neg, hEval ω, vectorMeasureOneFormEval_neg,
      map_neg, neg_add]
  · change R.val.variation.real univ + ‖u.val‖ =
      (-R.val).variation.real univ + ‖-u.val‖
    rw [VectorMeasure.variation_neg, norm_neg]

/-- Negation preserves the oriented integral flat norm. -/
@[simp] theorem torusOrientedRectifiableFlatNorm_neg
    (U : torusIntegerRectifiableOneMeasures basis) :
    torusOrientedRectifiableFlatNorm (-U) = torusOrientedRectifiableFlatNorm U := by
  apply congrArg sInf
  apply Set.Subset.antisymm
  · intro c hc
    simpa only [neg_neg] using flatCosts_neg hc
  · exact fun _ hc => flatCosts_neg hc

private theorem exists_flatCosts_add_le
    {U V : torusIntegerRectifiableOneMeasures basis} {c d : ℝ}
    (hc : c ∈ torusOrientedRectifiableFlatCosts U)
    (hd : d ∈ torusOrientedRectifiableFlatCosts V) :
    ∃ e ∈ torusOrientedRectifiableFlatCosts (U + V), e ≤ c + d := by
  obtain ⟨R, u, hR, rfl⟩ := hc
  obtain ⟨S, v, hS, rfl⟩ := hd
  refine ⟨(R + S).val.variation.real univ + ‖(u + v).val‖, ⟨R + S, u + v, fun ω => ?_, rfl⟩, ?_⟩
  · change vectorMeasureOneFormEval (U.val + V.val) ω.val =
      vectorMeasureOneFormEval (R.val + S.val) ω.val +
        areaDensityBoundary ω.val ω.property (u.val + v.val)
    rw [vectorMeasureOneFormEval_add U.val V.val ω.val.continuous.measurable ω.val.norm_coe_le_norm,
      hR ω, hS ω,
      vectorMeasureOneFormEval_add R.val S.val ω.val.continuous.measurable ω.val.norm_coe_le_norm,
      map_add]
    abel
  · have hMass : (R.val + S.val).variation.real univ ≤
        R.val.variation.real univ + S.val.variation.real univ := by
      have h := ENNReal.toReal_mono (measure_ne_top (R.val.variation + S.val.variation) univ)
        (Measure.le_iff'.mp (VectorMeasure.variation_add_le
          (μ := R.val) (ν := S.val)) univ)
      rwa [Measure.add_apply, ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _)] at h
    change (R.val + S.val).variation.real univ + ‖u.val + v.val‖ ≤
      (R.val.variation.real univ + ‖u.val‖) +
        (S.val.variation.real univ + ‖v.val‖)
    calc
      _ ≤ (R.val.variation.real univ + S.val.variation.real univ) +
          (‖u.val‖ + ‖v.val‖) := add_le_add hMass (norm_add_le u.val v.val)
      _ = _ := by ring

/-- The oriented integral flat norm satisfies the triangle inequality. -/
theorem torusOrientedRectifiableFlatNorm_triangle
    (U V : torusIntegerRectifiableOneMeasures basis) :
    torusOrientedRectifiableFlatNorm (U + V) ≤
      torusOrientedRectifiableFlatNorm U + torusOrientedRectifiableFlatNorm V := by
  apply le_of_forall_pos_le_add
  intro ε hε
  obtain ⟨R, u, hU, hUc⟩ :=
    exists_orientedRectifiableFlat_decomposition_lt U (half_pos hε)
  obtain ⟨S, v, hV, hVc⟩ :=
    exists_orientedRectifiableFlat_decomposition_lt V (half_pos hε)
  have hc : R.val.variation.real univ + ‖u.val‖ ∈
      torusOrientedRectifiableFlatCosts U := ⟨R, u, hU, rfl⟩
  have hd : S.val.variation.real univ + ‖v.val‖ ∈
      torusOrientedRectifiableFlatCosts V := ⟨S, v, hV, rfl⟩
  obtain ⟨e, he, heLe⟩ := exists_flatCosts_add_le hc hd
  have hInf : torusOrientedRectifiableFlatNorm (U + V) ≤ e :=
    csInf_le (flatCosts_bddBelow (U + V)) he
  linarith only [hUc, hVc, heLe, hInf]

/-- Convergence of the oriented flat norm to zero supplies residual currents
and integral fillings whose two masses tend to zero. -/
theorem exists_orientedRectifiableFlat_decompositions_of_tendsto_zero
    (U : ℕ → torusIntegerRectifiableOneMeasures basis)
    (V : torusIntegerRectifiableOneMeasures basis)
    (hFlat : Tendsto (fun n => torusOrientedRectifiableFlatNorm (U n - V))
      atTop (𝓝 0)) :
    ∃ (R : ℕ → torusIntegerRectifiableOneMeasures basis)
      (u : ℕ → torusIntegerAreaDensities basis),
      Tendsto (fun n => (R n).val.variation.real univ) atTop (𝓝 0) ∧
      Tendsto (fun n => (u n).val) atTop (𝓝 0) ∧
      ∀ (n : ℕ) (ω : SmoothTorusOneForm basis),
        vectorMeasureOneFormEval (U n - V).val ω.val =
          vectorMeasureOneFormEval (R n).val ω.val +
            areaDensityBoundary ω.val ω.property (u n).val := by
  choose R u hEval hCost using fun n =>
    exists_orientedRectifiableFlat_decomposition_lt (U n - V)
      (show 0 < (1 : ℝ) / ((n : ℝ) + 1) by positivity)
  let B (n : ℕ) := torusOrientedRectifiableFlatNorm (U n - V) +
    (1 : ℝ) / ((n : ℝ) + 1)
  have hB : Tendsto B atTop (𝓝 0) := by
    simpa only [B, add_zero] using hFlat.add
      (tendsto_one_div_add_atTop_nhds_zero_nat :
        Tendsto (fun n : ℕ => (1 : ℝ) / ((n : ℝ) + 1)) atTop (𝓝 0))
  have hBound (n : ℕ) : (R n).val.variation.real univ + ‖(u n).val‖ ≤ B n :=
    (hCost n).le
  have hR : Tendsto (fun n => (R n).val.variation.real univ) atTop (𝓝 0) :=
    squeeze_zero (fun _ => measureReal_nonneg)
      (fun n => (le_add_of_nonneg_right (norm_nonneg (u n).val)).trans (hBound n)) hB
  have hu : Tendsto (fun n => (u n).val) atTop (𝓝 0) :=
    squeeze_zero_norm
      (fun n => (le_add_of_nonneg_left measureReal_nonneg).trans (hBound n)) hB
  exact ⟨R, u, hR, hu, hEval⟩

/-- Oriented flat convergence implies weak convergence on every smooth
periodic one-form. -/
theorem tendsto_oneFormEval_of_orientedRectifiableFlatNorm
    (U : ℕ → torusIntegerRectifiableOneMeasures basis)
    (V : torusIntegerRectifiableOneMeasures basis)
    (hFlat : Tendsto (fun n => torusOrientedRectifiableFlatNorm (U n - V))
      atTop (𝓝 0))
    (ω : ContinuousOneForm basis)
    (hω : ContDiff ℝ 1 (fun p : Plane => ω (p : Torus basis))) :
    Tendsto (fun n => vectorMeasureOneFormEval (U n).val ω) atTop
      (𝓝 (vectorMeasureOneFormEval V.val ω)) := by
  obtain ⟨R, u, hR, hu, hDecomp⟩ :=
    exists_orientedRectifiableFlat_decompositions_of_tendsto_zero U V hFlat
  apply tendsto_oneFormEval_of_flat_decompositions (fun n => (R n).val)
    (fun n => (u n).val) hR hu
  · intro n η hη
    rw [← vectorMeasureOneFormEval_sub]
    exact hDecomp n ⟨η, hη⟩
  · exact hω

/-- The oriented integral flat norm separates integer rectifiable torus currents. -/
theorem torusOrientedRectifiableFlatNorm_eq_zero_iff
    (U : torusIntegerRectifiableOneMeasures basis) :
    torusOrientedRectifiableFlatNorm U = 0 ↔ U = 0 := by
  constructor
  · intro hU
    apply Subtype.ext
    apply torusVectorMeasure_ext_of_smooth_tests
    intro ω hω
    have hFlat : Tendsto
        (fun _ : ℕ => torusOrientedRectifiableFlatNorm (U - 0)) atTop (𝓝 0) := by
      simpa only [sub_zero, hU] using (tendsto_const_nhds :
        Tendsto (fun _ : ℕ => (0 : ℝ)) atTop (𝓝 0))
    have hWeak := tendsto_oneFormEval_of_orientedRectifiableFlatNorm
      (fun _ : ℕ => U) 0 hFlat ω hω
    have hConst : Tendsto (fun _ : ℕ => vectorMeasureOneFormEval U.val ω) atTop
        (𝓝 (vectorMeasureOneFormEval U.val ω)) := tendsto_const_nhds
    have hEq := tendsto_nhds_unique hConst hWeak
    simpa using hEq
  · rintro rfl
    exact torusOrientedRectifiableFlatNorm_zero basis

/-- Reducing coefficients modulo two does not increase the oriented integral flat norm. -/
theorem norm_torusIntegerRectifiableOneReduction_le_orientedFlatNorm
    (U : torusIntegerRectifiableOneMeasures basis) :
    ‖torusIntegerRectifiableOneReduction basis U‖ ≤ torusOrientedRectifiableFlatNorm U := by
  apply le_csInf (flatCosts_nonempty U)
  rintro _ ⟨R, u, hEval, rfl⟩
  obtain ⟨W, hW⟩ := (U - R).property
  have hTrace (ω : SmoothTorusOneForm basis) : areaDensityBoundary ω.val ω.property u.val =
      vectorMeasureOneFormEval W.toVectorMeasure ω.val := by
    rw [hW]
    change _ = vectorMeasureOneFormEval (U.val - R.val) ω.val
    rw [vectorMeasureOneFormEval_sub, hEval ω, add_sub_cancel_left]
  let ρ := torusIntegerRectifiableOneReduction basis
  have hDifference : U - R = W.toRectifiableMeasure := Subtype.ext hW.symm
  have hClass : ρ U - ρ R = torusIntegerDensityAmbientBoundary basis u := by
    rw [← map_sub, hDifference, torusIntegerRectifiableOneReduction_of_presentation]
    exact W.modTwoClass_eq_integerDensityAmbientBoundary u hTrace
  change ‖ρ U‖ ≤ _
  rw [sub_eq_iff_eq_add.mp hClass]
  rw [add_comm (torusIntegerDensityAmbientBoundary basis u) (ρ R)]
  exact (norm_add_le _ _).trans (add_le_add (norm_torusIntegerRectifiableOneReduction_le_mass R)
    (norm_torusIntegerDensityAmbientBoundary_le u))

end MinMax.FlatTorus
