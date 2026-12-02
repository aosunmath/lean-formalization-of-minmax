import MinMax.FlatTorus.TorusRectifiableArcStepRestriction
import MinMax.VolumeSpectrum.IntervalDisjointApproximation

/-! # Measurable restrictions of a single embedded torus arc -/

namespace MinMax.FlatTorus

open Filter Function MeasureTheory Metric Set Topology unitInterval
open scoped ENNReal symmDiff

variable {basis : LatticeBasis}

attribute [local instance] torusAmbientPolyhedralFlatGroup

/-- A flat representative obtained by approximating the parameter restriction
of a single embedded arc by interval step sets. -/
def HasTorusMeasurableArcRestriction (x : Plane) {a b : Torus basis}
    (γ : Path a b) (hx : (x : Torus basis) = a) (S : Set I) (z : TorusAmbientFlatChains basis) : Prop :=
  let μ := torusArcParameterVariation x γ hx
  let V := torusPathVectorMeasure x γ hx
  ∃ (T : ℕ → Set I) (W : ℕ → torusArcGeneratedOneChains basis),
    (∀ n, MeasurableSet (T n) ∧ IsIntervalStepSet (T n)) ∧
    (∀ n, (W n).val = V.restrict (γ '' (T n))) ∧
    Tendsto (fun n => μ.real (S ∆ T n)) atTop (𝓝 0) ∧
    Tendsto (fun n => torusArcGeneratedInAmbientCompletion basis (W n)) atTop (𝓝 z)

private theorem measureReal_symmDiff_triangle_of_finite
    (μ : Measure I) [IsFiniteMeasure μ] (S T R : Set I) :
    μ.real (S ∆ R) ≤ μ.real (S ∆ T) + μ.real (T ∆ R) :=
  (measureReal_mono (symmDiff_triangle S T R)).trans (measureReal_union_le _ _)

/-- Every measurable portion of an embedded Lipschitz arc determines a
unique flat representative by interval approximation. -/
theorem existsUnique_torusMeasurableArcRestriction
    (x : Plane) {a b : Torus basis} (γ : Path a b) (hx : (x : Torus basis) = a)
    {K : NNReal} (hγ : LipschitzWith K γ) (hInj : Injective γ) {S : Set I} (hS : MeasurableSet S) :
    ∃! z : TorusAmbientFlatChains basis, HasTorusMeasurableArcRestriction x γ hx S z := by
  let μ := torusArcParameterVariation x γ hx
  let V := torusPathVectorMeasure x γ hx
  let F := torusArcGeneratedInAmbientCompletion basis
  let _ : IsFiniteMeasure μ := isFiniteMeasure_torusArcParameterVariation x γ hx hγ hInj
  let _ : NullSingletonClass μ := nullSingletonClass_torusArcParameterVariation x γ hx hγ hInj
  let ε (n : ℕ) : ℝ := 1 / ((n : ℝ) + 1)
  have hε (n : ℕ) : 0 < ε n := by dsimp [ε]; positivity
  have hStep (n : ℕ) : ∃ T : Set I,
      MeasurableSet T ∧ IsIntervalStepSet T ∧ μ (S ∆ T) < ENNReal.ofReal (ε n) := by
    obtain ⟨cuts, h₀, h₁, t, ht, hT⟩ :=
      exists_finset_disjoint_Ioo_measure_symmDiff_lt μ hS (ENNReal.ofReal_pos.mpr (hε n)).ne'
    exact ⟨_, MeasurableSet.biUnion t.countable_toSet (fun _ _ => measurableSet_Ioo),
      isIntervalStepSet_iUnion_cells h₀ h₁ ht, hT⟩
  choose T hTm hInterval hError using hStep
  choose W hW _ using fun n => exists_torusArcGenerated_restrict_stepSet x γ hx hγ hInj (hTm n) (hInterval n)
  have hBound (n : ℕ) : μ.real (S ∆ T n) ≤ ε n := by
    have h := ENNReal.toReal_mono ENNReal.ofReal_ne_top (hError n).le
    rwa [ENNReal.toReal_ofReal (hε n).le] at h
  have hErr : Tendsto (fun n => μ.real (S ∆ T n)) atTop (𝓝 0) :=
    squeeze_zero (fun _ => measureReal_nonneg) hBound tendsto_one_div_add_atTop_nhds_zero_nat
  have hCauchy : CauchySeq (fun n => F (W n)) := by
    apply Metric.cauchySeq_iff.mpr
    intro η hη
    obtain ⟨N, hN⟩ := eventually_atTop.mp (hErr.eventually_lt_const (half_pos hη))
    refine ⟨N, ?_⟩
    intro i hi j hj
    have hD := dist_torusArcGenerated_stepRestrictions_le x γ hx hγ hInj (hTm i) (hTm j)
      (hInterval i) (hInterval j) (W i) (W j) (hW i) (hW j)
    have hTriangle := measureReal_symmDiff_triangle_of_finite μ (T i) S (T j)
    rw [symmDiff_comm (T i) S] at hTriangle
    exact hD.trans_lt (hTriangle.trans_lt ((add_lt_add (hN i hi) (hN j hj)).trans_eq (by ring)))
  obtain ⟨z, hZ⟩ := cauchySeq_tendsto_of_complete hCauchy
  refine ⟨z, ⟨T, W, fun n => ⟨hTm n, hInterval n⟩, hW, hErr, hZ⟩, ?_⟩
  intro y hy
  obtain ⟨R, U, hRm, hU, hErrU, hY⟩ := hy
  have hDist (n : ℕ) : dist (F (U n)) (F (W n)) ≤ μ.real (S ∆ R n) + μ.real (S ∆ T n) := by
    refine (dist_torusArcGenerated_stepRestrictions_le x γ hx hγ hInj (hRm n).1 (hTm n) (hRm n).2
      (hInterval n) (U n) (W n) (hU n) (hW n)).trans ?_
    rw [symmDiff_comm S (R n)]
    exact measureReal_symmDiff_triangle_of_finite μ (R n) S (T n)
  have hLim := squeeze_zero (fun _ => dist_nonneg) hDist (by simpa only [add_zero] using hErrU.add hErr)
  exact dist_eq_zero.mp (tendsto_nhds_unique (hY.dist hZ) hLim)

/-- The relaxed mass of a measurable arc restriction is bounded by the
variation of the original arc on the selected parameters. -/
theorem HasTorusMeasurableArcRestriction.hasTorusAmbientMassBound
    {x : Plane} {a b : Torus basis} {γ : Path a b} {hx : (x : Torus basis) = a}
    {K : NNReal} (hγ : LipschitzWith K γ) (hInj : Injective γ)
    {S : Set I} {z : TorusAmbientFlatChains basis}
    (h : HasTorusMeasurableArcRestriction x γ hx S z) :
    HasTorusAmbientMassBound z ((torusArcParameterVariation x γ hx).real S) := by
  let μ := torusArcParameterVariation x γ hx
  let _ : IsFiniteMeasure μ := isFiniteMeasure_torusArcParameterVariation x γ hx hγ hInj
  obtain ⟨T, W, hTm, hW, hErr, hLim⟩ := h
  intro ε hε
  have hε' : 0 < ε / 3 := by positivity
  have hClose := (Metric.tendsto_nhds.mp hLim) (ε / 3) hε'
  have hNear := hErr.eventually_lt_const hε'
  obtain ⟨n, hn, hD⟩ := (hNear.and hClose).exists
  obtain ⟨U, hU, hMass⟩ := exists_torusArcGenerated_restrict_stepSet x γ hx hγ hInj (hTm n).1 (hTm n).2
  have hEquality : U = W n := Subtype.ext (hU.trans (hW n).symm)
  rw [hEquality] at hMass
  obtain ⟨P, hP, hPMass⟩ := hMass (ε / 3) hε'
  have hBound : μ.real (T n) ≤ μ.real S + μ.real (S ∆ T n) := by
    have hSub : T n ⊆ S ∪ (S ∆ T n) := by
      intro t ht
      by_cases hm : t ∈ S
      · exact Or.inl hm
      · exact Or.inr (Or.inr ⟨ht, hm⟩)
    exact (measureReal_mono hSub).trans (measureReal_union_le _ _)
  refine ⟨P, ?_, ?_⟩
  · have hTri := dist_triangle (torusPolyhedralOneChainModTwo basis P : TorusAmbientFlatChains basis)
      (torusArcGeneratedInAmbientCompletion basis (W n)) z
    linarith only [hTri, hP, hD, hε]
  · change μ.real (S ∆ T n) < ε / 3 at hn
    change P.val.variation.real univ < μ.real (T n) + ε / 3 at hPMass
    change P.val.variation.real univ < μ.real S + ε
    linarith only [hPMass, hBound, hn, hε]

end MinMax.FlatTorus
