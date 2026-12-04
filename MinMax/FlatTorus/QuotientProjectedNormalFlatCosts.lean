import MinMax.FlatTorus.QuotientMetricAreaActions
import MinMax.FlatTorus.QuotientRectifiableMetricClasses
import MinMax.FlatTorus.QuotientRelativePolyhedralFlatNorm
import MinMax.FlatTorus.TorusRectifiableNormalApproximation

/-! # Flat cost bounds from projected metric decompositions -/

namespace MinMax.FlatTorus.AffineTorusAction

open MeasureTheory Set UniformSpace
open MinMax.MetricCurrent

variable {G : Type*} [Group G] [Fintype G] {basis : LatticeBasis} (A : AffineTorusAction G basis)

attribute [local instance] torusAmbientPolyhedralFlatGroup

/-- When a projected integer-density filling has rectifiable signed boundary,
an equality of projected relative metric classes already implies the flat
cost bound in the formal completion. -/
theorem norm_projectRelative_modTwoClass_le_of_projectedMetricDecomposition
    (hEffective : ∀ g : G, A.linear g = 1 → A.translation g = 0 → g = 1)
    (T R W : TorusIntegerRectifiableOne basis) (u : torusIntegerAreaDensities basis)
    (hW : ∀ ω : SmoothTorusOneForm basis, areaDensityBoundary ω.val ω.property u.val =
      vectorMeasureOneFormEval W.toVectorMeasure ω.val) :
    letI := A.torusMulAction
    letI := A.orbitMetric
    A.relativeProjectedRectifiableMetricClass T =
      A.relativeProjectedRectifiableMetricClass R + A.relativeProjectedRectifiableMetricClass W →
    ‖A.projectRelativePolyhedralOneCompletion T.modTwoClass‖ ≤
      R.toVectorMeasure.variation.real univ + ‖u.val‖ := by
  let _ := A.torusMulAction
  let _ := A.orbitMetric
  intro h
  have hForm := congrArg (A.relativeProjectedRectifiableMetricToCompletion hEffective) h
  simp only [map_add, A.relativeProjectedRectifiableMetricToCompletion_class hEffective] at hForm
  rw [hForm, W.modTwoClass_eq_integerDensityAmbientBoundary u hW]
  exact (norm_add_le _ _).trans (add_le_add
    ((A.norm_projectRelativePolyhedralOneCompletion_le _).trans R.norm_modTwoClass_le_mass)
    ((A.norm_projectRelativePolyhedralOneCompletion_le _).trans
      (norm_torusIntegerDensityAmbientBoundary_le u)))

/-- The same bound follows directly from equality of the projected
Lipschitz-pair actions on coefficients vanishing on the mirror. -/
theorem norm_projectRelative_modTwoClass_le_of_projectedMetricTests
    (hEffective : ∀ g : G, A.linear g = 1 → A.translation g = 0 → g = 1)
    (T R W : TorusIntegerRectifiableOne basis) (u : torusIntegerAreaDensities basis)
    (hW : ∀ ω : SmoothTorusOneForm basis, areaDensityBoundary ω.val ω.property u.val =
      vectorMeasureOneFormEval W.toVectorMeasure ω.val) :
    letI := A.torusMulAction
    letI := A.orbitMetric
    (∀ f π, A.IsRelativeCoefficientTest f →
      (A.quotientRectifiableMetricOneCurrent T).action f π =
        (A.quotientRectifiableMetricOneCurrent R).action f π +
          A.quotientMetricAreaAction u.val (LipschitzTest.const 1) f π) →
    ‖A.projectRelativePolyhedralOneCompletion T.modTwoClass‖ ≤
      R.toVectorMeasure.variation.real univ + ‖u.val‖ := by
  let _ := A.torusMulAction
  let _ := A.orbitMetric
  intro h
  have hEq : A.quotientMetricAreaAction u.val (LipschitzTest.const 1) =
      (A.quotientRectifiableMetricOneCurrent W).action :=
    A.quotientMetricAreaAction_one_eq_rectifiableBoundary u.val W hW
  apply A.norm_projectRelative_modTwoClass_le_of_projectedMetricDecomposition hEffective T R W u hW
  exact A.relativeProjectedRectifiableMetricClass_eq_add_of_relativeTests T R W
    (fun f π hf => by simpa only [hEq] using h f π hf)

/-- The cost of a projected rectifiable remainder and a projected integer
area filling with a rectifiable signed boundary, using the chosen torus lifts. -/
def relativeProjectedNormalFlatCosts :
    letI := A.torusMulAction
    letI := A.orbitMetric
    A.RelativeProjectedRectifiableMetricActions → Set ℝ :=
  letI := A.torusMulAction
  letI := A.orbitMetric
  fun T => {c | ∃ (R W : TorusIntegerRectifiableOne basis) (u : torusIntegerAreaDensities basis),
    (∀ ω : SmoothTorusOneForm basis, areaDensityBoundary ω.val ω.property u.val =
      vectorMeasureOneFormEval W.toVectorMeasure ω.val) ∧
    T = A.relativeProjectedRectifiableMetricClass R + A.relativeProjectedRectifiableMetricClass W ∧
    c = R.toVectorMeasure.variation.real univ + ‖u.val‖}

private theorem relativeProjectedNormalFlatCosts_bddBelow
    (T : letI := A.torusMulAction; letI := A.orbitMetric; A.RelativeProjectedRectifiableMetricActions) :
    letI := A.torusMulAction
    letI := A.orbitMetric
    BddBelow (A.relativeProjectedNormalFlatCosts T) := by
  let _ := A.torusMulAction
  let _ := A.orbitMetric
  refine ⟨0, ?_⟩
  rintro _ ⟨R, W, u, _, _, rfl⟩
  exact add_nonneg ENNReal.toReal_nonneg (norm_nonneg _)

private theorem relativeProjectedRectifiableMetricClass_add_of_measure
    (T R S : TorusIntegerRectifiableOne basis)
    (h : T.toVectorMeasure = R.toVectorMeasure + S.toVectorMeasure) :
    letI := A.torusMulAction
    letI := A.orbitMetric
    A.relativeProjectedRectifiableMetricClass T =
      A.relativeProjectedRectifiableMetricClass R + A.relativeProjectedRectifiableMetricClass S := by
  let _ := A.torusMulAction
  let _ := A.orbitMetric
  have h' : T.toRectifiableMeasure = R.toRectifiableMeasure + S.toRectifiableMeasure := Subtype.ext h
  simpa only [map_add, A.torusRectifiableToRelativeProjectedMetric_of_presentation] using
    congrArg A.torusRectifiableToRelativeProjectedMetric h'

private theorem exists_relativeProjectedNormalFlatCost_le_add
    (T S : letI := A.torusMulAction; letI := A.orbitMetric; A.RelativeProjectedRectifiableMetricActions)
    {c d : ℝ} :
    letI := A.torusMulAction
    letI := A.orbitMetric
    c ∈ A.relativeProjectedNormalFlatCosts T → d ∈ A.relativeProjectedNormalFlatCosts S →
      ∃ e ∈ A.relativeProjectedNormalFlatCosts (T + S), e ≤ c + d := by
  let _ := A.torusMulAction
  let _ := A.orbitMetric
  rintro ⟨R₁, W₁, u₁, hW₁, hT, rfl⟩ ⟨R₂, W₂, u₂, hW₂, hS, rfl⟩
  obtain ⟨R, hR⟩ := add_mem R₁.toRectifiableMeasure.property R₂.toRectifiableMeasure.property
  obtain ⟨W, hW⟩ := add_mem W₁.toRectifiableMeasure.property W₂.toRectifiableMeasure.property
  have hR' : R.toVectorMeasure = R₁.toVectorMeasure + R₂.toVectorMeasure := hR
  have hW' : W.toVectorMeasure = W₁.toVectorMeasure + W₂.toVectorMeasure := hW
  have hMass : R.toVectorMeasure.variation.real univ ≤
      R₁.toVectorMeasure.variation.real univ + R₂.toVectorMeasure.variation.real univ := by
    rw [hR', ← measureReal_add_apply]
    exact ENNReal.toReal_mono (measure_ne_top _ _) (VectorMeasure.variation_add_le univ)
  have hArea : ‖(u₁ + u₂ : torusIntegerAreaDensities basis).val‖ ≤ ‖u₁.val‖ + ‖u₂.val‖ :=
    norm_add_le _ _
  refine ⟨_, ⟨R, W, u₁ + u₂, ?_, ?_, rfl⟩, by linarith⟩
  · intro ω
    change areaDensityBoundary ω.val ω.property (u₁.val + u₂.val) = _
    rw [map_add, hW₁, hW₂, hW', vectorMeasureOneFormEval_add _ _ ω.val.continuous.measurable
      ω.val.norm_coe_le_norm]
  · rw [hT, hS, A.relativeProjectedRectifiableMetricClass_add_of_measure R R₁ R₂ hR',
      A.relativeProjectedRectifiableMetricClass_add_of_measure W W₁ W₂ hW']
    abel

private theorem relativePolyhedralFlatCosts_subset_projectedNormal (x : A.RelativePolyhedralOneChains) :
    letI := A.torusMulAction
    letI := A.orbitMetric
    A.relativePolyhedralFlatCosts x ⊆ A.relativeProjectedNormalFlatCosts
      (A.relativeSegmentMetricToProjectedRectifiable (A.relativePolyhedralToMetricCurrent x)) := by
  let _ := A.torusMulAction
  let _ := A.orbitMetric
  rintro _ ⟨P, v, hx, rfl⟩
  obtain ⟨R, hR, _⟩ := exists_rectifiable_presentation_of_polyhedral P
  obtain ⟨W, hW, _⟩ := exists_rectifiable_presentation_of_polyhedral (torusPolyhedralBoundary basis v)
  refine ⟨R, W, ⟨v.val, ae_integer_of_mem_torusPolyhedralDensities v.property⟩, ?_, ?_, ?_⟩
  · intro ω
    rw [hW, torusPolyhedralBoundary_apply]
  · rw [hx, A.relativePolyhedralBoundaryTwo_project, map_add, map_add]
    exact congrArg₂ (· + ·)
      (A.relativeSegmentMetricToProjectedRectifiable_signedPolyhedral P R hR)
      (A.relativeSegmentMetricToProjectedRectifiable_signedPolyhedral _ W hW)
  · rw [hR]

/-- On projected relative polyhedral actions, enlarging the admissible
decompositions to rectifiable remainders and arbitrary integrable integer
densities with rectifiable signed boundary preserves the flat cost infimum. -/
theorem sInf_relativeProjectedNormalFlatCosts_eq_norm
    (hEffective : ∀ g : G, A.linear g = 1 → A.translation g = 0 → g = 1)
    (x : A.RelativePolyhedralOneChains) :
    letI := A.torusMulAction
    letI := A.orbitMetric
    sInf (A.relativeProjectedNormalFlatCosts
      (A.relativeSegmentMetricToProjectedRectifiable (A.relativePolyhedralToMetricCurrent x))) = ‖x‖ := by
  let _ := A.torusMulAction
  let _ := A.orbitMetric
  let S := A.relativeProjectedNormalFlatCosts
    (A.relativeSegmentMetricToProjectedRectifiable (A.relativePolyhedralToMetricCurrent x))
  have hSub : A.relativePolyhedralFlatCosts x ⊆ S :=
    A.relativePolyhedralFlatCosts_subset_projectedNormal x
  have hB : BddBelow S := A.relativeProjectedNormalFlatCosts_bddBelow _
  change sInf S = ‖x‖
  apply le_antisymm
  · rw [A.norm_relativePolyhedralOne_eq_sInf_flatCosts]
    exact csInf_le_csInf hB (A.relativePolyhedralFlatCosts_nonempty x) hSub
  · refine le_csInf ((A.relativePolyhedralFlatCosts_nonempty x).mono hSub) ?_
    rintro _ ⟨R, W, u, hW, hClass, rfl⟩
    obtain ⟨P₂, hP₂⟩ := QuotientAddGroup.mk_surjective x
    obtain ⟨P, hP⟩ := QuotientAddGroup.mk_surjective P₂
    obtain ⟨T, hT, hTClass⟩ := exists_rectifiable_presentation_of_polyhedral P
    have hX : A.projectRelativePolyhedralOne (torusPolyhedralOneChainModTwo basis P) = x :=
      (congrArg A.projectRelativePolyhedralOne hP).trans hP₂
    have hM := A.relativeSegmentMetricToProjectedRectifiable_signedPolyhedral P T hT
    have hMetric : A.relativeProjectedRectifiableMetricClass T =
        A.relativeProjectedRectifiableMetricClass R + A.relativeProjectedRectifiableMetricClass W := by
      rw [← hX] at hClass
      exact hM.symm.trans hClass
    have hProjected : A.projectRelativePolyhedralOneCompletion T.modTwoClass =
        (x : Completion A.RelativePolyhedralOneChains) := by
      rw [hTClass, A.projectRelativePolyhedralOneCompletion_coe, hX]
    rw [← Completion.norm_coe, ← hProjected]
    exact A.norm_projectRelative_modTwoClass_le_of_projectedMetricDecomposition hEffective T R W u hW hMetric

/-- The infimum over projected rectifiable remainders and integer area
fillings with rectifiable signed boundary gives the formal relative norm on
every projected rectifiable class. -/
theorem sInf_relativeProjectedNormalFlatCosts_eq_completion_norm
    (hEffective : ∀ g : G, A.linear g = 1 → A.translation g = 0 → g = 1)
    (T : letI := A.torusMulAction; letI := A.orbitMetric; A.RelativeProjectedRectifiableMetricActions) :
    letI := A.torusMulAction
    letI := A.orbitMetric
    sInf (A.relativeProjectedNormalFlatCosts T) =
      ‖A.relativeProjectedRectifiableMetricToCompletion hEffective T‖ := by
  let _ := A.torusMulAction
  let _ := A.orbitMetric
  obtain ⟨R, rfl⟩ := A.exists_relativeProjectedRectifiableMetricClass_presentation T
  let T := A.relativeProjectedRectifiableMetricClass R
  let S := A.relativeProjectedNormalFlatCosts T
  let J := A.relativeProjectedRectifiableMetricToCompletion hEffective
  have hLower {r} (hr : r ∈ S) : ‖J T‖ ≤ r := by
    obtain ⟨E, W, u, hW, hRT, rfl⟩ := hr
    rw [show J T = A.projectRelativePolyhedralOneCompletion R.modTwoClass from
      A.relativeProjectedRectifiableMetricToCompletion_class hEffective R]
    exact A.norm_projectRelative_modTwoClass_le_of_projectedMetricDecomposition hEffective R E W u hW hRT
  have hNear (ε : ℝ) (hε : 0 < ε) : ∃ r ∈ S, r ≤ ‖J T‖ + ε := by
    obtain ⟨P, E, W, u, hR, hW, hSmall⟩ :=
      R.exists_polyhedral_approximation_with_rectifiable_filling_boundary (show 0 < ε / 4 by positivity)
    obtain ⟨Q, hQ, hQClass⟩ := exists_rectifiable_presentation_of_polyhedral P
    let x := A.projectRelativePolyhedralOne (torusPolyhedralOneChainModTwo basis P)
    let U := A.relativeProjectedRectifiableMetricClass Q
    let V := A.relativeProjectedRectifiableMetricClass E + A.relativeProjectedRectifiableMetricClass W
    have hDecomp : T = U + V := by
      have hReq : R.toRectifiableMeasure =
          Q.toRectifiableMeasure + E.toRectifiableMeasure + W.toRectifiableMeasure := by
        apply Subtype.ext
        change R.toVectorMeasure = Q.toVectorMeasure + E.toVectorMeasure + W.toVectorMeasure
        rw [hQ]
        exact hR
      have he := congrArg A.torusRectifiableToRelativeProjectedMetric hReq
      simpa only [T, U, V, map_add, A.torusRectifiableToRelativeProjectedMetric_of_presentation,
        add_assoc] using he
    have hMetric : A.relativeSegmentMetricToProjectedRectifiable (A.relativePolyhedralToMetricCurrent x) = U :=
      A.relativeSegmentMetricToProjectedRectifiable_signedPolyhedral P Q hQ
    have hJx : J U = (x : Completion A.RelativePolyhedralOneChains) := by
      change A.relativeProjectedRectifiableMetricToCompletion hEffective
        (A.relativeProjectedRectifiableMetricClass Q) = _
      rw [A.relativeProjectedRectifiableMetricToCompletion_class, hQClass,
        A.projectRelativePolyhedralOneCompletion_coe]
    let δ := E.toVectorMeasure.variation.real univ + ‖u.val‖
    have hδ : δ ∈ A.relativeProjectedNormalFlatCosts V := ⟨E, W, u, hW, rfl, rfl⟩
    have hVBound : ‖J V‖ ≤ δ := by
      change ‖A.relativeProjectedRectifiableMetricToCompletion hEffective
        (A.relativeProjectedRectifiableMetricClass E + A.relativeProjectedRectifiableMetricClass W)‖ ≤ _
      rw [map_add, A.relativeProjectedRectifiableMetricToCompletion_class,
        A.relativeProjectedRectifiableMetricToCompletion_class, W.modTwoClass_eq_integerDensityAmbientBoundary u hW]
      exact (norm_add_le _ _).trans (add_le_add
        ((A.norm_projectRelativePolyhedralOneCompletion_le _).trans E.norm_modTwoClass_le_mass)
        ((A.norm_projectRelativePolyhedralOneCompletion_le _).trans
          (norm_torusIntegerDensityAmbientBoundary_le u)))
    have hNorm : ‖x‖ ≤ ‖J T‖ + δ := by
      have hEq : J U = J T - J V := by rw [hDecomp, map_add, add_sub_cancel_right]
      rw [← Completion.norm_coe, ← hJx, hEq]
      exact (norm_sub_le _ _).trans (add_le_add (le_refl _) hVBound)
    have hInf : sInf (A.relativeProjectedNormalFlatCosts U) = ‖x‖ := by
      rw [← hMetric, A.sInf_relativeProjectedNormalFlatCosts_eq_norm hEffective]
    obtain ⟨c, hc, hcSmall⟩ := exists_lt_of_csInf_lt
      ((A.relativePolyhedralFlatCosts_nonempty x).mono (by
        rw [← hMetric]; exact A.relativePolyhedralFlatCosts_subset_projectedNormal x))
      (show sInf (A.relativeProjectedNormalFlatCosts U) < ‖x‖ + ε / 4 by rw [hInf]; linarith)
    obtain ⟨r, hr, hrc⟩ := A.exists_relativeProjectedNormalFlatCost_le_add U V hc hδ
    have hδSmall : δ < ε / 4 := hSmall
    refine ⟨r, ?_, by linarith⟩
    change r ∈ A.relativeProjectedNormalFlatCosts T
    rw [hDecomp]
    exact hr
  have hNonempty : S.Nonempty := by
    obtain ⟨r, hr, _⟩ := hNear 1 zero_lt_one
    exact ⟨r, hr⟩
  exact le_antisymm
    (le_of_forall_pos_le_add fun ε hε => by
      obtain ⟨r, hr, hBound⟩ := hNear ε hε
      exact (csInf_le (A.relativeProjectedNormalFlatCosts_bddBelow T) hr).trans hBound)
    (le_csInf hNonempty fun _ hr => hLower hr)

end MinMax.FlatTorus.AffineTorusAction
