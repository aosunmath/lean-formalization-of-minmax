import MinMax.FlatTorus.QuotientMetricAreaSingleSheet
import MinMax.FlatTorus.QuotientProjectedNormalFlatCosts
import MinMax.FlatTorus.TorusMetricFlatComparison

/-! # Relative flat tests and costs of unrestricted projected presentations -/

namespace MinMax.FlatTorus.AffineTorusAction

open MeasureTheory Set UniformSpace
open MinMax.MetricCurrent

variable {G : Type*} [Group G] [Fintype G] {basis : LatticeBasis} (A : AffineTorusAction G basis)

attribute [local instance] torusAmbientPolyhedralFlatGroup

/-- Test a projected rectifiable remainder plus the boundary of an integer
area density against Lipschitz pairs whose coefficient vanishes on mirrors. -/
noncomputable def relativeProjectedMixedAction :
    letI := A.torusMulAction
    letI := A.orbitMetric
    TorusIntegerFlatPresentation basis →+
      ({f : LipschitzTest (TorusOrbit G basis) // A.IsRelativeCoefficientTest f} →
        LipschitzTest (TorusOrbit G basis) → ℝ) := by
  let _ := A.torusMulAction
  let _ := A.orbitMetric
  let q := torusOrbitProjection G basis
  let pull (f : LipschitzTest (TorusOrbit G basis)) := f.comp q A.lipschitzWith_orbitProjection
  exact (show (LipschitzTest (Torus basis) → LipschitzTest (Torus basis) → ℝ) →+
      ({f : LipschitzTest (TorusOrbit G basis) // A.IsRelativeCoefficientTest f} →
        LipschitzTest (TorusOrbit G basis) → ℝ) from
    { toFun := fun T f π => T (pull f.val) (pull π)
      map_zero' := rfl
      map_add' _ _ := rfl }).comp (torusMetricFlatPresentationEval basis)

/-- The formal relative class of a rectifiable remainder and density boundary. -/
noncomputable def relativeProjectedMixedReduction :
    TorusIntegerFlatPresentation basis →+ Completion A.RelativePolyhedralOneChains :=
  A.projectRelativePolyhedralOneCompletion.toAddMonoidHom.comp (torusIntegerFlatPresentationReduction basis)

theorem relativeProjectedMixedAction_apply (R : TorusIntegerRectifiableOne basis)
    (u : torusIntegerAreaDensities basis) :
    letI := A.torusMulAction
    letI := A.orbitMetric
    ∀ (f : {f : LipschitzTest (TorusOrbit G basis) // A.IsRelativeCoefficientTest f}) π,
      A.relativeProjectedMixedAction (R.toRectifiableMeasure, u) f π =
        (A.quotientRectifiableMetricOneCurrent R).action f.val π +
          A.quotientMetricAreaAction u.val (LipschitzTest.const 1) f.val π := by
  let _ := A.torusMulAction
  let _ := A.orbitMetric
  intro f π
  let q := torusOrbitProjection G basis
  let F := f.val.comp q A.lipschitzWith_orbitProjection
  let P := π.comp q A.lipschitzWith_orbitProjection
  change torusMetricFlatPresentationEval basis (R.toRectifiableMeasure, u) F P = _
  rw [torusMetricFlatPresentationEval_apply, torusRectifiableToMetricAction_of_presentation]
  change R.metricOneCurrent.action F P + torusDensityCurrentAction u.val (LipschitzTest.const 1) F P =
    R.metricOneCurrent.action F P + _
  have hOne : (LipschitzTest.const 1).comp q A.lipschitzWith_orbitProjection = LipschitzTest.const 1 := by
    simp only [LipschitzTest.comp, LipschitzTest.const, zero_mul, Function.comp_def]
  unfold quotientMetricAreaAction
  rw [hOne]

omit [Fintype G] in
theorem relativeProjectedMixedReduction_apply (R : TorusIntegerRectifiableOne basis)
    (u : torusIntegerAreaDensities basis) :
    A.relativeProjectedMixedReduction (R.toRectifiableMeasure, u) =
      A.projectRelativePolyhedralOneCompletion (R.modTwoClass + torusIntegerDensityAmbientBoundary basis u) := by
  change A.projectRelativePolyhedralOneCompletion
    (torusIntegerRectifiableOneReduction basis R.toRectifiableMeasure + torusIntegerDensityAmbientBoundary basis u) = _
  rw [torusIntegerRectifiableOneReduction_of_presentation]

/-- Costs of all projected mixed decompositions, with equality tested
modulo doubled projected mixed actions on relative Lipschitz pairs. -/
def relativeProjectedMixedFlatCosts (T : TorusIntegerFlatPresentation basis) :
    letI := A.torusMulAction
    letI := A.orbitMetric
    Set ℝ := by
  let _ := A.torusMulAction
  let _ := A.orbitMetric
  exact {c | ∃ R H : TorusIntegerFlatPresentation basis,
    A.relativeProjectedMixedAction (T - R) = A.relativeProjectedMixedAction (2 • H) ∧
      c = R.1.val.variation.real univ + ‖R.2.val‖}

/-- Signed kernel detection is enough to give a lower bound for every mixed
flat cost, including decompositions with nonrectifiable signed boundary. -/
theorem norm_relativeProjectedMixedReduction_le_of_mem_mixedCosts
    (T : TorusIntegerFlatPresentation basis) (c : ℝ) :
    letI := A.torusMulAction
    letI := A.orbitMetric
    (∀ P : TorusIntegerFlatPresentation basis,
      A.relativeProjectedMixedAction P = 0 → A.relativeProjectedMixedReduction P = 0) →
    c ∈ A.relativeProjectedMixedFlatCosts T → ‖A.relativeProjectedMixedReduction T‖ ≤ c := by
  let _ := A.torusMulAction
  let _ := A.orbitMetric
  rintro hFaith ⟨R, H, hTest, rfl⟩
  have hZero : A.relativeProjectedMixedAction (T - R - 2 • H) = 0 := by
    rw [map_sub, hTest, sub_self]
  have hEven : A.relativeProjectedMixedReduction (2 • H) = 0 := by
    change A.projectRelativePolyhedralOneCompletion (torusIntegerFlatPresentationReduction basis (2 • H)) = 0
    rw [map_nsmul, two_nsmul, torusAmbientFlatChains_add_self, map_zero]
  have hMatch := hFaith _ hZero
  rw [map_sub, map_sub, hEven, sub_zero] at hMatch
  rw [sub_eq_zero.mp hMatch]
  obtain ⟨S, hS⟩ := R.1.property
  have hR : S.toRectifiableMeasure = R.1 := Subtype.ext hS
  rw [← show (S.toRectifiableMeasure, R.2) = R from Prod.ext hR rfl,
    A.relativeProjectedMixedReduction_apply]
  exact (A.norm_projectRelativePolyhedralOneCompletion_le _).trans
    ((norm_add_le _ _).trans (add_le_add S.norm_modTwoClass_le_mass (norm_torusIntegerDensityAmbientBoundary_le _)))

private theorem exists_rectifiable_even_difference
    (T R W : TorusIntegerRectifiableOne basis) :
    letI := A.torusMulAction
    letI := A.orbitMetric
    A.relativeProjectedRectifiableMetricClass T =
      A.relativeProjectedRectifiableMetricClass R + A.relativeProjectedRectifiableMetricClass W →
    ∃ H : TorusIntegerRectifiableOne basis,
      ∀ f π, A.IsRelativeCoefficientTest f →
        (A.quotientRectifiableMetricOneCurrent T).action f π -
          ((A.quotientRectifiableMetricOneCurrent R).action f π +
            (A.quotientRectifiableMetricOneCurrent W).action f π) =
          2 * (A.quotientRectifiableMetricOneCurrent H).action f π := by
  let _ := A.torusMulAction
  let _ := A.orbitMetric
  intro h
  let F := A.quotientRectifiableToMetricAction.rangeRestrict
  let m : A.SignedProjectedRectifiableMetricAction →+ A.RelativeProjectedRectifiableMetricActions :=
    QuotientAddGroup.mk' _
  let Z := F T.toRectifiableMeasure - (F R.toRectifiableMeasure + F W.toRectifiableMeasure)
  have hZero : m Z = 0 := by
    change m (F T.toRectifiableMeasure) = m (F R.toRectifiableMeasure) + m (F W.toRectifiableMeasure) at h
    simp only [Z, map_sub, map_add, h, sub_self]
  obtain ⟨a, ha, b, hb, hZ⟩ := AddSubgroup.mem_sup.mp ((QuotientAddGroup.eq_zero_iff _).mp hZero)
  obtain ⟨d, hd⟩ : ∃ d : A.SignedProjectedRectifiableMetricAction, (2 : ℕ) • d = a := ha
  obtain ⟨S, hS⟩ := d.property
  obtain ⟨H, hH⟩ := S.property
  have hD : F H.toRectifiableMeasure = d := Subtype.ext (by rw [show H.toRectifiableMeasure = S from Subtype.ext hH]; exact hS)
  refine ⟨H, fun f π hf => ?_⟩
  have hB : ∀ f, A.IsRelativeCoefficientTest f → ∀ π, b.val f π = 0 := hb
  have hActs := congrArg (fun D : A.SignedProjectedRectifiableMetricAction => D.val f π) hZ
  rw [← hd, ← hD] at hActs
  change (2 : ℕ) • A.quotientRectifiableToMetricAction H.toRectifiableMeasure f π + b.val f π =
    A.quotientRectifiableToMetricAction T.toRectifiableMeasure f π -
      (A.quotientRectifiableToMetricAction R.toRectifiableMeasure f π +
        A.quotientRectifiableToMetricAction W.toRectifiableMeasure f π) at hActs
  rw [hB f hf π, add_zero, two_nsmul, ← two_mul] at hActs
  simpa only [A.quotientRectifiableToMetricAction_of_presentation] using hActs.symm

/-- Normal projected decompositions are admissible mixed decompositions
with identical costs even when normal equality uses doubling and mirrors. -/
theorem relativeProjectedNormalFlatCosts_subset_mixed (T : TorusIntegerRectifiableOne basis) :
    letI := A.torusMulAction
    letI := A.orbitMetric
    A.relativeProjectedNormalFlatCosts (A.relativeProjectedRectifiableMetricClass T) ⊆
      A.relativeProjectedMixedFlatCosts (T.toRectifiableMeasure, 0) := by
  let _ := A.torusMulAction
  let _ := A.orbitMetric
  rintro _ ⟨R, W, u, hW, hClass, rfl⟩
  obtain ⟨H, hEven⟩ := A.exists_rectifiable_even_difference T R W hClass
  refine ⟨(R.toRectifiableMeasure, u), (H.toRectifiableMeasure, 0), ?_, rfl⟩
  rw [map_sub, map_nsmul, two_nsmul]
  funext f π
  have hZero : A.quotientMetricAreaAction (0 : Lp ℝ 1 (latticeArea basis)) = 0 := by
    funext a b c
    unfold quotientMetricAreaAction
    exact torusDensityCurrentAction_zero _ _ _
  simp only [Pi.sub_apply, Pi.add_apply, A.relativeProjectedMixedAction_apply,
    ZeroMemClass.coe_zero, hZero, Pi.zero_apply, add_zero]
  rw [A.quotientMetricAreaAction_one_eq_rectifiableBoundary u.val W hW]
  exact (hEven f.val π f.property).trans (two_mul _)

/-- With signed kernel detection, admitting arbitrary integer-density
fillings gives exactly the same projected flat norm on rectifiable actions. -/
theorem sInf_relativeProjectedMixedFlatCosts_eq_norm
    (hEffective : ∀ g : G, A.linear g = 1 → A.translation g = 0 → g = 1)
    (T : TorusIntegerRectifiableOne basis) :
    letI := A.torusMulAction
    letI := A.orbitMetric
    (∀ P : TorusIntegerFlatPresentation basis,
      A.relativeProjectedMixedAction P = 0 → A.relativeProjectedMixedReduction P = 0) →
    sInf (A.relativeProjectedMixedFlatCosts (T.toRectifiableMeasure, 0)) =
      ‖A.projectRelativePolyhedralOneCompletion T.modTwoClass‖ := by
  let _ := A.torusMulAction
  let _ := A.orbitMetric
  intro hFaith
  let M := A.relativeProjectedMixedFlatCosts (T.toRectifiableMeasure, 0)
  let N := A.relativeProjectedNormalFlatCosts (A.relativeProjectedRectifiableMetricClass T)
  have hMn : M.Nonempty := by
    refine ⟨_, (T.toRectifiableMeasure, 0), 0, ?_, rfl⟩
    rw [sub_self, nsmul_zero]
  have hLower : ∀ c ∈ M, ‖A.projectRelativePolyhedralOneCompletion T.modTwoClass‖ ≤ c := by
    intro c hc
    have h := A.norm_relativeProjectedMixedReduction_le_of_mem_mixedCosts _ c hFaith hc
    simpa only [A.relativeProjectedMixedReduction_apply, map_zero, add_zero] using h
  have hBound : BddBelow M := ⟨_, hLower⟩
  have hNn : N.Nonempty := by
    obtain ⟨Z, hZ⟩ := (0 : torusIntegerRectifiableOneMeasures basis).property
    have hZR : Z.toRectifiableMeasure = 0 := Subtype.ext hZ
    refine ⟨_, T, Z, 0, ?_, ?_, rfl⟩
    · intro ω
      simp only [ZeroMemClass.coe_zero, map_zero, hZ, vectorMeasureOneFormEval_zero]
    · change _ = _ + A.torusRectifiableToRelativeProjectedMetric Z.toRectifiableMeasure
      rw [hZR, map_zero, add_zero]
  have hInfN : sInf N = ‖A.projectRelativePolyhedralOneCompletion T.modTwoClass‖ := by
    rw [A.sInf_relativeProjectedNormalFlatCosts_eq_completion_norm hEffective,
      A.relativeProjectedRectifiableMetricToCompletion_class hEffective]
  change sInf M = _
  exact le_antisymm ((csInf_le_csInf hBound hNn (A.relativeProjectedNormalFlatCosts_subset_mixed T)).trans_eq hInfN)
    (le_csInf hMn hLower)

end MinMax.FlatTorus.AffineTorusAction
