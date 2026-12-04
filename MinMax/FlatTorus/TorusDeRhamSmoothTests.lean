import MinMax.FlatTorus.TorusDeRhamBoundary
import MinMax.FlatTorus.TorusDeRhamFlatComparison
import MinMax.FlatTorus.TorusSmoothCurrent
import MinMax.FlatTorus.TorusSmoothTestDensity

/-! # Flat current evaluation on classical smooth torus tests -/

namespace MinMax.FlatTorus

open Filter MeasureTheory Topology
open scoped ContDiff

variable {basis : LatticeBasis}

/-- Smooth periodic one-forms in the flat trivialization. -/
abbrev TorusCInfOneForm (basis : LatticeBasis) :=
  {η : ContinuousOneForm basis // ContDiff ℝ ∞ (fun x : Plane => η (x : Torus basis))}

/-- A smooth one-form gives a continuously differentiable one-form test. -/
def TorusCInfOneForm.toCOne (η : TorusCInfOneForm basis) : SmoothTorusOneForm basis :=
  ⟨η.val, η.property.of_le (by simp)⟩

private abbrev OneFormDerivative := Plane →L[ℝ] (Plane →L[ℝ] ℝ)

private noncomputable def curlOfFormDerivative : OneFormDerivative →L[ℝ] ℝ :=
  (ContinuousLinearMap.apply ℝ ℝ (coordinateVector 1)).comp
    (ContinuousLinearMap.apply ℝ (Plane →L[ℝ] ℝ) (coordinateVector 0)) -
  (ContinuousLinearMap.apply ℝ ℝ (coordinateVector 0)).comp
    (ContinuousLinearMap.apply ℝ (Plane →L[ℝ] ℝ) (coordinateVector 1))

private noncomputable def formDerivative (η : SmoothTorusOneForm basis) :
    C(Torus basis, OneFormDerivative) :=
  ⟨testDerivative η.val, continuous_testDerivative η.property⟩

private noncomputable def periodicApproximationScale (n : ℕ) : ℝ := 1 / (n + 1 : ℝ)

private theorem periodicApproximationScale_pos (n : ℕ) : 0 < periodicApproximationScale n := by
  unfold periodicApproximationScale
  positivity

private theorem tendsto_of_uniform_periodicApproximation
    {E : Type*} [NormedAddCommGroup E] (f : C(Torus basis, E)) (g : ℕ → C(Torus basis, E))
    (h : ∀ n q, dist (g n q) (f q) < periodicApproximationScale n) :
    Tendsto g atTop (𝓝 f) := by
  refine tendsto_iff_dist_tendsto_zero.mpr (squeeze_zero (g := periodicApproximationScale) (fun _ => dist_nonneg) ?_ ?_)
  · intro n
    rw [dist_eq_norm]
    refine (ContinuousMap.norm_le _ (periodicApproximationScale_pos n).le).mpr fun q => ?_
    simpa only [ContinuousMap.sub_apply, ← dist_eq_norm] using (h n q).le
  · exact tendsto_one_div_add_atTop_nhds_zero_nat

/-- Every continuously differentiable one-form can be approximated in the
uniform norms of both the form and its derivative by smooth one-forms. -/
theorem exists_torusCInfOneForm_approximation (η : SmoothTorusOneForm basis) :
    ∃ g : ℕ → TorusCInfOneForm basis,
      Tendsto (fun n => (g n).val) atTop (𝓝 η.val) ∧
      Tendsto (fun n => formDerivative (g n).toCOne) atTop (𝓝 (formDerivative η)) := by
  choose g hg hForm hDer using fun n =>
    exists_smoothTorusTest_approximation_with_derivative η.val η.property
      (periodicApproximationScale_pos n)
  refine ⟨fun n => ⟨g n, hg n⟩, tendsto_of_uniform_periodicApproximation η.val g hForm, ?_⟩
  refine tendsto_of_uniform_periodicApproximation (basis := basis) (E := OneFormDerivative)
    (formDerivative η) (fun n => formDerivative (TorusCInfOneForm.toCOne ⟨g n, hg n⟩)) ?_
  intro n q
  exact hDer n q

/-- The equality of two flat presentations as classical distributions on
smooth forms is equivalent to equality on all continuously differentiable forms. -/
theorem torusIntegerFlatPresentationEval_eq_iff_cInf
    (P Q : TorusIntegerFlatPresentation basis) :
    torusIntegerFlatPresentationEval basis P = torusIntegerFlatPresentationEval basis Q ↔
      ∀ η : TorusCInfOneForm basis,
        torusIntegerFlatPresentationEval basis P η.toCOne =
          torusIntegerFlatPresentationEval basis Q η.toCOne := by
  constructor
  · intro h η
    rw [h]
  · intro h
    funext η
    obtain ⟨g, hg, hgD⟩ := exists_torusCInfOneForm_approximation η
    have hLim (R : TorusIntegerFlatPresentation basis) :
        Tendsto (fun n => torusIntegerFlatPresentationEval basis R (g n).toCOne) atTop
          (𝓝 (torusIntegerFlatPresentationEval basis R η)) := by
      have hR := (vectorMeasureOneFormFunctional R.1.val).continuous.continuousAt.tendsto.comp hg
      let curl : C(OneFormDerivative, ℝ) := ⟨curlOfFormDerivative, curlOfFormDerivative.continuous⟩
      have hU := ((integralMulContinuousMap (L1.integrable_coeFn R.2.val)).continuous.comp
        (ContinuousMap.continuous_postcomp curl)).continuousAt.tendsto.comp hgD
      exact hR.add hU
    exact tendsto_nhds_unique (hLim P) ((funext fun n => h (g n)) ▸ hLim Q)

/-- Restrict a de Rham integral-flat current to smooth periodic one-forms. -/
def torusDeRhamIntegralFlatOneRestrictCInf (basis : LatticeBasis) :
    TorusDeRhamIntegralFlatOne basis →+ (TorusCInfOneForm basis → ℝ) where
  toFun T η := T.val η.toCOne
  map_zero' := rfl
  map_add' _ _ := rfl

/-- A de Rham integral-flat current is determined by its action on smooth
periodic forms. -/
theorem injective_torusDeRhamIntegralFlatOneRestrictCInf :
    Function.Injective (torusDeRhamIntegralFlatOneRestrictCInf basis) := by
  intro T S h
  obtain ⟨P, hP⟩ := T.property
  obtain ⟨Q, hQ⟩ := S.property
  apply Subtype.ext
  rw [← hP, ← hQ, torusIntegerFlatPresentationEval_eq_iff_cInf]
  intro η
  rw [hP, hQ]
  exact congrFun h η

/-- The subgroup of smooth test functionals with a classical integral-flat
decomposition is equivalent to the subgroup acting on C¹ tests. -/
noncomputable def torusDeRhamIntegralFlatOneCInfEquiv (basis : LatticeBasis) :
    TorusDeRhamIntegralFlatOne basis ≃+
      (torusDeRhamIntegralFlatOneRestrictCInf basis).range :=
  AddEquiv.ofBijective (torusDeRhamIntegralFlatOneRestrictCInf basis).rangeRestrict
    ⟨fun _ _ h => injective_torusDeRhamIntegralFlatOneRestrictCInf (congrArg Subtype.val h),
      fun T => by obtain ⟨S, hS⟩ := T.property; exact ⟨S, Subtype.ext hS⟩⟩

/-- A current is twice an integral-flat current precisely when this equation
holds on all smooth periodic one-forms. -/
theorem torusDeRhamIntegralFlatOne_mk_eq_zero_iff_cInf
    (T : TorusDeRhamIntegralFlatOne basis) :
    (QuotientAddGroup.mk T : TorusDeRhamIntegralFlatOneModTwo basis) = 0 ↔
      ∃ H : TorusDeRhamIntegralFlatOne basis,
        ∀ η : TorusCInfOneForm basis, T.val η.toCOne = H.val η.toCOne + H.val η.toCOne := by
  rw [torusDeRhamIntegralFlatOne_mk_eq_zero_iff]
  constructor
  · rintro ⟨H, hH⟩
    exact ⟨H, fun η => hH η.toCOne⟩
  · rintro ⟨H, hH⟩
    have he : T = H + H := injective_torusDeRhamIntegralFlatOneRestrictCInf (funext hH)
    exact ⟨H, fun η => congrArg (fun S : TorusDeRhamIntegralFlatOne basis => S.val η) he⟩

set_option maxHeartbeats 400000 in
/-- Equality of the classical de Rham boundary with a finite signed atomic
current also holds on the continuously differentiable scalar tests used
to define finite oriented boundaries. -/
theorem hasTorusFiniteOrientedBoundary_iff_deRhamBoundary
    (P : TorusIntegerFlatPresentation basis) (d : Torus basis →₀ ℤ) :
    HasTorusFiniteOrientedBoundary P.1.val d ↔
      ∀ ψ : TorusDeRhamZeroTest basis,
        torusDeRhamBoundary basis (torusIntegerFlatPresentationEval basis P) ψ =
          endpointEval ψ.val d := by
  constructor
  · exact torusDeRhamBoundary_presentationEval_eq_endpoint P d
  · intro h f hf
    choose g hg hNear hDer using fun n =>
      exists_smoothTorusTest_approximation_with_derivative f hf (periodicApproximationScale_pos n)
    let F : ContinuousOneForm basis := ⟨testDerivative f, continuous_testDerivative hf⟩
    let G (n : ℕ) : ContinuousOneForm basis :=
      ⟨testDerivative (g n), continuous_testDerivative ((hg n).of_le (by simp))⟩
    have hG : Tendsto G atTop (𝓝 F) := by
      refine tendsto_of_uniform_periodicApproximation F G ?_
      exact hDer
    let L := vectorMeasureOneFormFunctional P.1.val
    have hEval : Tendsto (fun n => vectorMeasureOneFormEval P.1.val (G n)) atTop
        (𝓝 (vectorMeasureOneFormEval P.1.val (testDerivative f))) := by
      change Tendsto (⇑L ∘ G) atTop (𝓝 (L F))
      exact (L.continuous.tendsto F).comp hG
    have hLim (q : Torus basis) : Tendsto (fun n => g n q) atTop (𝓝 (f q)) := by
      refine tendsto_iff_dist_tendsto_zero.mpr (squeeze_zero (g := periodicApproximationScale)
        (fun _ => dist_nonneg) (fun n => (hNear n q).le) tendsto_one_div_add_atTop_nhds_zero_nat)
    have hAtoms : Tendsto (fun n => endpointEval (g n) d) atTop (𝓝 (endpointEval f d)) := by
      change Tendsto (fun n => ∑ x ∈ d.support, d x • g n x) atTop
        (𝓝 (∑ x ∈ d.support, d x • f x))
      exact tendsto_finsetSum _ (fun q _ => (hLim q).const_smul (d q))
    have hEq (n : ℕ) : vectorMeasureOneFormEval P.1.val (G n) = endpointEval (g n) d := by
      let ψ : TorusDeRhamZeroTest basis := ⟨g n, (hg n).of_le (by simp)⟩
      simpa only [torusDeRhamBoundary_presentationEval, G, ψ, ContinuousMap.coe_mk] using h ψ
    exact tendsto_nhds_unique hEval ((funext hEq) ▸ hAtoms)

end MinMax.FlatTorus
