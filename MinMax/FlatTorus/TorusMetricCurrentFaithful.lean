import MinMax.FlatTorus.TorusRectifiableMetricCurrent
import MinMax.FlatTorus.FourierTangentFlow
import MinMax.FlatTorus.TorusSmoothCurrent
import MinMax.FlatTorus.TorusLocalBoundaryLift

/-! # Recovering torus vector measures from metric current tests -/

namespace MinMax.FlatTorus

open MeasureTheory Set
open MinMax.MetricCurrent
open scoped ContDiff

variable {basis : LatticeBasis}

private theorem exists_test_of_smooth_periodic {f : Torus basis → ℝ}
    (hf : ContDiff ℝ 1 (fun p : Plane => f (p : Torus basis))) :
    ∃ F : LipschitzTest (Torus basis), F.toFun = f := by
  obtain ⟨K, hK⟩ := exists_lipschitzWith_periodicLift hf
  exact ⟨⟨f, K, lipschitzWith_of_torusLift f hK⟩, rfl⟩

/-- Multiples of a constant lattice covector are sums of two periodic
forms `f dπ`, using the sine and cosine of the associated lattice phase. -/
private theorem exists_metric_tests_of_latticeCovector (z : lattice basis)
    (a : C(Torus basis, ℝ)) (ha : ContDiff ℝ 1 (fun p : Plane => a (p : Torus basis))) :
    ∃ (f g π ρ : LipschitzTest (Torus basis))
      (_hπ : ContDiff ℝ 2 (fun p : Plane => π (p : Torus basis)))
      (_hρ : ContDiff ℝ 2 (fun p : Plane => ρ (p : Torus basis))),
      (∀ q, a q = 0 → f q = 0 ∧ g q = 0) ∧
      ∀ q, a q • (detInBasis basis z).toContinuousLinearMap =
        (f q • testDerivative π q) + (g q • testDerivative ρ q) := by
  let phase : Plane →L[ℝ] ℝ := (2 * Real.pi) • (detInBasis basis z).toContinuousLinearMap
  let C (q : Torus basis) : ℝ := (torusCharacter basis z q).re
  let S (q : Torus basis) : ℝ := (torusCharacter basis z q).im
  have hC (p : Plane) : C (p : Torus basis) = Real.cos (phase p) := by
    rw [show C (p : Torus basis) = (torusCharacter basis z (p : Torus basis)).re from rfl,
      torusCharacter_coe, Complex.exp_ofReal_mul_I_re]
    rfl
  have hS (p : Plane) : S (p : Torus basis) = Real.sin (phase p) := by
    rw [show S (p : Torus basis) = (torusCharacter basis z (p : Torus basis)).im from rfl,
      torusCharacter_coe, Complex.exp_ofReal_mul_I_im]
    rfl
  have hC₂ : ContDiff ℝ 2 (fun p : Plane => C (p : Torus basis)) := by
    simp_rw [hC]
    exact Real.contDiff_cos.comp phase.contDiff
  have hS₂ : ContDiff ℝ 2 (fun p : Plane => S (p : Torus basis)) := by
    simp_rw [hS]
    exact Real.contDiff_sin.comp phase.contDiff
  have hC₁ := hC₂.of_le (show (1 : WithTop ENat) ≤ 2 by norm_num)
  have hS₁ := hS₂.of_le (show (1 : WithTop ENat) ≤ 2 by norm_num)
  let c : ℝ := (2 * Real.pi)⁻¹
  have hc : ContDiff ℝ 1 (fun _ : Plane => c) := contDiff_const
  obtain ⟨f, hf⟩ := exists_test_of_smooth_periodic (f := fun q => a q * C q * c) ((ha.mul hC₁).mul hc)
  obtain ⟨g, hg⟩ := exists_test_of_smooth_periodic (f := fun q => -(a q * S q * c))
    (((ha.mul hS₁).mul hc).neg)
  obtain ⟨π, hπ⟩ := exists_test_of_smooth_periodic hS₁
  obtain ⟨ρ, hρ⟩ := exists_test_of_smooth_periodic hC₁
  refine ⟨f, g, π, ρ, by simpa only [hπ] using hS₂, by simpa only [hρ] using hC₂, ?_, ?_⟩
  · intro q hq
    simp [hf, hg, hq]
  intro q
  obtain ⟨p, rfl⟩ := QuotientAddGroup.mk_surjective q
  rw [hf, hg, hπ, hρ, testDerivative_coe, testDerivative_coe]
  simp only [hC, hS]
  rw [(phase.hasFDerivAt.sin).fderiv, (phase.hasFDerivAt.cos).fderiv]
  ext v
  simp only [add_apply, smul_apply, smul_eq_mul]
  have hD : phase v = (2 * Real.pi) * detInBasis basis z v := rfl
  have htrig := Real.sin_sq_add_cos_sq (phase p)
  have hp : 2 * Real.pi ≠ 0 := by positivity
  rw [hD, show (detInBasis basis z).toContinuousLinearMap v = detInBasis basis z v from rfl]
  dsimp only [c]
  field_simp [hp]
  linear_combination -(a (p : Torus basis) * detInBasis basis z v) * htrig

/-- Scalar metric tests with coefficient supported in an open set determine
the restriction of the underlying vector measure to that set. -/
theorem RepresentsTorusVectorMeasure.restrict_vectorMeasure_eq
    {T S : MetricOneCurrent (Torus basis)} {U V : VectorMeasure (Torus basis) Plane}
    [IsFiniteMeasure U.variation] [IsFiniteMeasure V.variation]
    (hT : RepresentsTorusVectorMeasure T U) (hS : RepresentsTorusVectorMeasure S V)
    {O : Set (Torus basis)} (hO : IsOpen O)
    (hEq : ∀ f π : LipschitzTest (Torus basis), (∀ q, f q ≠ 0 → q ∈ O) →
      T.action f π = S.action f π) : U.restrict O = V.restrict O := by
  have hCov (z : lattice basis) (a : C(Torus basis, ℝ))
      (ha : ContDiff ℝ 1 (fun p : Plane => a (p : Torus basis)))
      (haO : ∀ q, a q ≠ 0 → q ∈ O) :
      let η : ContinuousOneForm basis :=
        ⟨fun q => a q • (detInBasis basis z).toContinuousLinearMap, a.continuous.smul continuous_const⟩
      vectorMeasureOneFormFunctional U η = vectorMeasureOneFormFunctional V η := by
    obtain ⟨f, g, π, ρ, hπ, hρ, hSupp, hDecompose⟩ := exists_metric_tests_of_latticeCovector z a ha
    let F := smoothBoundaryOneForm ⟨f, f.lipschitzWith.continuous⟩ ⟨π, π.lipschitzWith.continuous⟩ hπ
    let G := smoothBoundaryOneForm ⟨g, g.lipschitzWith.continuous⟩ ⟨ρ, ρ.lipschitzWith.continuous⟩ hρ
    have hF : vectorMeasureOneFormFunctional U F = vectorMeasureOneFormFunctional V F := by
      rw [vectorMeasureOneFormFunctional_apply, vectorMeasureOneFormFunctional_apply,
        ← hT f π hπ, ← hS f π hπ, hEq f π (fun q hq => haO q fun hz => hq (hSupp q hz).1)]
    have hG : vectorMeasureOneFormFunctional U G = vectorMeasureOneFormFunctional V G := by
      rw [vectorMeasureOneFormFunctional_apply, vectorMeasureOneFormFunctional_apply,
        ← hT g ρ hρ, ← hS g ρ hρ, hEq g ρ (fun q hq => haO q fun hz => hq (hSupp q hz).2)]
    let η : ContinuousOneForm basis :=
      ⟨fun q => a q • (detInBasis basis z).toContinuousLinearMap, a.continuous.smul continuous_const⟩
    change vectorMeasureOneFormFunctional U η = vectorMeasureOneFormFunctional V η
    have hη : η = F + G := ContinuousMap.ext hDecompose
    rw [hη, map_add, map_add, hF, hG]
  apply torusVectorMeasure_restrict_eq_of_local_smooth_tests hO
  intro η hSupp
  let a : C(Torus basis, ℝ) :=
    ⟨fun q => η.val q (basis 1), (ContinuousLinearMap.apply ℝ ℝ (basis 1)).continuous.comp η.val.continuous⟩
  let b : C(Torus basis, ℝ) :=
    ⟨fun q => -η.val q (basis 0), ((ContinuousLinearMap.apply ℝ ℝ (basis 0)).continuous.comp η.val.continuous).neg⟩
  let F : ContinuousOneForm basis :=
    ⟨fun q => a q • (detInBasis basis (latticeBasisVector basis 0)).toContinuousLinearMap,
      a.continuous.smul continuous_const⟩
  let G : ContinuousOneForm basis :=
    ⟨fun q => b q • (detInBasis basis (latticeBasisVector basis 1)).toContinuousLinearMap,
      b.continuous.smul continuous_const⟩
  have ha : ContDiff ℝ 1 (fun p : Plane => a (p : Torus basis)) :=
    (ContinuousLinearMap.apply ℝ ℝ (basis 1)).contDiff.comp η.property
  have hb : ContDiff ℝ 1 (fun p : Plane => b (p : Torus basis)) :=
    ((ContinuousLinearMap.apply ℝ ℝ (basis 0)).contDiff.comp η.property).neg
  have haO (q : Torus basis) (hq : a q ≠ 0) : q ∈ O :=
    hSupp (subset_closure (show η.val q ≠ 0 from fun hz => hq (by change η.val q (basis 1) = 0; rw [hz]; rfl)))
  have hbO (q : Torus basis) (hq : b q ≠ 0) : q ∈ O :=
    hSupp (subset_closure (show η.val q ≠ 0 from fun hz => hq (by change -η.val q (basis 0) = 0; rw [hz]; simp)))
  have hη : η.val = F + G := by
    ext q v
    change η.val q v = a q * detInBasis basis (latticeBasisVector basis 0) v +
      b q * detInBasis basis (latticeBasisVector basis 1) v
    simp only [a, b, latticeBasisVector, detInBasis_apply, Module.Basis.repr_self]
    have hv := congrArg (η.val q) (basis.sum_repr v)
    rw [map_sum, Fin.sum_univ_two] at hv
    simp only [map_smul, smul_eq_mul] at hv
    rw [← hv]
    norm_num
    change (basis.repr v) 0 * η.val q (basis 0) + (basis.repr v) 1 * η.val q (basis 1) =
      η.val q (basis 1) * (basis.repr v) 1 + -(-η.val q (basis 0) * (basis.repr v) 0)
    ring
  change vectorMeasureOneFormFunctional U η.val = vectorMeasureOneFormFunctional V η.val
  rw [hη, map_add, map_add, hCov (latticeBasisVector basis 0) a ha haO,
    hCov (latticeBasisVector basis 1) b hb hbO]

/-- Equality on the scalar pairs of a torus metric current determines the
underlying vector measure of finite variation. -/
theorem RepresentsTorusVectorMeasure.vectorMeasure_eq
    {T S : MetricOneCurrent (Torus basis)} {U V : VectorMeasure (Torus basis) Plane}
    [IsFiniteMeasure U.variation] [IsFiniteMeasure V.variation]
    (hT : RepresentsTorusVectorMeasure T U) (hS : RepresentsTorusVectorMeasure S V)
    (hEq : T.action = S.action) : U = V := by
  simpa only [VectorMeasure.restrict_univ] using hT.restrict_vectorMeasure_eq hS isOpen_univ
    (fun f π _ => congrFun (congrFun hEq f) π)

end MinMax.FlatTorus
