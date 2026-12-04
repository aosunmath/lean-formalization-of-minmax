import MinMax.FlatTorus.TorusIntegerFlatPresentations
import MinMax.FlatTorus.TorusIntegralFlatEndpointParity
import MinMax.VolumeSpectrum.FlatCurrentAtomicTests
import Mathlib.Analysis.Calculus.FDeriv.Symmetric

/-! # The de Rham boundary of a torus flat current -/

namespace MinMax.FlatTorus

open Filter MeasureTheory Metric Set Topology

variable {basis : LatticeBasis}

/-- A periodic scalar test with two continuous derivatives, so that its
differential belongs to the space of one-form tests. -/
abbrev TorusDeRhamZeroTest (basis : LatticeBasis) :=
  {ψ : C(Torus basis, ℝ) // ContDiff ℝ 2 (fun x : Plane => ψ (x : Torus basis))}

/-- The exact one-form associated to a scalar test. -/
noncomputable def torusDeRhamExactForm (ψ : TorusDeRhamZeroTest basis) :
    SmoothTorusOneForm basis := by
  refine ⟨⟨testDerivative ψ.val, continuous_testDerivative (ψ.property.of_le (by norm_num))⟩, ?_⟩
  change ContDiff ℝ 1 (fun x : Plane => testDerivative ψ.val (x : Torus basis))
  simp only [testDerivative_coe]
  exact ψ.property.fderiv_right (by norm_num)

/-- The exterior differential of an exact form vanishes in the flat
trivialization. -/
@[simp] theorem exteriorDerivativeCoefficient_torusDeRhamExactForm
    (ψ : TorusDeRhamZeroTest basis) (q : Torus basis) :
    exteriorDerivativeCoefficient (torusDeRhamExactForm ψ).val q = 0 := by
  obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective q
  simp only [exteriorDerivativeCoefficient, testDerivative_coe]
  change fderiv ℝ (fun y : Plane => testDerivative ψ.val (y : Torus basis)) x
      (coordinateVector 0) (coordinateVector 1) -
    fderiv ℝ (fun y : Plane => testDerivative ψ.val (y : Torus basis)) x
      (coordinateVector 1) (coordinateVector 0) = 0
  simp only [testDerivative_coe]
  exact sub_eq_zero.mpr (ψ.property.contDiffAt.isSymmSndFDerivAt (by simp) _ _)

/-- Every integrable top-degree current acts by zero on the exterior
derivative of an exact form. -/
@[simp] theorem areaDensityBoundary_torusDeRhamExactForm
    (ψ : TorusDeRhamZeroTest basis) (u : Lp ℝ 1 (latticeArea basis)) :
    areaDensityBoundary (torusDeRhamExactForm ψ).val (torusDeRhamExactForm ψ).property u = 0 := by
  simp [areaDensityBoundary_apply]

/-- Taking the de Rham boundary of a one-current means testing it on exact forms. -/
noncomputable def torusDeRhamBoundary (basis : LatticeBasis) :
    (SmoothTorusOneForm basis → ℝ) →+ (TorusDeRhamZeroTest basis → ℝ) where
  toFun T ψ := T (torusDeRhamExactForm ψ)
  map_zero' := rfl
  map_add' _ _ := rfl

/-- The de Rham boundary of a flat presentation depends only on the
rectifiable part. -/
theorem torusDeRhamBoundary_presentationEval (P : TorusIntegerFlatPresentation basis)
    (ψ : TorusDeRhamZeroTest basis) :
    torusDeRhamBoundary basis (torusIntegerFlatPresentationEval basis P) ψ =
      vectorMeasureOneFormEval P.1.val (testDerivative ψ.val) := by
  change vectorMeasureOneFormEval P.1.val (testDerivative ψ.val) +
    areaDensityBoundary (torusDeRhamExactForm ψ).val (torusDeRhamExactForm ψ).property P.2.val = _
  simp

/-- On presentations with a finite signed endpoint, the de Rham boundary
is the expected action of the signed sum of Dirac masses. -/
theorem torusDeRhamBoundary_presentationEval_eq_endpoint
    (P : TorusIntegerFlatPresentation basis) (d : Torus basis →₀ ℤ)
    (h : HasTorusFiniteOrientedBoundary P.1.val d) (ψ : TorusDeRhamZeroTest basis) :
    torusDeRhamBoundary basis (torusIntegerFlatPresentationEval basis P) ψ =
      endpointEval ψ.val d := by
  rw [torusDeRhamBoundary_presentationEval]
  apply h ψ.val
  change ContDiff ℝ 1 (fun x : Plane => ψ.val (x : Torus basis))
  exact ψ.property.of_le (by norm_num)

/-- A finite signed endpoint is determined by its action on periodic
scalar tests with two continuous derivatives. -/
theorem eq_zero_of_endpointEval_deRhamZeroTests (d : Torus basis →₀ ℤ)
    (h : ∀ ψ : TorusDeRhamZeroTest basis, endpointEval ψ.val d = 0) : d = 0 := by
  classical
  ext a
  by_contra ha
  let S : Set (Torus basis) := ↑(d.support.erase a)
  have hS : IsClosed S := (d.support.erase a).finite_toSet.isClosed
  have haS : a ∈ Sᶜ := by simp [S]
  obtain ⟨f, hf, hfa, hfS⟩ := MinMax.exists_lipschitzTest_vanishing_on_closed S hS a haS
  let ε (n : ℕ) : ℝ := 1 / (n + 1 : ℝ)
  have hε (n : ℕ) : 0 < ε n := by dsimp [ε]; positivity
  choose ψ hSmooth _ hNear using fun n => exists_smoothTorusTest_approximation_of_lipschitzWith_one f hf (hε n)
  have hLim (x : Torus basis) : Tendsto (fun n => ψ n x) atTop (𝓝 (f x)) := by
    apply tendsto_iff_dist_tendsto_zero.mpr
    exact squeeze_zero (fun _ => dist_nonneg) (fun n => (hNear n x).le)
      tendsto_one_div_add_atTop_nhds_zero_nat
  have hEvalLim : Tendsto (fun n => endpointEval (ψ n) d) atTop (𝓝 (endpointEval f d)) := by
    change Tendsto (fun n => ∑ x ∈ d.support, d x • ψ n x) atTop
      (𝓝 (∑ x ∈ d.support, d x • f x))
    exact tendsto_finsetSum _ (fun x _ => (hLim x).const_smul (d x))
  have hZero (n : ℕ) : endpointEval (ψ n) d = 0 :=
    h ⟨ψ n, (hSmooth n).of_le (by simp)⟩
  have he : endpointEval f d = 0 := tendsto_nhds_unique hEvalLim (by simpa only [hZero] using
    (tendsto_const_nhds : Tendsto (fun _ : ℕ => (0 : ℝ)) atTop (𝓝 0)))
  change (∑ x ∈ d.support, d x • f x) = 0 at he
  have hOther : ∀ x ∈ d.support, x ≠ a → d x • f x = (0 : ℝ) := by
    intro x hx hxa
    rw [hfS x (Finset.mem_erase.mpr ⟨hxa, hx⟩), zsmul_zero]
  rw [Finset.sum_eq_single a hOther (fun hn => by rw [Finsupp.notMem_support_iff.mp hn, zero_zsmul]),
    zsmul_eq_mul] at he
  have hd : (d a : ℝ) = 0 := (mul_eq_zero.mp he).resolve_right hfa.ne'
  exact ha (by exact_mod_cast hd)

attribute [local instance] torusAmbientPolyhedralFlatGroup torusIntegralFlatOneMetric

/-- For a flat presentation with finite integral boundary, being a cycle
modulo two is exactly having twice an integral atomic de Rham boundary. -/
theorem torusIntegralFlatOneEndpoint_mk_eq_zero_iff_deRhamBoundary
    (R : TorusIntegerRectifiableOne basis) (u : torusIntegerAreaDensities basis)
    (d : Torus basis →₀ ℤ) (hR : HasTorusFiniteOrientedBoundary R.toVectorMeasure d) :
    torusIntegralFlatOneEndpoint basis
      (QuotientAddGroup.mk (R.toRectifiableMeasure, u) : TorusIntegralFlatOneModTwo basis) = 0 ↔
      ∃ e : Torus basis →₀ ℤ, ∀ ψ : TorusDeRhamZeroTest basis,
        torusDeRhamBoundary basis
          (torusIntegerFlatPresentationEval basis (R.toRectifiableMeasure, u)) ψ =
          2 • endpointEval ψ.val e := by
  rw [torusIntegralFlatOneEndpoint_mk_eq_zero_iff R u d hR]
  have hd (ψ : TorusDeRhamZeroTest basis) :=
    torusDeRhamBoundary_presentationEval_eq_endpoint (R.toRectifiableMeasure, u) d hR ψ
  constructor
  · intro h
    let e := d.mapRange (fun n : ℤ => n / 2) (by simp)
    have he : d = 2 • e := by
      ext q
      obtain ⟨n, hn⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd (d q) 2).mp (h q)
      change d q = 2 • (d q / 2)
      rw [two_nsmul]
      omega
    exact ⟨e, fun ψ => by rw [hd, he, map_nsmul]⟩
  · rintro ⟨e, he⟩
    have hz : d - 2 • e = 0 := eq_zero_of_endpointEval_deRhamZeroTests _ (fun ψ => by
      rw [map_sub, map_nsmul, ← hd, he, sub_self])
    have heq := sub_eq_zero.mp hz
    intro q
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd (d q) 2).mpr
    rw [heq, two_nsmul, Finsupp.add_apply]
    exact ⟨e q, by omega⟩

end MinMax.FlatTorus
