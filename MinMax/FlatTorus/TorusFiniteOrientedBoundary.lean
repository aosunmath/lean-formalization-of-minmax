import MinMax.FlatTorus.PlaneVectorMeasurePolar
import MinMax.FlatTorus.TorusLipschitzTestApproximation
import MinMax.FlatTorus.TorusPolyhedralEndpoints

/-! # Testing the finite oriented endpoints of a torus vector measure -/

namespace MinMax.FlatTorus

open Filter MeasureTheory Set Topology

variable {basis : LatticeBasis}

/-- A finite signed collection of atoms is the distributional endpoint of
an oriented measure if it gives the evaluation on all smooth exact forms. -/
def HasTorusFiniteOrientedBoundary (U : VectorMeasure (Torus basis) Plane) (d : Torus basis →₀ ℤ) : Prop :=
  ∀ ψ : C(Torus basis, ℝ), ψ ∈ differentiableTestAlgebra basis →
    vectorMeasureOneFormEval U (testDerivative ψ) = endpointEval ψ d

/-- A finite oriented endpoint acts on every unit Lipschitz test with
absolute value at most the variation of the original vector measure. -/
theorem HasTorusFiniteOrientedBoundary.abs_endpointEval_le_variation
    {U : VectorMeasure (Torus basis) Plane} [IsFiniteMeasure U.variation] {d : Torus basis →₀ ℤ}
    (hU : HasTorusFiniteOrientedBoundary U d) (f : Torus basis → ℝ) (hf : LipschitzWith 1 f) :
    |endpointEval f d| ≤ U.variation.real univ := by
  let ε (n : ℕ) : ℝ := 1 / ((n : ℝ) + 1)
  have hε (n : ℕ) : 0 < ε n := by dsimp only [ε]; positivity
  choose ψ hSmooth hD hDist using fun n => exists_smoothTorusTest_approximation_of_lipschitzWith_one f hf (hε n)
  have hψ (n : ℕ) : ψ n ∈ differentiableTestAlgebra basis := by
    change ContDiff ℝ 1 (fun p : Plane => ψ n (p : Torus basis))
    exact (hSmooth n).of_le (by simp)
  have hNear (q : Torus basis) : Tendsto (fun n => ψ n q) atTop (𝓝 (f q)) := by
    apply tendsto_iff_dist_tendsto_zero.mpr
    exact squeeze_zero (fun _ => dist_nonneg) (fun n => (hDist n q).le)
      tendsto_one_div_add_atTop_nhds_zero_nat
  have hLim : Tendsto (fun n => endpointEval (ψ n) d) atTop (𝓝 (endpointEval f d)) := by
    change Tendsto (fun n => ∑ q ∈ d.support, d q • ψ n q) atTop
      (𝓝 (∑ q ∈ d.support, d q • f q))
    exact tendsto_finsetSum _ (fun q _ => (hNear q).const_smul (d q))
  apply le_of_tendsto (continuous_abs.continuousAt.tendsto.comp hLim)
  filter_upwards [] with n
  change |endpointEval (ψ n) d| ≤ _
  rw [← hU (ψ n) (hψ n)]
  simpa only [one_mul] using
    abs_vectorMeasureOneFormEval_le U (continuous_testDerivative (hψ n)).measurable (hD n)

theorem HasTorusFiniteOrientedBoundary.degree_eq_zero
    {U : VectorMeasure (Torus basis) Plane} {d : Torus basis →₀ ℤ}
    (hU : HasTorusFiniteOrientedBoundary U d) : torusEndpointDegree basis d = 0 := by
  have hDer : testDerivative (1 : C(Torus basis, ℝ)) = 0 := by
    ext q v
    simp [testDerivative]
  have hTest := hU 1 (differentiableTestAlgebra basis).one_mem
  rw [hDer] at hTest
  have hZero : vectorMeasureOneFormEval U (0 : Torus basis → Plane →L[ℝ] ℝ) = 0 := by
    simp [vectorMeasureOneFormEval]
  rw [hZero] at hTest
  have hCast : (torusEndpointDegree basis d : ℝ) = endpointEval (1 : C(Torus basis, ℝ)) d := by
    change (Int.cast (∑ q ∈ d.support, d q • (1 : ℤ)) : ℝ) = ∑ q ∈ d.support, d q • (1 : ℝ)
    simp [zsmul_eq_mul]
  exact_mod_cast hCast.trans hTest.symm

end MinMax.FlatTorus
