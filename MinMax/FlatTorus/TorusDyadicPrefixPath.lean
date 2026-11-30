import MinMax.FlatTorus.TorusDyadicPrefixMesh
import MinMax.FlatTorus.TorusMassCompactness
import MinMax.VolumeSpectrum.DyadicParameterPath

/-!
# A mass-continuous path for a localized torus modification

The ordered prefix restrictions give a path from the empty class to the
restriction of the original indicator to an injectively projected square.
-/

namespace MinMax.FlatTorus

open Filter MeasureTheory Set Topology
open scoped unitInterval

variable {basis : LatticeBasis}

/-- Cutting out an indicator on a sufficiently small projected square can
be performed by a mass-continuous path with a uniform perimeter bound. -/
theorem exists_torusMass_path_of_dyadicSquare
    (u : IndicatorFilling (latticeArea basis))
    (U : VectorMeasure (Torus basis) Plane) [IsFiniteMeasure U.variation]
    (hU : ∀ ω : SmoothTorusOneForm basis, areaDensityBoundary ω.val ω.property u.val =
      vectorMeasureOneFormEval U ω.val) (o : Plane) :
    letI := torusIndicatorMassMetric (basis := basis)
    ∃ R : ℝ, 0 < R ∧ ∀ r : ℝ, 0 < r → 2 * r < R →
      ∃ z : FinitePerimeterIndicatorClass basis,
        z.val = IndicatorFilling.project (latticeArea basis) (torusDyadicPrefixFilling u o r 0 1) ∧
        ∃ γ : Path (finitePerimeterIndicatorClass (emptyFinitePerimeterFilling basis)) z,
          ∀ t, torusFinitePerimeterClassPerimeter (γ t) ≤
            U.variation.real ((fun p : Plane => (p : Torus basis)) '' planarDyadicSquare o r) +
              (2 * planarBoxRestrictionConstant) * (3 * r) := by
  classical
  let _ := torusIndicatorMassMetric (basis := basis)
  let _ := completeSpace_torusIndicatorMassMetric (basis := basis)
  obtain ⟨R, hR, hMesh⟩ := exists_torusDyadicPrefix_mass_mesh u U hU o
  refine ⟨R, hR, fun r hr hSmall => ?_⟩
  obtain ⟨hMass, hRefine, hError⟩ := hMesh r hr hSmall
  let E := torusDyadicCellError U.variation o r
  let M := U.variation.real ((fun p : Plane => (p : Torus basis)) '' planarDyadicSquare o r) +
    (2 * planarBoxRestrictionConstant) * (3 * r)
  let empty := finitePerimeterIndicatorClass (emptyFinitePerimeterFilling basis)
  let g (n k : ℕ) : FinitePerimeterIndicatorClass basis :=
    if hk : k ≤ 4 ^ n then
      finitePerimeterIndicatorClass ⟨torusDyadicPrefixFilling u o r n k, (hMass n k hk).2⟩
    else empty
  have hVal (n k : ℕ) (hk : k ≤ 4 ^ n) : (g n k).val =
      IndicatorFilling.project (latticeArea basis) (torusDyadicPrefixFilling u o r n k) := by
    simp only [g, dite_eq_left hk, finitePerimeterIndicatorClass]
  have hDist {n k m j : ℕ} (hk : k ≤ 4 ^ n) (hj : j ≤ 4 ^ m) :
      dist (g n k) (g m j) = (torusFillingMassCost (torusDyadicPrefixFilling u o r n k)
        (torusDyadicPrefixFilling u o r m j)).toReal := by
    change torusIndicatorMassDist (g n k) (g m j) = _
    simp only [g, dite_eq_left hk, dite_eq_left hj, torusIndicatorMassDist_project]
  have hZero (n : ℕ) : g n 0 = empty := by
    apply FinitePerimeterIndicatorClass.ext
    rw [hVal n 0 (Nat.zero_le _), torusDyadicPrefixFilling_zero]
    rfl
  have hOne (n : ℕ) : g n (4 ^ n) = g 0 1 := by
    apply FinitePerimeterIndicatorClass.ext
    rw [hVal n (4 ^ n) le_rfl, hVal 0 1 (by decide), torusDyadicPrefixFilling_full u o hr.le n]
  have hAdj (n k : ℕ) (hk : k < 4 ^ n) : dist (g n k) (g n (k + 1)) ≤ E n := by
    rw [dist_comm, hDist (Nat.succ_le_of_lt hk) hk.le]
    simpa only [Nat.add_zero, pow_zero, one_mul] using hRefine n 0 k 1 hk le_rfl
  have hRefine' (n m : ℕ) (t : I) :
      dist (g n (quaternaryParameterIndex n t))
        (g (n + m) (quaternaryParameterIndex (n + m) t)) ≤ E n := by
    let k := quaternaryParameterIndex n t
    let j := quaternaryParameterIndex (n + m) t
    let q : ℕ := 4 ^ m
    have hk : k ≤ 4 ^ n := quaternaryParameterIndex_le n t
    have hj : j ≤ 4 ^ (n + m) := quaternaryParameterIndex_le (n + m) t
    have hParent : j / q = k := quaternaryParameterIndex_add_div_pow_four n m t
    have hIndex : 4 ^ m * k + j % q = j := by
      change q * k + j % q = j
      rw [← hParent, Nat.add_comm]
      exact Nat.mod_add_div _ _
    change dist (g n k) (g (n + m) j) ≤ E n
    rcases lt_or_eq_of_le hk with hlt | heq
    · have ht : j % q ≤ q := (Nat.mod_lt _ (by dsimp [q]; positivity)).le
      rw [dist_comm, hDist hj hk]
      simpa only [hIndex] using hRefine n m k (j % q) hlt ht
    · have hPow : 4 ^ m * k = 4 ^ (n + m) := by rw [heq, pow_add, Nat.mul_comm]
      have hjEq : j = 4 ^ (n + m) := by omega
      rw [heq, hjEq, hOne n, hOne (n + m), dist_self]
      exact torusDyadicCellError_nonneg U.variation o hr.le n
  obtain ⟨γ, hγ⟩ := exists_path_of_quaternary_meshes g E empty (g 0 1)
    hError hAdj hRefine' hZero hOne
  refine ⟨g 0 1, hVal 0 1 (by decide), γ, fun t => ?_⟩
  have hBound (n : ℕ) : torusFinitePerimeterClassPerimeter (γ t) ≤ M + E n := by
    let k := quaternaryParameterIndex n t
    have hk : k ≤ 4 ^ n := quaternaryParameterIndex_le n t
    have h := (abs_le.mp (abs_classPerimeter_sub_le_massDist (γ t) (g n k))).2
    have hNear : torusIndicatorMassDist (γ t) (g n k) ≤ E n := by
      change dist (γ t) (g n k) ≤ E n
      rw [dist_comm]
      exact hγ n t
    have hg : torusFinitePerimeterClassPerimeter (g n k) ≤ M := by
      unfold torusFinitePerimeterClassPerimeter
      rw [hVal n k hk, torusIndicatorClassPerimeter_project]
      exact (hMass n k hk).1
    linarith
  have hLim : Tendsto (fun n => M + E n) atTop (𝓝 M) := by
    simpa only [add_zero] using hError.const_add M
  exact ge_of_tendsto hLim (Eventually.of_forall hBound)

end MinMax.FlatTorus
