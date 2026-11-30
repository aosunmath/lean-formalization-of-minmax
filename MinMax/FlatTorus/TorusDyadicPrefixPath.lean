import MinMax.FlatTorus.TorusDyadicPrefixMesh
import MinMax.FlatTorus.MassContinuousSweepoutLowerBounds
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

/-- A controlled dyadic prefix mesh gives a mass-continuous path with its
perimeter and flat distance bounded by the corresponding vertex bounds. -/
theorem torusMass_path_of_dyadicPrefix_mesh
    (u : IndicatorFilling (latticeArea basis))
    (U : VectorMeasure (Torus basis) Plane) (o : Plane) {r : ℝ} (hr : 0 < r)
    (hMass : ∀ n k : ℕ, k ≤ 4 ^ n →
      (torusAreaDensityPerimeter (torusDyadicPrefixFilling u o r n k).val).toReal ≤
        U.variation.real ((fun p : Plane => (p : Torus basis)) '' planarDyadicSquare o r) +
          (2 * planarBoxRestrictionConstant) * (3 * r) ∧
      torusAreaDensityPerimeter (torusDyadicPrefixFilling u o r n k).val ≠ ⊤)
    (hRefine : ∀ n m k t : ℕ, k < 4 ^ n → t ≤ 4 ^ m →
      (torusFillingMassCost (torusDyadicPrefixFilling u o r (n + m) (4 ^ m * k + t))
        (torusDyadicPrefixFilling u o r n k)).toReal ≤ torusDyadicCellError U.variation o r n)
    (hError : Tendsto (torusDyadicCellError U.variation o r) atTop (𝓝 0)) :
    letI := torusIndicatorMassMetric (basis := basis)
      ∃ z : FinitePerimeterIndicatorClass basis,
        z.val = IndicatorFilling.project (latticeArea basis) (torusDyadicPrefixFilling u o r 0 1) ∧
        ∃ γ : Path (finitePerimeterIndicatorClass (emptyFinitePerimeterFilling basis)) z,
          (∀ t, torusFinitePerimeterClassPerimeter (γ t) ≤
            U.variation.real ((fun p : Plane => (p : Torus basis)) '' planarDyadicSquare o r) +
              (2 * planarBoxRestrictionConstant) * (3 * r)) ∧
          ∀ t, torusIndicatorFlatDist (γ t).val
            (finitePerimeterIndicatorClass (emptyFinitePerimeterFilling basis)).val ≤ ‖u.val‖ := by
  classical
  let _ := torusIndicatorMassMetric (basis := basis)
  let _ := completeSpace_torusIndicatorMassMetric (basis := basis)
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
  let _ := torusIndicatorFlatMetric (basis := basis)
  let S := {a : FinitePerimeterIndicatorClass basis | torusFinitePerimeterClassPerimeter a ≤ M ∧
    torusIndicatorFlatDist a.val empty.val ≤ ‖u.val‖}
  have hClosed : IsClosed S :=
    (isClosed_le lipschitzWith_torusFinitePerimeterClassPerimeter.continuous continuous_const).inter
      (isClosed_le ((lipschitzWith_flatClass_of_torusMass (basis := basis)).continuous.dist
        continuous_const) continuous_const)
  have hVertex (n k : ℕ) (hk : k ≤ 4 ^ n) : g n k ∈ S := by
    refine ⟨?_, ?_⟩
    · unfold torusFinitePerimeterClassPerimeter
      rw [hVal n k hk, torusIndicatorClassPerimeter_project]
      exact (hMass n k hk).1
    · change torusIndicatorFlatDist (g n k).val
        (IndicatorFilling.project (latticeArea basis) (emptyFinitePerimeterFilling basis).val) ≤ ‖u.val‖
      rw [hVal n k hk, torusIndicatorFlatDist_project]
      refine (torusFillingFlatCost_comparison _ _).1.trans ((min_le_left _ _).trans ?_)
      change ‖(torusDyadicPrefixFilling u o r n k).val - 0‖ ≤ ‖u.val‖
      simpa only [torusDyadicPrefixFilling, torusRestrictedFilling, sub_zero] using norm_densitySplice_sub_left_le
        ((fun p : Plane => (p : Torus basis)) '' planarDyadicPrefix o r n k)
        (measurableSet_image_torusProjection (measurableSet_planarDyadicPrefix _ _ _ _)) 0 u.val
  obtain ⟨γ, _, hγ⟩ := exists_path_of_quaternary_meshes_mem_closed g E empty (g 0 1)
    hError hAdj hRefine' hZero hOne S hClosed hVertex
  exact ⟨g 0 1, hVal 0 1 (by decide), γ, fun t => (hγ t).1, fun t => (hγ t).2⟩

/-- At one square scale depending only on the lattice, the mass-path
construction applies to every finite-perimeter torus indicator. -/
theorem exists_uniform_torusMass_dyadicSquare_paths (basis : LatticeBasis) :
    letI := torusIndicatorMassMetric (basis := basis)
    ∃ R : ℝ, 0 < R ∧ ∀ r : ℝ, 0 < r → 2 * r < R →
      ∀ (u : IndicatorFilling (latticeArea basis))
        (U : VectorMeasure (Torus basis) Plane), ∀ [IsFiniteMeasure U.variation],
        (∀ ω : SmoothTorusOneForm basis, areaDensityBoundary ω.val ω.property u.val =
          vectorMeasureOneFormEval U ω.val) → ∀ o : Plane,
      ∃ z : FinitePerimeterIndicatorClass basis,
        z.val = IndicatorFilling.project (latticeArea basis) (torusDyadicPrefixFilling u o r 0 1) ∧
        ∃ γ : Path (finitePerimeterIndicatorClass (emptyFinitePerimeterFilling basis)) z,
          (∀ t, torusFinitePerimeterClassPerimeter (γ t) ≤
            U.variation.real ((fun p : Plane => (p : Torus basis)) '' planarDyadicSquare o r) +
              (2 * planarBoxRestrictionConstant) * (3 * r)) ∧
          ∀ t, torusIndicatorFlatDist (γ t).val
            (finitePerimeterIndicatorClass (emptyFinitePerimeterFilling basis)).val ≤ ‖u.val‖ := by
  let _ := torusIndicatorMassMetric (basis := basis)
  obtain ⟨R, hR, hChart⟩ := exists_uniform_torusDyadicPrefixPerimeter_chart basis
  refine ⟨R, hR, fun r hr hSmall u U _ hU o => ?_⟩
  obtain ⟨hInj, hBound⟩ := hChart u U hU o
  obtain ⟨hMass, hRefine, hError⟩ := torusDyadicPrefix_mass_mesh_of_chart u U hU o hr hSmall hInj hBound
  exact torusMass_path_of_dyadicPrefix_mesh u U o hr hMass hRefine hError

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
          (∀ t, torusFinitePerimeterClassPerimeter (γ t) ≤
            U.variation.real ((fun p : Plane => (p : Torus basis)) '' planarDyadicSquare o r) +
              (2 * planarBoxRestrictionConstant) * (3 * r)) ∧
          ∀ t, torusIndicatorFlatDist (γ t).val
            (finitePerimeterIndicatorClass (emptyFinitePerimeterFilling basis)).val ≤ ‖u.val‖ := by
  let _ := torusIndicatorMassMetric (basis := basis)
  obtain ⟨R, hR, hUniform⟩ := exists_uniform_torusMass_dyadicSquare_paths basis
  exact ⟨R, hR, fun r hr hSmall => hUniform r hr hSmall u U hU o⟩

end MinMax.FlatTorus
