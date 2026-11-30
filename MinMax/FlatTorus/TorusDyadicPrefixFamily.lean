import MinMax.FlatTorus.TorusDyadicPrefixPath

/-!
# Joint dyadic paths for torus indicator families

Uniformly small variation in small balls controls all errors in a compact
family of prefix refinements. The remaining input is continuity at each
fixed prefix.
-/

namespace MinMax.FlatTorus

open Filter MeasureTheory Metric Set Topology
open scoped ENNReal unitInterval

variable {basis : LatticeBasis}

/-- At a uniform chart scale, continuous prefix vertices and uniform no
concentration give a jointly mass-continuous family of localized paths. -/
theorem exists_torusMass_dyadicPrefixFamily_of_continuous_vertices
    {X : Type*} [TopologicalSpace X] :
    letI := torusIndicatorMassMetric (basis := basis)
    ∃ R > 0, ∀ (f : X → IndicatorFilling (latticeArea basis)) (U : X → VectorMeasure (Torus basis) Plane),
      ∀ [∀ x, IsFiniteMeasure (U x).variation],
      (∀ x (ω : SmoothTorusOneForm basis), areaDensityBoundary ω.val ω.property (f x).val =
        vectorMeasureOneFormEval (U x) ω.val) →
      (∀ ε : ℝ, 0 < ε → ∃ δ > 0, ∀ x q, (U x).variation (ball q δ) < ENNReal.ofReal ε) →
      ∀ (o : Plane) (r : ℝ), 0 < r → 2 * r < R →
      ∀ g : ℕ → ℕ → X → FinitePerimeterIndicatorClass basis,
        (∀ n k, k ≤ 4 ^ n → Continuous (g n k)) →
        (∀ n k x, k ≤ 4 ^ n → (g n k x).val =
          IndicatorFilling.project (latticeArea basis) (torusDyadicPrefixFilling (f x) o r n k)) →
        ∃ p : C(X × I, FinitePerimeterIndicatorClass basis),
          (∀ x, p (x, 0) = finitePerimeterIndicatorClass (emptyFinitePerimeterFilling basis)) ∧
          (∀ x, p (x, 1) = g 0 1 x) ∧
          ∀ x t, torusFinitePerimeterClassPerimeter (p (x, t)) ≤
            (U x).variation.real ((fun z : Plane => (z : Torus basis)) '' planarDyadicSquare o r) +
              (2 * planarBoxRestrictionConstant) * (3 * r) := by
  let _ := torusIndicatorMassMetric (basis := basis)
  let _ := completeSpace_torusIndicatorMassMetric (basis := basis)
  obtain ⟨R, hR, hChart⟩ := exists_uniform_torusDyadicPrefixPerimeter_chart basis
  refine ⟨R, hR, fun f U _ hU hBalls o r hr hRr g hCont hVal => ?_⟩
  let E (x : X) := torusDyadicCellError (U x).variation o r
  let M (x : X) := (U x).variation.real ((fun z : Plane => (z : Torus basis)) '' planarDyadicSquare o r) +
    (2 * planarBoxRestrictionConstant) * (3 * r)
  have hMesh (x : X) := by
    obtain ⟨hInj, hBound⟩ := hChart (f x) (U x) (hU x) o
    exact torusDyadicPrefix_mass_mesh_of_chart (f x) (U x) (hU x) o hr hRr hInj hBound
  let z := finitePerimeterIndicatorClass (emptyFinitePerimeterFilling basis)
  have h₀ (x : X) (n : ℕ) : g n 0 x = z := by
    apply FinitePerimeterIndicatorClass.ext
    rw [hVal n 0 x (Nat.zero_le _), torusDyadicPrefixFilling_zero]
    rfl
  have h₁ (x : X) (n : ℕ) : g n (4 ^ n) x = g 0 1 x := by
    apply FinitePerimeterIndicatorClass.ext
    rw [hVal n (4 ^ n) x le_rfl, hVal 0 1 x (by decide), torusDyadicPrefixFilling_full _ o hr.le n]
  have hDist (x : X) {n k m j : ℕ} (hk : k ≤ 4 ^ n) (hj : j ≤ 4 ^ m) :
      dist (g n k x) (g m j x) = (torusFillingMassCost
        (torusDyadicPrefixFilling (f x) o r n k) (torusDyadicPrefixFilling (f x) o r m j)).toReal := by
    let a : FinitePerimeterFilling basis := ⟨_, ((hMesh x).1 n k hk).2⟩
    let b : FinitePerimeterFilling basis := ⟨_, ((hMesh x).1 m j hj).2⟩
    have ha : g n k x = finitePerimeterIndicatorClass a := FinitePerimeterIndicatorClass.ext (hVal n k x hk)
    have hb : g m j x = finitePerimeterIndicatorClass b := FinitePerimeterIndicatorClass.ext (hVal m j x hj)
    change torusIndicatorMassDist (g n k x) (g m j x) = _
    rw [ha, hb, torusIndicatorMassDist_project]
  have hBlock (x : X) (n m k j : ℕ) (hk : k < 4 ^ n) (hj : j ≤ 4 ^ m) :
      dist (g n k x) (g (n + m) (4 ^ m * k + j) x) ≤ E x n := by
    rw [dist_comm, hDist x (quaternaryRefinedIndex_le n m k j hk hj) hk.le]
    exact (hMesh x).2.1 n m k j hk hj
  have hEst (x : X) := quaternaryMesh_estimates_of_internal_block (fun n k => g n k x) (E x) (g 0 1 x)
    (torusDyadicCellError_nonneg (U x).variation o hr.le) (h₁ x) (hBlock x)
  have hErr (ε : ℝ) (hε : 0 < ε) : ∀ᶠ n in atTop, ∀ x, E x n < ε :=
    eventually_torusDyadicCellError_lt_of_uniform_small_balls (fun x => (U x).variation) hBalls o r hε
  obtain ⟨p, hp, hClose⟩ := exists_continuous_family_of_uniformly_compatible_quaternary_meshes
    g E (fun _ => z) (g 0 1) hCont hErr (fun x => (hEst x).1) (fun x => (hEst x).2) h₀ h₁
  refine ⟨p, (fun x => (hp x).1), (fun x => (hp x).2), fun x t => ?_⟩
  have hLimit : Tendsto (fun n => g n (quaternaryParameterIndex n t) x) atTop (𝓝 (p (x, t))) :=
    tendsto_iff_dist_tendsto_zero.mpr (squeeze_zero (fun _ => dist_nonneg) (fun n => hClose x n t) (hMesh x).2.2)
  apply (isClosed_le lipschitzWith_torusFinitePerimeterClassPerimeter.continuous continuous_const :
    IsClosed {a : FinitePerimeterIndicatorClass basis | torusFinitePerimeterClassPerimeter a ≤ M x}).mem_of_tendsto hLimit
  refine Eventually.of_forall fun n => ?_
  let k := quaternaryParameterIndex n t
  have hk : k ≤ 4 ^ n := quaternaryParameterIndex_le n t
  change torusFinitePerimeterClassPerimeter (g n k x) ≤ M x
  unfold torusFinitePerimeterClassPerimeter
  rw [hVal n k x hk, torusIndicatorClassPerimeter_project]
  exact ((hMesh x).1 n k hk).1

end MinMax.FlatTorus
