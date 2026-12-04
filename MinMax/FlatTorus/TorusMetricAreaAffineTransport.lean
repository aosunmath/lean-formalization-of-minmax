import MinMax.FlatTorus.AffineAreaTrace
import MinMax.FlatTorus.AffineDensityRepresentatives
import MinMax.FlatTorus.TorusMetricAreaCurrent
import MinMax.FlatTorus.TorusRectifiableMetricCurrentRestriction
import Mathlib.Analysis.Calculus.FDeriv.Equiv

/-!
# Affine transport of torus metric area actions

The derivative of an arbitrary Lipschitz torus test transforms pointwise under
an affine isometry because its linear part is a continuous linear equivalence.
Consequently the wedge of two test derivatives acquires the determinant, and
the signed affine transport of an `L¹` density acts by pulling all three tests
back along the affine torus homeomorphism.
-/

namespace MinMax.FlatTorus.AffineTorusAction

open Function MeasureTheory
open MinMax.MetricCurrent

variable {G : Type*} [Group G] {basis : LatticeBasis} (A : AffineTorusAction G basis)

/-- Precomposition of a Lipschitz torus test by an affine torus isometry. -/
noncomputable def pullbackLipschitzTest (g : G) (f : LipschitzTest (Torus basis)) :
    LipschitzTest (Torus basis) :=
  f.comp (A.smulHomeomorph g) (A.lipschitzWith_smulHomeomorph g)

@[simp] theorem pullbackLipschitzTest_apply (g : G) (f : LipschitzTest (Torus basis))
    (q : Torus basis) :
    A.pullbackLipschitzTest g f q = f (A.smulHomeomorph g q) :=
  rfl

/-- The periodic-lift derivative of a Lipschitz test obeys the affine chain
rule at every point.  This includes nondifferentiability points because
precomposition is by a continuous linear equivalence. -/
theorem testDerivative_pullbackLipschitzTest (g : G)
    (f : LipschitzTest (Torus basis)) (q : Torus basis) :
    testDerivative (A.pullbackLipschitzTest g f) q =
      (testDerivative f (A.smulHomeomorph g q)).comp
        (A.linear g).toContinuousLinearEquiv.toContinuousLinearMap := by
  obtain ⟨t, ht⟩ := QuotientAddGroup.mk_surjective (A.translation g)
  obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective q
  let L := (A.linear g).toContinuousLinearEquiv
  let F : Plane → ℝ := fun y => f (y : Torus basis)
  have he (y : Plane) : A.smulHomeomorph g (y : Torus basis) =
      ((L y + t : Plane) : Torus basis) :=
    A.smul_homeomorph_lift g t ht y
  rw [testDerivative_coe, he x, testDerivative_coe]
  simp only [pullbackLipschitzTest, LipschitzTest.comp, Function.comp_apply]
  simp_rw [he]
  change fderiv ℝ (fun y : Plane => F (L y + t)) x =
    (fderiv ℝ F (L x + t)).comp (L : Plane →L[ℝ] Plane)
  have hcomp := L.comp_right_fderiv (𝕜 := ℝ)
    (f := fun y : Plane => F (y + t)) (x := x)
  have hshift := fderiv_comp_add_right (𝕜 := ℝ) (f := F) (x := L x) t
  rw [hshift] at hcomp
  simpa only [Function.comp_def] using hcomp

/-- The wedge of two covectors precomposed with a planar linear isometry is
multiplied by the determinant of that isometry. -/
theorem planeWedge_comp_linear (g : G) (α β : Plane →L[ℝ] ℝ) :
    planeWedge
        (α.comp (A.linear g).toContinuousLinearEquiv.toContinuousLinearMap)
        (β.comp (A.linear g).toContinuousLinearEquiv.toContinuousLinearMap) =
      LinearMap.det (A.linear g).toLinearMap * planeWedge α β := by
  let L := (A.linear g).toContinuousLinearEquiv.toContinuousLinearMap
  have hcoords (v : Plane) :
      v 0 • coordinateVector 0 + v 1 • coordinateVector 1 = v := by
    ext i
    fin_cases i <;> simp [coordinateVector]
  have heval (γ : Plane →L[ℝ] ℝ) (v : Plane) :
      γ v = v 0 * γ (coordinateVector 0) + v 1 * γ (coordinateVector 1) := by
    calc
      γ v = γ (v 0 • coordinateVector 0 + v 1 • coordinateVector 1) :=
        congrArg γ (hcoords v).symm
      _ = _ := by simp only [map_add, map_smul, smul_eq_mul]
  have hL : L.toLinearMap = (A.linear g).toLinearMap := by
    ext v i
    rfl
  have hdet := parallelogramDet_of_linear_images L.toLinearMap
  have hval (v : Plane) : L.toLinearMap v = L v := rfl
  simp only [hval] at hdet
  change
    α (L (coordinateVector 0)) * β (L (coordinateVector 1)) -
        α (L (coordinateVector 1)) * β (L (coordinateVector 0)) =
      LinearMap.det (A.linear g).toLinearMap *
        (α (coordinateVector 0) * β (coordinateVector 1) -
          α (coordinateVector 1) * β (coordinateVector 0))
  rw [heval α (L (coordinateVector 0)), heval β (L (coordinateVector 1)),
    heval α (L (coordinateVector 1)), heval β (L (coordinateVector 0))]
  rw [← hL]
  rw [← hdet]
  simp only [parallelogramDet]
  ring

/-- Signed affine transport of an `L¹` top density acts by precomposing the
coefficient and both coordinate tests with the affine torus homeomorphism. -/
theorem torusDensityCurrentAction_transportDensity (g : G)
    (u : Lp ℝ 1 (latticeArea basis))
    (f π₁ π₂ : LipschitzTest (Torus basis)) :
    torusDensityCurrentAction
        (A.transportDensity g (LinearMap.det (A.linear g).toLinearMap) u) f π₁ π₂ =
      torusDensityCurrentAction u
        (A.pullbackLipschitzTest g f)
        (A.pullbackLipschitzTest g π₁)
        (A.pullbackLipschitzTest g π₂) := by
  let _ := A.torusMulAction
  let δ := LinearMap.det (A.linear g).toLinearMap
  have hInv (q : Torus basis) :
      A.smulHomeomorph g⁻¹ (A.smulHomeomorph g q) = q :=
    inv_smul_smul g q
  have hmp : MeasurePreserving (A.smulHomeomorph g).toMeasurableEquiv
      (latticeArea basis) (latticeArea basis) :=
    A.measurePreserving_flatArea_torusMulAction g
  rw [torusDensityCurrentAction, torusDensityCurrentAction]
  calc
    (∫ q, (A.transportDensity g δ u) q * f q *
        planeWedge (testDerivative π₁ q) (testDerivative π₂ q)
        ∂latticeArea basis) =
        ∫ q, (δ * u (A.smulHomeomorph g⁻¹ q)) * f q *
          planeWedge (testDerivative π₁ q) (testDerivative π₂ q)
          ∂latticeArea basis := by
      apply integral_congr_ae
      filter_upwards [A.ae_transportDensity g δ u] with q hq
      exact congrArg
        (fun z : ℝ => z * f q *
          planeWedge (testDerivative π₁ q) (testDerivative π₂ q)) hq
    _ = ∫ q,
        (δ * u (A.smulHomeomorph g⁻¹ (A.smulHomeomorph g q))) *
          f (A.smulHomeomorph g q) *
          planeWedge
            (testDerivative π₁ (A.smulHomeomorph g q))
            (testDerivative π₂ (A.smulHomeomorph g q))
          ∂latticeArea basis := by
      exact (hmp.integral_comp' (fun q =>
        (δ * u (A.smulHomeomorph g⁻¹ q)) * f q *
          planeWedge (testDerivative π₁ q) (testDerivative π₂ q))).symm
    _ = ∫ q, u q * A.pullbackLipschitzTest g f q *
        planeWedge
          (testDerivative (A.pullbackLipschitzTest g π₁) q)
          (testDerivative (A.pullbackLipschitzTest g π₂) q)
        ∂latticeArea basis := by
      apply integral_congr_ae
      filter_upwards [] with q
      rw [hInv, A.testDerivative_pullbackLipschitzTest,
        A.testDerivative_pullbackLipschitzTest, A.planeWedge_comp_linear]
      simp only [pullbackLipschitzTest_apply]
      dsimp only [δ]
      ring

/-- Two presentations related by an affine change of torus lift give the
same top-dimensional metric density action. -/
theorem torusDensityCurrentAction_eq_of_affine_changeOfLift (g : G)
    (u v : Lp ℝ 1 (latticeArea basis))
    (f π₁ π₂ f' π₁' π₂' : LipschitzTest (Torus basis))
    (hv : v = A.transportDensity g (LinearMap.det (A.linear g).toLinearMap) u)
    (hf : f' = A.pullbackLipschitzTest g f)
    (hπ₁ : π₁' = A.pullbackLipschitzTest g π₁)
    (hπ₂ : π₂' = A.pullbackLipschitzTest g π₂) :
    torusDensityCurrentAction v f π₁ π₂ =
      torusDensityCurrentAction u f' π₁' π₂' := by
  rw [hv, hf, hπ₁, hπ₂]
  exact A.torusDensityCurrentAction_transportDensity g u f π₁ π₂

end MinMax.FlatTorus.AffineTorusAction
