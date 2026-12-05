import MinMax.FlatTorus.QuotientIntrinsicPlanarFilling
import MinMax.FlatTorus.QuotientProjectedMixedFaithfulness

/-! # Relative flat-cost comparison with independent planar fillings -/

namespace MinMax.FlatTorus.AffineTorusAction

open Function MeasureTheory Set
open MinMax.MetricCurrent
open scoped ENNReal

variable {G : Type*} [Group G] [Fintype G] {basis : LatticeBasis} (A : AffineTorusAction G basis)

/-- An independent countable planar filling gives an admissible cost for
the formal relative flat norm when its determinant boundary and the
projected remainder realize the prescribed relative action modulo doubles. -/
theorem norm_relativeProjectedMixedReduction_le_planar_filling_cost
    (hEffective : ∀ g : G, A.linear g = 1 → A.translation g = 0 → g = 1)
    (T H : TorusIntegerFlatPresentation basis) (R : TorusIntegerRectifiableOne basis)
    (V : ℕ → Set Plane) (hV : ∀ n, MeasurableSet (V n))
    (hFinite : ∀ n, (volume : Measure Plane) (V n) ≠ ∞)
    (a : ∀ n, Lp ℝ 1 ((volume : Measure Plane).restrict (V n)))
    (hInt : ∀ n, ∀ᵐ p ∂((volume : Measure Plane).restrict (V n)), ∃ k : ℤ, a n p = k)
    (hSummable : (∑' n, ‖a n‖ₑ) < ∞) :
    letI := A.torusMulAction
    letI := A.orbitMetric
    let p := fun x : Plane => torusOrbitProjection G basis (x : Torus basis)
    (∀ n, InjOn p (V n)) → Pairwise (Disjoint on fun n => p '' V n) →
    (∀ (f : {f : LipschitzTest (TorusOrbit G basis) // A.IsRelativeCoefficientTest f})
       (π : LipschitzTest (TorusOrbit G basis)),
      A.relativeProjectedMixedAction T f π -
        A.relativeProjectedMixedAction (2 • H) f π =
      (A.quotientRectifiableMetricOneCurrent R).action f.val π +
        ∑' n, ∫ x : Plane,
          a n x * planeWedge (fderiv ℝ (f.val.toFun ∘ p) x) (fderiv ℝ (π.toFun ∘ p) x)
          ∂((volume : Measure Plane).restrict (V n))) →
    ‖A.relativeProjectedMixedReduction T‖ ≤
      R.toVectorMeasure.variation.real univ + (∑' n, ‖a n‖ₑ).toReal := by
  let _ := A.torusMulAction
  let _ := A.orbitMetric
  intro p hInj hDis hEq
  obtain ⟨u, hNorm, hAction⟩ := A.exists_quotientMetricAreaAction_of_disjoint_planar_densities
    V hV hFinite a hInt hSummable hInj hDis
  have hAreaNorm : ‖u.val‖ = (∑' n, ‖a n‖ₑ).toReal := by
    simpa only [toReal_enorm] using congrArg ENNReal.toReal hNorm
  rw [← hAreaNorm]
  apply A.norm_relativeProjectedMixedReduction_le_of_mem_mixedCosts T _
    (A.relativeProjectedMixedReduction_eq_zero_of_tests hEffective)
  refine ⟨(R.toRectifiableMeasure, u), H, ?_, rfl⟩
  funext f π
  have hDet := (hAction (LipschitzTest.const 1) f.val π).tsum_eq
  have hEval := A.relativeProjectedMixedAction_apply R u f π
  rw [map_sub]
  change A.relativeProjectedMixedAction T f π -
    A.relativeProjectedMixedAction (R.toRectifiableMeasure, u) f π =
      A.relativeProjectedMixedAction (2 • H) f π
  rw [hEval, ← hDet]
  have hActual := hEq f π
  simp only [LipschitzTest.const, mul_one] at hActual ⊢
  linarith

end MinMax.FlatTorus.AffineTorusAction
