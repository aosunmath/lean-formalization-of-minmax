import MinMax.FlatTorus.QuotientCountableMetricAreaAssembly
import MinMax.FlatTorus.TorusPlanarFillingLift

/-! # Quotient fillings specified by oriented planar chart densities -/

namespace MinMax.FlatTorus.AffineTorusAction

open Filter Function MeasureTheory Set
open MinMax.MetricCurrent
open scoped ENNReal

variable {G : Type*} [Group G] [Finite G] {basis : LatticeBasis} (A : AffineTorusAction G basis)

/-- Independently prescribed integer densities on injective oriented plane
patches with disjoint quotient images assemble to a torus filling with
exact total area. Its quotient action is the sum of their planar determinant
integrals on every Lipschitz test triple. -/
theorem exists_quotientMetricAreaAction_of_disjoint_planar_densities {ι : Type*} [Countable ι]
    (V : ι → Set Plane) (hV : ∀ n, MeasurableSet (V n))
    (hFinite : ∀ n, (volume : Measure Plane) (V n) ≠ ∞)
    (a : ∀ n, Lp ℝ 1 ((volume : Measure Plane).restrict (V n)))
    (hInt : ∀ n, ∀ᵐ p ∂((volume : Measure Plane).restrict (V n)), ∃ k : ℤ, a n p = k)
    (hSummable : (∑' n, ‖a n‖ₑ) < ∞) :
    letI := A.torusMulAction
    letI := A.orbitMetric
    let p := fun x : Plane => torusOrbitProjection G basis (x : Torus basis)
    (∀ n, InjOn p (V n)) → Pairwise (Disjoint on fun n => p '' V n) →
    ∃ u : torusIntegerAreaDensities basis, ‖u.val‖ₑ = ∑' n, ‖a n‖ₑ ∧
      ∀ (f π ρ : LipschitzTest (TorusOrbit G basis)),
        HasSum (fun n => ∫ x : Plane,
          a n x * f (p x) * planeWedge (fderiv ℝ (π.toFun ∘ p) x) (fderiv ℝ (ρ.toFun ∘ p) x)
          ∂((volume : Measure Plane).restrict (V n)))
          (A.quotientMetricAreaAction u.val f π ρ) := by
  classical
  let _ := A.torusMulAction
  let _ := A.orbitMetric
  intro p hInj hDis
  let q := torusOrbitProjection G basis
  let r := fun x : Plane => (x : Torus basis)
  have hR (n : ι) : InjOn r (V n) :=
    fun x hx y hy hxy => hInj n hx hy (congrArg q hxy)
  choose v hAgree hSupport hNorm hInteger using fun n =>
    exists_torusDensity_lift_planarSheet (V n) (hV n) (hFinite n) (hR n) (a n) (hInt n)
  have hEnorm (n : ι) : ‖v n‖ₑ = ‖a n‖ₑ := by
    simpa only [ofReal_norm] using congrArg ENNReal.ofReal (hNorm n)
  have hTorusDis : Pairwise (Disjoint on fun n => r '' V n) := by
    intro m n hmn
    apply disjoint_left.mpr
    rintro _ ⟨x, hx, rfl⟩ ⟨y, hy, he⟩
    exact disjoint_left.mp (hDis hmn) (mem_image_of_mem p hx) ⟨y, hy, congrArg q he⟩
  obtain ⟨u, hU, hAction⟩ := A.exists_quotientMetricAreaAction_of_disjoint_densities
    (fun n => r '' V n) hTorusDis v hSupport hInteger (by simpa only [hEnorm] using hSummable)
  refine ⟨u, by simpa only [hEnorm] using hU, fun f π ρ => ?_⟩
  apply (hAction f π ρ).congr_fun
  intro n
  symm
  exact torusDensityCurrentAction_eq_planar_of_supported_lift (V n) (hV n) (hFinite n)
    (hR n) (a n) (v n) (hAgree n) (hSupport n)
    (f.comp q A.lipschitzWith_orbitProjection) (π.comp q A.lipschitzWith_orbitProjection)
    (ρ.comp q A.lipschitzWith_orbitProjection)

end MinMax.FlatTorus.AffineTorusAction
