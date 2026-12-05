import MinMax.FlatTorus.MetricTwoCurrentPlanarBorelAction
import MinMax.FlatTorus.PlanarIntegerDensityPushforward
import MinMax.FlatTorus.QuotientAreaCurrentChartRecovery
import MinMax.FlatTorus.QuotientHausdorffAreaControl

/-! # Intrinsic integer rectifiability of projected planar area currents -/

namespace MinMax.MetricCurrent.MetricTwoCurrent

open Filter FlatTorus Function MeasureTheory Set
open scoped ENNReal NNReal

variable {X : Type*} [MetricSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]

/-- Every planar integer density has integer planar coordinates after transport
to a compact metric space, including after restriction to any open set. -/
theorem hasIntegerPlanarCoordinatePushforwards_of_planar_action (T : MetricTwoCurrent X)
    [(T.control : Measure X).WeaklyRegular]
    (p : Plane → X) {K : ℝ≥0} (hp : LipschitzWith K p)
    (u : Plane → ℝ) (huM : Measurable u) (hu : Integrable u)
    (huInt : ∀ᵐ x ∂(volume : Measure Plane), ∃ k : ℤ, u x = k)
    (hControl : (T.control : Measure X) = ((volume : Measure Plane).withDensity (fun x => ‖u x‖ₑ)).map p)
    (hAction : ∀ f π ρ : LipschitzTest X,
      T.action f π ρ = planeDensityCurrentAction u (f.comp p hp) (π.comp p hp) (ρ.comp p hp)) :
    T.HasIntegerPlanarCoordinatePushforwards := by
  intro ψ L hψ O hO
  let D := p ⁻¹' O
  have hD : MeasurableSet D := hO.measurableSet.preimage hp.continuous.measurable
  obtain ⟨v, hvInt, _, hvAction⟩ := exists_integerDensity_planarLipschitz_pushforward (ψ ∘ p)
    (hψ.comp hp) hD u huM hu.restrict (ae_restrict_of_ae huInt)
  let aM : AEMeasurable (v : Plane → ℝ) volume := (Lp.aestronglyMeasurable v).aemeasurable
  let a := aM.mk v
  have haM : Measurable a := aM.measurable_mk
  have hAE : (v : Plane → ℝ) =ᵐ[volume] a := aM.ae_eq_mk
  refine ⟨a, haM, (L1.integrable_coeFn v).congr hAE, ?_, ?_⟩
  · filter_upwards [hAE, hvInt] with x hx h
    rw [← hx]
    exact h
  · intro f hf B hBound π ρ
    let g := f ∘ ψ
    let hg : Integrable g (T.control : Measure X) := Integrable.of_bound
      (hf.comp hψ.continuous.measurable).aestronglyMeasurable B (Eventually.of_forall fun x => hBound (ψ x))
    change T.restrictedCoefficientAction (π.comp ψ hψ) (ρ.comp ψ hψ) (hg.toL1 g) O hO.measurableSet = _
    rw [T.restrictedCoefficientAction_eq_planarIntegral_of_controlMap p hp u huM hControl hAction g hg]
    refine (hvAction f π ρ B hf hBound).symm.trans (integral_congr_ae ?_)
    filter_upwards [hAE] with y hy
    exact congrArg (fun b => b * f y * planeWedge (fderiv ℝ π y) (fderiv ℝ ρ y)) hy

end MinMax.MetricCurrent.MetricTwoCurrent

namespace MinMax.FlatTorus.AffineTorusAction

open Filter Function MeasureTheory Set
open MinMax.MetricCurrent
open scoped ENNReal

variable {G : Type*} [Group G] [Fintype G] {basis : LatticeBasis} (A : AffineTorusAction G basis)

/-- A projected planar area action with its natural measure control is
intrinsically integer rectifiable on the regular quotient. -/
theorem isIntegerRectifiable_of_regular_planar_action :
    letI := A.torusMulAction
    letI := A.orbitMetric
    let p (x : Plane) := torusOrbitProjection G basis (x : Torus basis)
    ∀ (T : MetricTwoCurrent (TorusOrbit G basis)) [(T.control : Measure (TorusOrbit G basis)).WeaklyRegular]
      (u : Plane → ℝ) (D : Set Plane), MeasurableSet D → p '' D ⊆ A.regularOrbitLocus →
      (∀ x ∉ D, u x = 0) → Measurable u → Integrable u →
      (∀ᵐ x ∂(volume : Measure Plane), ∃ k : ℤ, u x = k) →
      (T.control : Measure (TorusOrbit G basis)) = ((volume : Measure Plane).withDensity (fun x => ‖u x‖ₑ)).map p →
      (∀ f π ρ : LipschitzTest (TorusOrbit G basis),
        T.action f π ρ = planeDensityCurrentAction u (f.comp p A.lipschitzWith_planarOrbitProjection)
          (π.comp p A.lipschitzWith_planarOrbitProjection) (ρ.comp p A.lipschitzWith_planarOrbitProjection)) →
      T.IsIntegerRectifiable := by
  let _ := A.torusMulAction
  let _ := A.orbitMetric
  intro p T hWeak u D hD hRegular hOff huM hu huInt hControl hAction
  let _ := hWeak
  let μ := (volume : Measure Plane).withDensity (fun x => ‖u x‖ₑ)
  have hp := A.lipschitzWith_planarOrbitProjection
  have hμ : μ ≪ (volume : Measure Plane).restrict D := by
    intro S hS
    have hEq : μ.restrict D = μ := by
      rw [show μ = (volume : Measure Plane).withDensity (fun x => ‖u x‖ₑ) from rfl,
        restrict_withDensity hD, ← withDensity_indicator hD]
      apply withDensity_congr_ae
      filter_upwards [] with x
      by_cases hx : x ∈ D <;> simp [hx, hOff]
    calc
      μ S = (μ.restrict D) S := congrArg (fun ν : Measure Plane => ν S) hEq.symm
      _ = 0 := by
        change (((volume : Measure Plane).withDensity (fun x => ‖u x‖ₑ)).restrict D) S = 0
        rw [restrict_withDensity hD]
        exact withDensity_absolutelyContinuous _ _ hS
  refine ⟨?_, ?_, T.hasIntegerPlanarCoordinatePushforwards_of_planar_action p hp u huM hu huInt hControl hAction⟩
  · rw [hControl]
    exact (hμ.map hp.continuous.measurable).trans (A.map_planarArea_restrict_regular_absolutelyContinuous_hausdorffArea D hRegular)
  · refine ⟨fun _ => p, fun _ => univ, fun _ => 1, fun _ => hp.lipschitzOnWith, ?_⟩
    have hRange : p '' (univ : Set Plane) = univ := by
      apply image_univ_of_surjective
      exact (show Surjective (torusOrbitProjection G basis) from Quotient.mk''_surjective).comp
        QuotientAddGroup.mk_surjective
    simp [hRange]

end MinMax.FlatTorus.AffineTorusAction
