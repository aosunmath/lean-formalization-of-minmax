import MinMax.FlatTorus.CanonicalHalfDifferenceContinuity
import MinMax.FlatTorus.TorusCanonicalCarrierIndependence
import MinMax.FlatTorus.TorusExtremeHalfDifferences
import MinMax.FlatTorus.TorusParityAreaCocycle

/-!
# Continuous canonical area on an extreme label

The half-difference of two representatives lies on an inessential
carrier. Its canonical area is independent of the carrier and continuous
under weak convergence of the representatives and convergence of mass.
-/

namespace MinMax.FlatTorus

open Filter MeasureTheory Set Topology
open scoped ENNReal

variable {basis : LatticeBasis}

set_option maxHeartbeats 600000 in
/-- Weakly continuous representatives of a common extreme label give
a continuous real canonical half-difference area. -/
theorem exists_continuous_canonicalHalfDifferenceArea_of_extreme_label
    {X : Type*} [TopologicalSpace X] [SequentialSpace X]
    (f : X → IndicatorFilling (latticeArea basis))
    (W : X → VectorMeasure (Torus basis) Plane) [∀ x, IsFiniteMeasure (W x).variation]
    (hW : ∀ x (ω : SmoothTorusOneForm basis), areaDensityBoundary ω.val ω.property (f x).val =
      vectorMeasureOneFormEval (W x) ω.val)
    (hm : Continuous fun x => (W x).variation.real univ)
    (S : X → Set (Torus basis)) (hS : ∀ x, MeasurableSet (S x))
    (hCarrier : ∀ x, (W x).variation = (μH[1] : Measure (Torus basis)).restrict (S x))
    (P : X → LatticePolygon basis)
    (hP : ∀ x z, z ∈ (P x).generators ↔ ∃ V : VectorMeasure (Torus basis) Plane,
      IsTorusDensityRepresentative V (IndicatorFilling.project (latticeArea basis) (f x))
        ((W x).variation.real univ) ∧ V univ = (2 : ℝ) • (z : Plane))
    (z : lattice basis) (hz : ∀ x, (z : Plane) ∈ (P x).carrier.extremePoints ℝ)
    (U V : X → VectorMeasure (Torus basis) Plane)
    (hU : ∀ x, IsTorusDensityRepresentative (U x) (IndicatorFilling.project (latticeArea basis) (f x))
      ((W x).variation.real univ))
    (hV : ∀ x, IsTorusDensityRepresentative (V x) (IndicatorFilling.project (latticeArea basis) (f x))
      ((W x).variation.real univ))
    (hUL : ∀ x, U x univ = (2 : ℝ) • (z : Plane)) (hVL : ∀ x, V x univ = (2 : ℝ) • (z : Plane))
    (hUC : ∀ ω : SmoothTorusOneForm basis, Continuous fun x => vectorMeasureOneFormEval (U x) ω.val)
    (hVC : ∀ ω : SmoothTorusOneForm basis, Continuous fun x => vectorMeasureOneFormEval (V x) ω.val) :
    ∃ a : C(X, ℝ), ∀ (x : X) {H : Set (Torus basis)} (_ : MeasurableSet H)
      (hL : (μH[1] : Measure (Torus basis)) H < ∞) (hI : MeasuredArcInessential H)
      (hD : ∃ D : SupportedLoopFamily H, D.Represents ((1 / 2 : ℝ) • (U x - V x))),
      a x = canonicalLoopFamilyArea hL hI.arcInessential hD := by
  let _ : ∀ x, IsFiniteMeasure (U x).variation := fun x => (hU x).finiteVariation
  let _ : ∀ x, IsFiniteMeasure (V x).variation := fun x => (hV x).finiteVariation
  have hSharedU (x : X) : (U x).variation = (W x).variation :=
    parityRepresentative_variation_eq (U x) (W x) z (hUL x) (f x) (hU x).parity (hW x) (hU x).mass
  have hSharedV (x : X) : (V x).variation = (W x).variation :=
    parityRepresentative_variation_eq (V x) (W x) z (hVL x) (f x) (hV x).parity (hW x) (hV x).mass
  have hShared (x : X) : (U x).variation = (V x).variation := (hSharedU x).trans (hSharedV x).symm
  let Q (x : X) := (1 / 2 : ℝ) • (U x - V x)
  have hExist (x : X) : ∃ H : Set (Torus basis),
      MeasurableSet H ∧ (μH[1] : Measure (Torus basis)) H < ∞ ∧ MeasuredArcInessential H ∧
      ∃ D : SupportedLoopFamily H, D.Represents (Q x) ∧ D.totalLength = (Q x).variation.real univ := by
    let A : Fin 2 → VectorMeasure (Torus basis) Plane := ![U x, V x]
    have hA (j : Fin 2) : IsTorusDensityRepresentative (A j)
        (IndicatorFilling.project (latticeArea basis) (f x)) ((W x).variation.real univ) := by
      fin_cases j
      · exact hU x
      · exact hV x
    have hLabel (j : Fin 2) : A j univ = (2 : ℝ) • (z : Plane) := by
      fin_cases j
      · exact hUL x
      · exact hVL x
    obtain ⟨H, hHM, hHL, hHI, hFam⟩ := exists_common_inessentialCarrier_of_extreme_halfDifferences
      (f x) (W x) (hW x) (hS x) (hCarrier x) (P x) (hP x) z (hz x) (by decide) A hA hLabel
    exact ⟨H, hHM, hHL, hHI, hFam 0 1⟩
  choose H hHM hHL hHI D hD hDL using hExist
  let a (x : X) := canonicalLoopFamilyArea (hHL x) (hHI x).arcInessential ⟨D x, hD x⟩
  have ha : Continuous a := by
    apply SeqContinuous.continuous
    intro u x hu
    have hMass : Tendsto (fun n => (U (u n)).variation.real univ) atTop (𝓝 ((U x).variation.real univ)) := by
      simpa only [hSharedU, Function.comp_def] using (hm.tendsto x).comp hu
    exact (tendsto_canonicalHalfDifference_of_shared_variations
      (fun n => U (u n)) (fun n => V (u n)) (U x) (V x)
      (fun n => hShared (u n)) (hShared x) hMass
      (fun ω hω => ((hUC ⟨ω, hω⟩).tendsto x).comp hu)
      (fun ω hω => ((hVC ⟨ω, hω⟩).tendsto x).comp hu)
      (fun n => D (u n)) (fun n => hD (u n)) (fun n => hDL (u n))
      (fun n => hHL (u n)) (fun n => (hHI (u n)).arcInessential)
      (hHM x) (hHL x) (hHI x) (D x) (hD x)).2
  refine ⟨⟨a, ha⟩, fun x K hK hKL hKI hRep => ?_⟩
  let : IsFiniteMeasure (U x - V x).variation := isFiniteMeasure_of_le _ VectorMeasure.variation_sub_le
  let : IsFiniteMeasure (Q x).variation := by
    change IsFiniteMeasure (((1 / 2 : ℝ) • (U x - V x)).variation)
    rw [VectorMeasure.variation_smul]
    infer_instance
  change canonicalLoopFamilyArea (hHL x) (hHI x).arcInessential ⟨D x, hD x⟩ =
    canonicalLoopFamilyArea hKL hKI.arcInessential hRep
  simp only [canonicalLoopFamilyArea, canonicalLoopFamilyFilling_eq_of_measuredInessentialCarriers
    (hHM x) hK (hHL x) hKL (hHI x) hKI ⟨D x, hD x⟩ hRep]

end MinMax.FlatTorus
