import MinMax.FlatTorus.TorusDensityInessentiality
import MinMax.FlatTorus.TorusInessentialCarriers

/-!
# Common carriers of extreme-class half-differences

All half-differences in a finite family of representatives of one extreme
label admit mass-additive decompositions on one inessential carrier. This
supplies the common-carrier premise of the canonical area cocycle.
-/

namespace MinMax.FlatTorus

open Filter MeasureTheory Set
open scoped ENNReal NNReal

variable {basis : LatticeBasis}

/-- All half-differences of a finite family of mass-attaining
representatives of one extreme label have one common inessential carrier. -/
theorem exists_common_inessentialCarrier_of_extreme_halfDifferences
    (f : IndicatorFilling (latticeArea basis)) (W : VectorMeasure (Torus basis) Plane)
    [IsFiniteMeasure W.variation]
    (hW : ∀ ω : SmoothTorusOneForm basis, areaDensityBoundary ω.val ω.property f.val =
      vectorMeasureOneFormEval W ω.val)
    {S : Set (Torus basis)} (hS : MeasurableSet S)
    (hCarrier : W.variation = (μH[1] : Measure (Torus basis)).restrict S)
    (P : LatticePolygon basis)
    (hP : ∀ z, z ∈ P.generators ↔ ∃ U : VectorMeasure (Torus basis) Plane,
      IsTorusDensityRepresentative U (IndicatorFilling.project (latticeArea basis) f)
        (W.variation.real univ) ∧ U univ = (2 : ℝ) • (z : Plane))
    (z : lattice basis) (hz : (z : Plane) ∈ P.carrier.extremePoints ℝ)
    {m : ℕ} (hm : 0 < m) (U : Fin m → VectorMeasure (Torus basis) Plane)
    (hU : ∀ j, IsTorusDensityRepresentative (U j) (IndicatorFilling.project (latticeArea basis) f)
      (W.variation.real univ)) (hLabel : ∀ j, U j univ = (2 : ℝ) • (z : Plane)) :
    ∃ H : Set (Torus basis), MeasurableSet H ∧ (μH[1] : Measure (Torus basis)) H < ∞ ∧
      MeasuredArcInessential H ∧ ∀ i j, ∃ D : SupportedLoopFamily H,
        D.Represents ((1 / 2 : ℝ) • (U i - U j)) ∧
          D.totalLength = ((1 / 2 : ℝ) • (U i - U j)).variation.real univ := by
  obtain ⟨g, s, hg, hgN, hsM, hsN, hsU, hI⟩ :=
    exists_measuredArcInessential_orientationDisagreementSet f W hW hS hCarrier P hP z hz hm U hU hLabel
  let D := orientationDisagreementSet s
  have hD : MeasurableSet D := measurableSet_orientationDisagreementSet hsM
  let J := Fin m × Fin m
  let V (p : J) := (1 / 2 : ℝ) • (U p.1 - U p.2)
  let : ∀ i, IsFiniteMeasure (U i).variation := fun i => (hU i).finiteVariation
  have hPair (p : J) : V p univ = 0 ∧ (V p).variation ≤ W.variation ∧
      ∃ u : Lp ℝ 1 (latticeArea basis), (∀ᵐ x ∂latticeArea basis, ∃ k : ℤ, u x = k) ∧
        ∀ ω : SmoothTorusOneForm basis, areaDensityBoundary ω.val ω.property u =
          vectorMeasureOneFormEval (V p) ω.val :=
    exists_integerDensity_halfDifference_of_parityRepresentatives (U p.1) (U p.2) W z
      (hLabel p.1) (hLabel p.2) f (hU p.1).parity (hU p.2).parity hW (hU p.1).mass (hU p.2).mass
  let : ∀ p, IsFiniteMeasure (V p).variation := fun p => isFiniteMeasure_of_le _ (hPair p).2.1
  have hInt (i : Fin m) : Integrable (fun q => s i q • g q) W.variation := by
    apply Integrable.of_bound ((hsM i).smul hg).aestronglyMeasurable 1
    filter_upwards with q
    rcases hsN i q with h | h <;> simp [h, hgN q]
  have hVSub (p : J) : (V p).variation ≤ W.variation.restrict D :=
    halfDifference_variation_le_restrict_orientationDisagreement hsM hInt U hsU p.1 p.2 (hPair p).2.1
  have hAC (p : J) : (V p).variation ≪ (μH[1] : Measure (Torus basis)).restrict (D ∩ S) := by
    rw [← Measure.restrict_restrict hD, ← hCarrier]
    exact (hVSub p).absolutelyContinuous
  have hDecomp (p : J) : ∃ F : SupportedLoopFamily (univ : Set (Torus basis)),
      F.Represents (V p) ∧ F.totalLength = (V p).variation.real univ := by
    obtain ⟨u, hu, hTrace⟩ := (hPair p).2.2
    apply exists_mass_additive_simpleLoopFamily_of_windingDensityBoundary 0 u hu (V p)
    intro ω
    rw [hTrace ω]
    simp [latticeReferenceEval]
  choose F hF hFM using hDecomp
  have hLengthS : (μH[1] : Measure (Torus basis)) S < ∞ := by
    rw [← Measure.restrict_apply_univ, ← hCarrier]
    exact measure_lt_top _ _
  have hLength := (measure_mono (μ := (μH[1] : Measure (Torus basis)))
    (inter_subset_right (s := D) (t := S))).trans_lt hLengthS
  obtain ⟨H, hHM, _, _, hHL, hHI, hFam⟩ :=
    exists_common_inessentialCarrier_of_mass_additive_families (hD.inter hS) hLength hI F V hF hFM hAC
  exact ⟨H, hHM, hHL, hHI, fun i j => hFam (i, j)⟩

end MinMax.FlatTorus
