import MinMax.FlatTorus.QuotientBoundaryMeasure
import MinMax.FlatTorus.QuotientFlatDiscreteInterpolation

/-!
# Uniform discrete interpolation for quotient parameter families

Compactness and flat continuity give a single parameter scale for
nearby quotient fillings. The no-concentration hypothesis is stated
for the normalized quotient boundary measures.
-/

namespace MinMax.FlatTorus.AffineTorusAction

open MeasureTheory Metric Set
open scoped ENNReal

variable {G : Type*} [Group G] [Finite G] {basis : LatticeBasis} (A : AffineTorusAction G basis)

/-- Uniform absence of concentration for normalized quotient boundary
measures gives uniformly small lifted mass on preimages of quotient balls. -/
theorem exists_lifted_ball_bound_of_quotient_noConcentration {X : Type*}
    (U : X → VectorMeasure (Torus basis) Plane) :
    letI := A.torusMulAction
    letI := A.orbitMetric
    let q := torusOrbitProjection G basis
    (∀ ε : ℝ, 0 < ε → ∃ r > 0,
      ∀ x y, A.quotientBoundaryMeasure (U x) (ball y r) ≤ ENNReal.ofReal ε) →
    ∀ ε : ℝ, 0 < ε → ∃ r > 0, ∀ x p,
      (U x).variation (q ⁻¹' ball (q p) r) ≤ ENNReal.ofReal ε := by
  let _ := A.torusMulAction
  let _ := A.orbitMetric
  intro q hConc ε hε
  let d : ℝ := Nat.card G
  have hd : 0 < d := by
    dsimp [d]
    exact_mod_cast Nat.card_pos (α := G)
  have hDeg : (Nat.card G : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr Nat.card_pos.ne'
  obtain ⟨r, hr, hBound⟩ := hConc (ε / d) (div_pos hε hd)
  refine ⟨r, hr, fun x p => ?_⟩
  have h : (Nat.card G : ℝ≥0∞) * A.quotientBoundaryMeasure (U x) (ball (q p) r) ≤
      (Nat.card G : ℝ≥0∞) * ENNReal.ofReal (ε / d) := by
    gcongr
    exact hBound x (q p)
  rw [A.quotientBoundaryMeasure_apply (U x) _ measurableSet_ball,
    ENNReal.mul_div_cancel hDeg (ENNReal.natCast_ne_top _),
    ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)] at h
  convert h using 2
  change ε = d * (ε / d)
  field_simp [hd.ne']

/-- A compact flat-continuous quotient family with uniform absence of mass
concentration has a uniform parameter scale for the discrete splice chains.
The perimeter and jump estimates are in the torus normalization. -/
theorem exists_uniform_quotient_parameter_spliceChains_bounded
    {X : Type*} [MetricSpace X] [CompactSpace X] :
    letI := A.torusMulAction
    letI := A.orbitMetric
    let ν := torusOrbitArea G basis
    let L := liftTorusOrbitFilling (G := G) (basis := basis)
    ∀ (f : X → IndicatorFilling ν) (_ : Continuous fun x => IndicatorFilling.project ν (f x))
      (U : X → VectorMeasure (Torus basis) Plane) [∀ x, IsFiniteMeasure (U x).variation],
      (∀ x (ω : SmoothTorusOneForm basis), areaDensityBoundary ω.val ω.property (L (f x)).val =
        vectorMeasureOneFormEval (U x) ω.val) →
      (∀ ε : ℝ, 0 < ε → ∃ r : ℝ, 0 < r ∧
        ∀ x q, A.quotientBoundaryMeasure (U x) (ball q r) ≤ ENNReal.ofReal ε) →
      ∀ {M ε : ℝ}, (∀ x, (U x).variation.real univ ≤ M) → 0 < ε →
      ∃ ρ R : ℝ, 0 < ρ ∧ 0 < R ∧ R ≤ ε ∧ ∀ x y : X, dist x y < ρ →
        ∃ g : IndicatorFilling ν,
          IndicatorFilling.project ν g = IndicatorFilling.project ν (f y) ∧
          Relation.ReflTransGen (fun p q : IndicatorFilling ν =>
            torusAreaDensityPerimeter (L p).val ≤ ENNReal.ofReal (M + ε) ∧
            torusAreaDensityPerimeter (L q).val ≤ ENNReal.ofReal (M + ε) ∧
            torusAreaDensityPerimeter (densityParity ((L q).val - (L p).val)) ≤ ENNReal.ofReal ε ∧
            ‖(L p).val - (L (f x)).val‖ < R ∧ ‖(L q).val - (L (f x)).val‖ < R) (f x) g := by
  dsimp only
  let _ := A.torusMulAction
  let _ := A.orbitMetric
  intro f hCont U hFin hU hConc M ε hM hε
  obtain ⟨r, hr, hLiftBound⟩ := A.exists_lifted_ball_bound_of_quotient_noConcentration U hConc
    (ε / 4) (by positivity)
  obtain ⟨η, R, hη, hR, hRLe, hInterp⟩ :=
    A.exists_quotientIndicatorSpliceChain_of_small_liftedFlatDist_bounded hr hε
  let _ := quotientLiftedIndicatorFlatMetric (G := G) (basis := basis)
  have hUC := CompactSpace.uniformContinuous_of_continuous hCont
  obtain ⟨ρ, hρ, hDist⟩ := Metric.uniformContinuous_iff.mp hUC η hη
  refine ⟨ρ, R, hρ, hR, hRLe, fun x y hxy => ?_⟩
  obtain ⟨g, hg, hChain⟩ := hInterp (f x) (f y) (U x) (U y) (hU x) (hU y)
    (hLiftBound x) (hLiftBound y) (hDist hxy)
  refine ⟨g, hg, ?_⟩
  refine Relation.ReflTransGen.mono (fun p q ⟨hp, hq, hd, hpR, hqR⟩ => ?_) (f x) g hChain
  have hLe := ENNReal.ofReal_le_ofReal (add_le_add (max_le (hM x) (hM y)) (le_refl ε))
  exact ⟨hp.trans hLe, hq.trans hLe, hd, hpR, hqR⟩

/-- A uniform splice scale for a compact flat-continuous quotient family. -/
theorem exists_uniform_quotient_parameter_spliceChains
    {X : Type*} [MetricSpace X] [CompactSpace X] :
    letI := A.torusMulAction
    letI := A.orbitMetric
    let ν := torusOrbitArea G basis
    let L := liftTorusOrbitFilling (G := G) (basis := basis)
    ∀ (f : X → IndicatorFilling ν) (_ : Continuous fun x => IndicatorFilling.project ν (f x))
      (U : X → VectorMeasure (Torus basis) Plane) [∀ x, IsFiniteMeasure (U x).variation],
      (∀ x (ω : SmoothTorusOneForm basis), areaDensityBoundary ω.val ω.property (L (f x)).val =
        vectorMeasureOneFormEval (U x) ω.val) →
      (∀ ε : ℝ, 0 < ε → ∃ r : ℝ, 0 < r ∧
        ∀ x q, A.quotientBoundaryMeasure (U x) (ball q r) ≤ ENNReal.ofReal ε) →
      ∀ {M ε : ℝ}, (∀ x, (U x).variation.real univ ≤ M) → 0 < ε →
      ∃ ρ R : ℝ, 0 < ρ ∧ 0 < R ∧ ∀ x y : X, dist x y < ρ →
        ∃ g : IndicatorFilling ν,
          IndicatorFilling.project ν g = IndicatorFilling.project ν (f y) ∧
          Relation.ReflTransGen (fun p q : IndicatorFilling ν =>
            torusAreaDensityPerimeter (L p).val ≤ ENNReal.ofReal (M + ε) ∧
            torusAreaDensityPerimeter (L q).val ≤ ENNReal.ofReal (M + ε) ∧
            torusAreaDensityPerimeter (densityParity ((L q).val - (L p).val)) ≤ ENNReal.ofReal ε ∧
            ‖(L p).val - (L (f x)).val‖ < R ∧ ‖(L q).val - (L (f x)).val‖ < R) (f x) g := by
  dsimp only
  let _ := A.torusMulAction
  let _ := A.orbitMetric
  intro f hCont U _ hU hConc M ε hM hε
  obtain ⟨ρ, R, hρ, hR, _, h⟩ := A.exists_uniform_quotient_parameter_spliceChains_bounded
    f hCont U hU hConc hM hε
  exact ⟨ρ, R, hρ, hR, h⟩

end MinMax.FlatTorus.AffineTorusAction
