import MinMax.FlatTorus.TorusRectifiableRepresentativeClosure
import MinMax.FlatTorus.TorusIndicatorCarrierCompatibility

/-! # Rectifiable torus representatives from integral relative densities -/

namespace MinMax.FlatTorus

open MeasureTheory Set
open scoped ENNReal

variable {basis : LatticeBasis}

attribute [local instance] torusAmbientPolyhedralFlatGroup

/-- A finite vector measure with integral relative density and lattice winding
is the measure of a closed oriented integer rectifiable torus current. -/
theorem HasTorusRelativeDensity.exists_rectifiableCycle
    {U : VectorMeasure (Torus basis) Plane} [IsFiniteMeasure U.variation]
    {u : Lp ℝ 1 (latticeArea basis)} (hu : HasTorusRelativeDensity U u)
    (z : lattice basis) (hz : U univ = (z : Plane)) :
    ∃ R : TorusIntegerRectifiableOne basis,
      R.toVectorMeasure = U ∧ HasTorusFiniteOrientedBoundary R.toVectorMeasure 0 := by
  let P := torusPolyhedralLatticeReference basis z
  let V := U - P.val
  let _ : IsFiniteMeasure V.variation := isFiniteMeasure_of_le _ VectorMeasure.variation_sub_le
  have hV (ω : SmoothTorusOneForm basis) : areaDensityBoundary ω.val ω.property u =
      vectorMeasureOneFormEval V ω.val := by
    change _ = vectorMeasureOneFormEval (U - P.val) ω.val
    rw [hu.2 ω.val ω.property, vectorMeasureOneFormEval_sub, hz, eval_torusPolyhedralLatticeReference]
  obtain ⟨Q, hQ⟩ := exists_integerRectifiableOne_of_areaIntegerDensityBoundary u hu.1 V hV
  have hURect : U ∈ torusIntegerRectifiableOneMeasures basis := by
    have he : U = Q.toVectorMeasure + P.val := by rw [hQ]; exact (sub_add_cancel U P.val).symm
    rw [he]
    exact add_mem Q.toRectifiableMeasure.property (torusPolyhedralOneChains_le_integerRectifiable P.property)
  obtain ⟨R, hR⟩ := hURect
  obtain ⟨D, hD, _⟩ := hu.exists_mass_additive_simpleLoopFamily z hz
  have hClosed : HasTorusFiniteOrientedBoundary U 0 := by
    intro ψ hψ
    let ω : ContinuousOneForm basis := ⟨testDerivative ψ, continuous_testDerivative hψ⟩
    have hSumMass : Summable fun j => (D.loopMeasure j).variation.real univ := by
      simpa only [Measure.real_def, D.variation_loopMeasure_univ] using D.summableLength
    have hEval := hasSum_vectorMeasureOneFormEval D.loopMeasure U D.variation_loopMeasure_lt_top
      hSumMass hD ω.continuous.measurable ω.norm_coe_le_norm
    have hZero (j : D.Index) : vectorMeasureOneFormEval (D.loopMeasure j) ω = 0 := by
      change vectorMeasureOneFormEval (torusPathVectorMeasure (D.initialLift j) (D.loop j)
        (D.initialLift_coe j)) (testDerivative ψ) = 0
      rw [vectorMeasureOneFormEval_torusPath_exact _ _ _ (D.lipschitz j) ψ hψ, sub_self]
    change vectorMeasureOneFormEval U ω = _
    simp only [hZero] at hEval
    have hSumZero : HasSum (fun _ : D.Index => (0 : ℝ)) 0 := hasSum_zero
    rw [hEval.unique hSumZero, map_zero]
  exact ⟨R, hR, hR ▸ hClosed⟩

/-- The density representative condition is equivalent to representation by
a closed rectifiable current in the completed ambient class with exactly the given mass. -/
theorem isTorusDensityRepresentative_iff_exists_rectifiable
    (U : VectorMeasure (Torus basis) Plane)
    (f : IndicatorFilling.ComplementQuotient (latticeArea basis)) (m : ℝ) :
    IsTorusDensityRepresentative U f m ↔ ∃ R : TorusIntegerRectifiableOne basis,
      R.toVectorMeasure = U ∧ HasTorusFiniteOrientedBoundary R.toVectorMeasure 0 ∧
      R.modTwoClass = torusIndicatorBoundaryInAmbientCompletion basis f ∧
      R.toVectorMeasure.variation.real univ = m := by
  constructor
  · intro hU
    let _ := hU.finiteVariation
    obtain ⟨w, hw⟩ := hU.evenLabel
    obtain ⟨u, hu, _⟩ := hU.parity
    have hLabel : U univ = ((w + w : lattice basis) : Plane) := by
      change U univ = (w : Plane) + (w : Plane)
      simpa only [two_smul] using hw
    obtain ⟨R, hR, hClosed⟩ := hu.exists_rectifiableCycle (w + w) hLabel
    obtain ⟨hClass, hMass⟩ := (R.isTorusDensityRepresentative_iff_ambientBoundary hClosed f m).mp (hR ▸ hU)
    exact ⟨R, hR, hClosed, hClass, hMass⟩
  · rintro ⟨R, rfl, hClosed, hClass, hMass⟩
    exact (R.isTorusDensityRepresentative_iff_ambientBoundary hClosed f m).mpr ⟨hClass, hMass⟩

/-- The relaxation bound applies to every closed oriented rectifiable torus cycle
dominated by a multiple of the reference indicator boundary mass measure. -/
theorem scaledHomology_mem_rectifiable_associatedPolygon
    (f : IndicatorFilling (latticeArea basis)) (W : VectorMeasure (Torus basis) Plane)
    [IsFiniteMeasure W.variation]
    (hW : ∀ ω : SmoothTorusOneForm basis, areaDensityBoundary ω.val ω.property f.val =
      vectorMeasureOneFormEval W ω.val)
    (P : LatticePolygon basis)
    (hP : ∀ z, z ∈ P.generators ↔ ∃ U : TorusIntegerRectifiableOne basis,
      HasTorusFiniteOrientedBoundary U.toVectorMeasure 0 ∧
      U.modTwoClass = torusIndicatorBoundaryInAmbientCompletion basis (IndicatorFilling.project (latticeArea basis) f) ∧
      U.toVectorMeasure.variation.real univ = W.variation.real univ ∧ U.toVectorMeasure univ = (2 : ℝ) • (z : Plane))
    (T : TorusIntegerRectifiableOne basis) (hT : HasTorusFiniteOrientedBoundary T.toVectorMeasure 0)
    {n : ℕ} (hn : 0 < n) (hDom : T.toVectorMeasure.variation ≤ (n : ℝ≥0∞) • W.variation) :
    (2 * (n : ℝ))⁻¹ • T.toVectorMeasure univ ∈ P.carrier := by
  obtain ⟨S, hS, _, hCarrier, _⟩ := exists_rectifiableCarrierClass_of_areaIndicatorBoundary f W hW
  obtain ⟨hz, v, hv⟩ := T.exists_relativeDensity_of_cycle hT
  apply scaledHomology_mem_torusDensity_associatedPolygon f W hW hS hCarrier P
    ?_ T.toVectorMeasure hv ⟨_, hz⟩ rfl hn hDom
  intro z
  rw [hP z]
  constructor
  · rintro ⟨R, hR, hClass, hMass, hLabel⟩
    exact ⟨R.toVectorMeasure, (R.isTorusDensityRepresentative_iff_ambientBoundary hR _ _).mpr ⟨hClass, hMass⟩,
      hLabel⟩
  · rintro ⟨U, hU, hLabel⟩
    obtain ⟨R, hR, hClosed, hClass, hMass⟩ := (isTorusDensityRepresentative_iff_exists_rectifiable U _ _).mp hU
    exact ⟨R, hClosed, hClass, hMass, hR.symm ▸ hLabel⟩

end MinMax.FlatTorus
