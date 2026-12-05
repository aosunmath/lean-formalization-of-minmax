import MinMax.FlatTorus.QuotientPlanarMixedFlatCosts

/-! # Transport of intrinsic relative flat costs through rectifiable lifts -/

namespace MinMax.FlatTorus

open MeasureTheory Set
open MinMax.MetricCurrent
open scoped ENNReal

/-- An integrable integer area filling given in the plane. -/
structure PlanarIntegerSheetFilling where
  sheet : Set Plane
  measurable_sheet : MeasurableSet sheet
  finite_area : (volume : Measure Plane) sheet ≠ ∞
  density : Lp ℝ 1 ((volume : Measure Plane).restrict sheet)
  integer_density : ∀ᵐ x ∂((volume : Measure Plane).restrict sheet), ∃ k : ℤ, density x = k

namespace AffineTorusAction

variable {G : Type*} [Group G] [Fintype G] {basis : LatticeBasis} (A : AffineTorusAction G basis)

/-- The chosen sheet of a filling lies over the regular locus and projects
injectively. -/
def IsRegularPlanarFilling (U : PlanarIntegerSheetFilling) :
    letI := A.torusMulAction
    Prop := by
  let _ := A.torusMulAction
  let p := fun x : Plane => torusOrbitProjection G basis (x : Torus basis)
  exact InjOn p U.sheet ∧ p '' U.sheet ⊆ A.regularOrbitLocus

/-- The cost of an intrinsic decomposition is the control mass of its
one-current remainder plus the area of its planar filling. The doubling
witness has its own intrinsic remainder and integer planar filling. -/
def relativeIntrinsicMixedActionCosts :
    letI := A.torusMulAction
    letI := A.orbitMetric
    ({f : LipschitzTest (TorusOrbit G basis) // A.IsRelativeCoefficientTest f} →
      LipschitzTest (TorusOrbit G basis) → ℝ) → Set (MetricOneCurrent (TorusOrbit G basis)) → Set ℝ := by
  let _ := A.torusMulAction
  let _ := A.orbitMetric
  exact fun a C => {c | ∃ (R H : MetricOneCurrent (TorusOrbit G basis)) (U W : PlanarIntegerSheetFilling),
    R ∈ C ∧ H ∈ C ∧ A.IsRegularPlanarFilling U ∧ A.IsRegularPlanarFilling W ∧
    (∀ (f : {f : LipschitzTest (TorusOrbit G basis) // A.IsRelativeCoefficientTest f}) π,
      a f π -
        2 * (H.action f.val π + A.quotientPlanarDensityBoundary W.sheet W.density f.val π) =
      R.action f.val π + A.quotientPlanarDensityBoundary U.sheet U.density f.val π) ∧
    c = (R.control : Measure (TorusOrbit G basis)).real univ + ‖U.density‖}

/-- Intrinsic flat costs of the action of a projected mixed presentation. -/
def relativeIntrinsicMixedFlatCosts (T : TorusIntegerFlatPresentation basis) :
    letI := A.torusMulAction
    letI := A.orbitMetric
    Set (MetricOneCurrent (TorusOrbit G basis)) → Set ℝ :=
  A.relativeIntrinsicMixedActionCosts (A.relativeProjectedMixedAction T)

/-- Sharp action-preserving lifts of the intrinsic one-current remainders
transport any intrinsic mixed cost to a projected cost of no greater size. -/
theorem exists_projectedMixedFlatCost_le_of_mem_intrinsic
    (T : TorusIntegerFlatPresentation basis) :
    letI := A.torusMulAction
    letI := A.orbitMetric
    ∀ C : Set (MetricOneCurrent (TorusOrbit G basis)),
    (∀ R ∈ C, ∃ S : TorusIntegerRectifiableOne basis,
      S.toVectorMeasure.variation.real univ ≤ (R.control : Measure (TorusOrbit G basis)).real univ ∧
      ∀ f π, A.IsRelativeCoefficientTest f → (A.quotientRectifiableMetricOneCurrent S).action f π =
        R.action f π) →
    ∀ c ∈ A.relativeIntrinsicMixedFlatCosts T C, ∃ d ∈ A.relativeProjectedMixedFlatCosts T, d ≤ c := by
  let _ := A.torusMulAction
  let _ := A.orbitMetric
  intro C hLift
  rintro _ ⟨R, H, U, W, hR, hH, hU, hW, hEq, rfl⟩
  obtain ⟨S, hMass, hS⟩ := hLift R hR
  obtain ⟨K, _, hK⟩ := hLift H hH
  obtain ⟨u, hu, hAreaU⟩ := A.exists_projectedDensity_of_planarSheet U.sheet U.density
    U.measurable_sheet U.finite_area U.integer_density hU.1
  obtain ⟨w, _, hAreaW⟩ := A.exists_projectedDensity_of_planarSheet W.sheet W.density
    W.measurable_sheet W.finite_area W.integer_density hW.1
  refine ⟨S.toVectorMeasure.variation.real univ + ‖u.val‖,
    ⟨(S.toRectifiableMeasure, u), (K.toRectifiableMeasure, w), ?_, rfl⟩, ?_⟩
  · rw [map_sub, map_nsmul, two_nsmul]
    funext f π
    simp only [Pi.sub_apply, Pi.add_apply, A.relativeProjectedMixedAction_apply, hAreaU,
      hAreaW, hS f.val π f.property, hK f.val π f.property]
    linarith only [hEq f π]
  · rw [hu]
    exact add_le_add_left hMass _

/-- An intrinsic realization of each projected remainder, with control no
greater than its original variation, transports projected flat costs in the
opposite direction. -/
theorem exists_intrinsicMixedFlatCost_le_of_mem_projected
    (hEffective : ∀ g : G, A.linear g = 1 → A.translation g = 0 → g = 1)
    (T : TorusIntegerFlatPresentation basis) :
    letI := A.torusMulAction
    letI := A.orbitMetric
    ∀ C : Set (MetricOneCurrent (TorusOrbit G basis)),
    (∀ S : TorusIntegerRectifiableOne basis, ∃ R ∈ C,
      (R.control : Measure (TorusOrbit G basis)).real univ ≤ S.toVectorMeasure.variation.real univ ∧
      ∀ f π, A.IsRelativeCoefficientTest f →
        R.action f π = (A.quotientRectifiableMetricOneCurrent S).action f π) →
    ∀ c ∈ A.relativeProjectedMixedFlatCosts T, ∃ d ∈ A.relativeIntrinsicMixedFlatCosts T C, d ≤ c := by
  let _ := A.torusMulAction
  let _ := A.orbitMetric
  intro C hRealize
  rintro _ ⟨P, H, hEq, rfl⟩
  obtain ⟨S, hS⟩ := P.1.property
  obtain ⟨K, hK⟩ := H.1.property
  have hPRep : (S.toRectifiableMeasure, P.2) = P := Prod.ext (Subtype.ext hS) rfl
  have hHRep : (K.toRectifiableMeasure, H.2) = H := Prod.ext (Subtype.ext hK) rfl
  obtain ⟨R, hR, hMass, hRAct⟩ := hRealize S
  obtain ⟨J, hJ, _, hJAct⟩ := hRealize K
  obtain ⟨V, a, hV, hVFin, hVInj, hVReg, hVA, hVNorm, hVAct⟩ :=
    A.exists_planarFilling_representation_of_projectedDensity hEffective P.2
  obtain ⟨W, b, hW, hWFin, hWInj, hWReg, hWB, _, hWAct⟩ :=
    A.exists_planarFilling_representation_of_projectedDensity hEffective H.2
  let U : PlanarIntegerSheetFilling := ⟨V, hV, hVFin, a, hVA⟩
  let Z : PlanarIntegerSheetFilling := ⟨W, hW, hWFin, b, hWB⟩
  refine ⟨(R.control : Measure (TorusOrbit G basis)).real univ + ‖a‖,
    ⟨R, J, U, Z, hR, hJ, ⟨hVInj, hVReg.subset⟩, ⟨hWInj, hWReg.subset⟩, ?_, rfl⟩, ?_⟩
  · intro f π
    rw [map_sub, map_nsmul, ← hPRep, ← hHRep, two_nsmul] at hEq
    have he := congrFun (congrFun hEq f) π
    have hAreaU : A.quotientMetricAreaAction P.2.val (LipschitzTest.const 1) f.val π =
        A.quotientPlanarDensityBoundary V a f.val π := by
      simpa only [quotientPlanarDensityBoundary, LipschitzTest.const, mul_one] using
        hVAct (LipschitzTest.const 1) f.val π
    have hAreaW : A.quotientMetricAreaAction H.2.val (LipschitzTest.const 1) f.val π =
        A.quotientPlanarDensityBoundary W b f.val π := by
      simpa only [quotientPlanarDensityBoundary, LipschitzTest.const, mul_one] using
        hWAct (LipschitzTest.const 1) f.val π
    simp only [Pi.sub_apply, Pi.add_apply, A.relativeProjectedMixedAction_apply, hAreaU, hAreaW] at he
    change A.relativeProjectedMixedAction T f π -
        2 * (J.action f.val π + A.quotientPlanarDensityBoundary W b f.val π) =
      R.action f.val π + A.quotientPlanarDensityBoundary V a f.val π
    rw [hRAct f.val π f.property, hJAct f.val π f.property]
    linarith only [he]
  · rw [hS] at hMass
    exact add_le_add hMass hVNorm

/-- Two-sided action-preserving transport of rectifiable remainders with
their controlling masses identifies the entire intrinsic mixed flat-cost
infimum with its projected counterpart. -/
theorem sInf_relativeIntrinsicMixedFlatCosts_eq_projected
    (hEffective : ∀ g : G, A.linear g = 1 → A.translation g = 0 → g = 1)
    (T : TorusIntegerFlatPresentation basis) :
    letI := A.torusMulAction
    letI := A.orbitMetric
    ∀ C : Set (MetricOneCurrent (TorusOrbit G basis)),
    (∀ R ∈ C, ∃ S : TorusIntegerRectifiableOne basis,
      S.toVectorMeasure.variation.real univ ≤ (R.control : Measure (TorusOrbit G basis)).real univ ∧
      ∀ f π, A.IsRelativeCoefficientTest f → (A.quotientRectifiableMetricOneCurrent S).action f π = R.action f π) →
    (∀ S : TorusIntegerRectifiableOne basis, ∃ R ∈ C,
      (R.control : Measure (TorusOrbit G basis)).real univ ≤ S.toVectorMeasure.variation.real univ ∧
      ∀ f π, A.IsRelativeCoefficientTest f → R.action f π = (A.quotientRectifiableMetricOneCurrent S).action f π) →
    sInf (A.relativeIntrinsicMixedFlatCosts T C) = sInf (A.relativeProjectedMixedFlatCosts T) := by
  let _ := A.torusMulAction
  let _ := A.orbitMetric
  intro C hLift hRealize
  let I := A.relativeIntrinsicMixedFlatCosts T C
  let P := A.relativeProjectedMixedFlatCosts T
  have hPne : P.Nonempty := by
    refine ⟨_, T, 0, ?_, rfl⟩
    rw [sub_self, nsmul_zero]
  have hIne : I.Nonempty := by
    obtain ⟨c, hc⟩ := hPne
    obtain ⟨d, hd, _⟩ := A.exists_intrinsicMixedFlatCost_le_of_mem_projected hEffective T C hRealize c hc
    exact ⟨d, hd⟩
  have hLower (c : ℝ) (hc : c ∈ P) : ‖A.relativeProjectedMixedReduction T‖ ≤ c :=
    A.norm_relativeProjectedMixedReduction_le_of_mem_mixedCosts T c
      (A.relativeProjectedMixedReduction_eq_zero_of_tests hEffective) hc
  have hPb : BddBelow P := ⟨_, hLower⟩
  have hIb : BddBelow I := by
    refine ⟨‖A.relativeProjectedMixedReduction T‖, fun c hc => ?_⟩
    obtain ⟨d, hd, hdc⟩ := A.exists_projectedMixedFlatCost_le_of_mem_intrinsic T C hLift c hc
    exact (hLower d hd).trans hdc
  refine le_antisymm (le_csInf hPne ?_) (le_csInf hIne ?_)
  · intro c hc
    obtain ⟨d, hd, hdc⟩ := A.exists_intrinsicMixedFlatCost_le_of_mem_projected hEffective T C hRealize c hc
    exact (csInf_le hIb hd).trans hdc
  · intro c hc
    obtain ⟨d, hd, hdc⟩ := A.exists_projectedMixedFlatCost_le_of_mem_intrinsic T C hLift c hc
    exact (csInf_le hPb hd).trans hdc

end AffineTorusAction

end MinMax.FlatTorus
