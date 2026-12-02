import MinMax.FlatTorus.AffineBoundarySingularSets
import MinMax.FlatTorus.QuotientRegularMeasureDescent

/-!
# Descent of an invariant indicator boundary's variation

On a free quotient chart the normalized pushforward is exactly the mass
on a single sheet. The descended measure gives zero mass to the singular
strata for an effective action.
-/

namespace MinMax.FlatTorus.AffineTorusAction

open Filter Function MeasureTheory Metric Set Topology
open scoped ENNReal

variable {G : Type*} [Group G] {basis : LatticeBasis} (A : AffineTorusAction G basis)

/-- The variation measure on the quotient, normalized by the degree of the action. -/
noncomputable def quotientBoundaryMeasure (U : VectorMeasure (Torus basis) Plane) :
    letI := A.torusMulAction
    Measure (TorusOrbit G basis) := by
  let := A.torusMulAction
  exact (Nat.card G : ℝ≥0∞)⁻¹ • U.variation.map (torusOrbitProjection G basis)

theorem quotientBoundaryMeasure_apply (U : VectorMeasure (Torus basis) Plane) :
    letI := A.torusMulAction
    ∀ s : Set (TorusOrbit G basis), MeasurableSet s →
      A.quotientBoundaryMeasure U s = U.variation (torusOrbitProjection G basis ⁻¹' s) / (Nat.card G : ℝ≥0∞) := by
  let := A.torusMulAction
  intro s hs
  exact A.normalizedOrbitMeasure_apply U.variation s hs

variable [Finite G]

/-- On a regular quotient ball the descended mass on a Borel subset agrees
with the mass in any one of its sheets. -/
theorem exists_quotientBoundaryMeasure_apply_of_trivial_stabilizer
    (U : VectorMeasure (Torus basis) Plane)
    (hInv : ∀ g : G, U.variation.map (A.smulHomeomorph g) = U.variation) (x : Torus basis)
    (hFree : ∀ g : G, A.smulHomeomorph g x = x → g = 1) :
    letI := A.torusMulAction
    letI := A.orbitMetric
    ∃ r : ℝ, 0 < r ∧
      Isometry (fun y : ball x r => torusOrbitProjection G basis y.val) ∧
      ∀ s : Set (TorusOrbit G basis), MeasurableSet s →
      s ⊆ ball (torusOrbitProjection G basis x) r →
        A.quotientBoundaryMeasure U s = U.variation (torusOrbitProjection G basis ⁻¹' s ∩ ball x r) := by
  let := A.torusMulAction
  let := A.orbitMetric
  exact A.exists_normalizedOrbitMeasure_apply_of_trivial_stabilizer U.variation hInv x hFree

/-- A multiplicity-one upstairs length carrier projects to a length carrier
on each free quotient chart. -/
theorem exists_quotientBoundaryMeasure_apply_eq_hausdorff_of_trivial_stabilizer
    (U : VectorMeasure (Torus basis) Plane)
    (hInv : ∀ g : G, U.variation.map (A.smulHomeomorph g) = U.variation) (x : Torus basis)
    (hFree : ∀ g : G, A.smulHomeomorph g x = x → g = 1)
    (S : Set (Torus basis)) (hS : U.variation = (μH[1] : Measure (Torus basis)).restrict S) :
    letI := A.torusMulAction
    letI := A.orbitMetric
    ∃ r : ℝ, 0 < r ∧ ∀ s : Set (TorusOrbit G basis), MeasurableSet s →
      s ⊆ ball (torusOrbitProjection G basis x) r →
        A.quotientBoundaryMeasure U s =
          (μH[1] : Measure (TorusOrbit G basis)) (s ∩ torusOrbitProjection G basis '' (ball x r ∩ S)) := by
  let := A.torusMulAction
  let := A.orbitMetric
  let q := torusOrbitProjection G basis
  obtain ⟨r, hr, hIso, hMass⟩ := A.exists_quotientBoundaryMeasure_apply_of_trivial_stabilizer U hInv x hFree
  refine ⟨r, hr, fun s hs hSub => ?_⟩
  rw [hMass s hs hSub, hS, Measure.restrict_apply
    ((hs.preimage (continuous_torusOrbitProjection G basis).measurable).inter measurableSet_ball)]
  let T : Set (ball x r) := {y | q y.val ∈ s ∧ y.val ∈ S}
  have hT : Subtype.val '' T = (q ⁻¹' s ∩ ball x r) ∩ S := by
    ext y
    constructor
    · rintro ⟨z, hz, rfl⟩
      exact ⟨⟨hz.1, z.property⟩, hz.2⟩
    · rintro ⟨⟨hy, hyB⟩, hyS⟩
      exact ⟨⟨y, hyB⟩, ⟨hy, hyS⟩, rfl⟩
  have hQT : (fun y : ball x r => q y.val) '' T = s ∩ q '' (ball x r ∩ S) := by
    ext y
    constructor
    · rintro ⟨z, hz, rfl⟩
      exact ⟨hz.1, ⟨z.val, ⟨z.property, hz.2⟩, rfl⟩⟩
    · rintro ⟨hy, ⟨z, ⟨hz, hzS⟩, rfl⟩⟩
      exact ⟨⟨z, hz⟩, ⟨hy, hzS⟩, rfl⟩
  have hv : Isometry (Subtype.val : ball x r → Torus basis) := isometry_subtype_coe
  rw [← hT, ← hQT, hv.hausdorffMeasure_image (d := 1) (Or.inl zero_le_one),
    hIso.hausdorffMeasure_image (d := 1) (Or.inl zero_le_one)]

/-- The normalized quotient measure gives no mass to any singular orbit. -/
theorem quotientBoundaryMeasure_singular_eq_zero
    (hEffective : ∀ g : G, A.linear g = 1 → A.translation g = 0 → g = 1)
    (f : IndicatorFilling (latticeArea basis))
    (hf : ∀ g : G, ∀ᵐ x ∂latticeArea basis, f.val (A.smulHomeomorph g⁻¹ x) = f.val x)
    (U : VectorMeasure (Torus basis) Plane) [IsFiniteMeasure U.variation]
    (hU : ∀ ω : SmoothTorusOneForm basis, areaDensityBoundary ω.val ω.property f.val =
      vectorMeasureOneFormEval U ω.val) :
    letI := A.torusMulAction
    A.quotientBoundaryMeasure U (torusOrbitProjection G basis '' {x | ∃ g : G, g ≠ 1 ∧ A.smulHomeomorph g x = x}) = 0 := by
  let := A.torusMulAction
  let singular := {x | ∃ g : G, g ≠ 1 ∧ A.smulHomeomorph g x = x}
  let q := torusOrbitProjection G basis
  have hClosed : IsClosed singular := by
    have he : singular = ⋃ g : {g : G | g ≠ 1}, {x | A.smulHomeomorph g.val x = x} := by
      ext x
      constructor
      · rintro ⟨g, hg, hx⟩
        exact mem_iUnion.mpr ⟨⟨g, hg⟩, hx⟩
      · intro hx
        obtain ⟨g, hg⟩ := mem_iUnion.mp hx
        exact ⟨g, g.property, hg⟩
    rw [he]
    exact isClosed_iUnion_of_finite fun g => isClosed_eq (A.smulHomeomorph g.val).continuous continuous_id
  have hImage : IsClosed (q '' singular) := by
    let := A.orbitMetric
    exact (hClosed.isCompact.image (continuous_torusOrbitProjection G basis)).isClosed
  have hPre : q ⁻¹' (q '' singular) = singular := by
    apply subset_antisymm ?_ (subset_preimage_image q singular)
    rintro x ⟨y, ⟨g, hg, hgy⟩, hxy⟩
    obtain ⟨k, hk⟩ := Quotient.exact hxy
    change k • x = y at hk
    have hFix : g • y = y := hgy
    refine ⟨k⁻¹ * g * k, ?_, ?_⟩
    · intro h
      have h1 := congrArg (fun a : G => k * a * k⁻¹) h
      apply hg
      simpa only [mul_assoc, mul_inv_cancel, mul_one, mul_inv_cancel_left, one_mul] using h1
    · change (k⁻¹ * g * k) • x = x
      rw [mul_smul, mul_smul, hk, hFix, ← hk, inv_smul_smul]
  rw [A.quotientBoundaryMeasure_apply U _ hImage.measurableSet, hPre,
    A.variation_indicatorBoundary_nontrivial_stabilizer_eq_zero hEffective f hf U hU]
  simp [div_eq_mul_inv]

end MinMax.FlatTorus.AffineTorusAction
