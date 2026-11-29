import MinMax.FlatTorus.QuotientBoundaryMeasure
import Mathlib.Topology.Compactness.Lindelof

/-!
# Global descent of a multiplicity-one boundary carrier

The carrier can first be made invariant and disjoint from singular points.
Its projection then gives the quotient carrier on each regular chart, and
countably many charts determine the entire quotient measure.
-/

namespace MinMax.FlatTorus.AffineTorusAction

open Filter Function MeasureTheory Metric Set Topology

variable {G : Type*} [Group G] [Finite G] {basis : LatticeBasis} (A : AffineTorusAction G basis)

set_option maxHeartbeats 1400000 in
/-- A measurable multiplicity-one length carrier for an invariant indicator boundary
descends to a measurable length carrier on the effective affine quotient. -/
theorem exists_quotientBoundaryMeasure_eq_hausdorff_restrict
    (hEffective : ∀ g : G, A.linear g = 1 → A.translation g = 0 → g = 1)
    (f : IndicatorFilling (latticeArea basis))
    (hf : ∀ g : G, ∀ᵐ x ∂latticeArea basis, f.val (A.smulHomeomorph g⁻¹ x) = f.val x)
    (U : VectorMeasure (Torus basis) Plane) [IsFiniteMeasure U.variation]
    (hU : ∀ ω : SmoothTorusOneForm basis, areaDensityBoundary ω.val ω.property f.val =
      vectorMeasureOneFormEval U ω.val)
    (S : Set (Torus basis)) (hSm : MeasurableSet S)
    (hS : U.variation = (μH[1] : Measure (Torus basis)).restrict S) :
    letI := A.torusMulAction
    letI := A.orbitMetric
    ∃ T : Set (TorusOrbit G basis), MeasurableSet T ∧
      Disjoint T (torusOrbitProjection G basis '' {x | ∃ g : G, g ≠ 1 ∧ A.smulHomeomorph g x = x}) ∧
      A.quotientBoundaryMeasure U = (μH[1] : Measure (TorusOrbit G basis)).restrict T := by
  let := A.torusMulAction
  let := A.orbitMetric
  classical
  let C := {x : Torus basis | ∃ g : G, g ≠ 1 ∧ A.smulHomeomorph g x = x}
  let q := torusOrbitProjection G basis
  let S' := {x : Torus basis | x ∉ C ∧ ∀ g : G, g • x ∈ S}
  have hmC : IsClosed C := by
    have he : C = ⋃ g : {g : G | g ≠ 1}, {x | A.smulHomeomorph g.val x = x} := by
      ext x
      simp [C]
    rw [he]
    exact isClosed_iUnion_of_finite fun g => isClosed_eq (A.smulHomeomorph g.val).continuous continuous_id
  have hFree (x : Torus basis) : x ∉ C ↔ ∀ g : G, A.smulHomeomorph g x = x → g = 1 := by
    simp only [C, mem_ofPred_eq, not_exists, not_and]
    exact forall_congr' fun g => ⟨fun h hg => not_not.mp (fun hne => h hne hg),
      fun h hne hg => hne (h hg)⟩
  have hRegSat (k : G) (x : Torus basis) (hx : x ∉ C) : k • x ∉ C := by
    apply (hFree _).mpr
    intro g hg
    have hg' : g • k • x = k • x := hg
    have hConj : A.smulHomeomorph (k⁻¹ * g * k) x = x := by
      change (k⁻¹ * g * k) • x = x
      rw [mul_smul, mul_smul, hg', inv_smul_smul]
    have h := (hFree x).mp hx _ hConj
    simpa only [mul_assoc, mul_inv_cancel, mul_one, mul_inv_cancel_left, one_mul]
      using congrArg (fun a : G => k * a * k⁻¹) h
  have hRegIff (k : G) (x : Torus basis) : k • x ∉ C ↔ x ∉ C := by
    refine ⟨fun h => ?_, hRegSat k x⟩
    simpa only [inv_smul_smul] using hRegSat k⁻¹ (k • x) h
  have hSat (k : G) (x : Torus basis) : k • x ∈ S' ↔ x ∈ S' := by
    change ((k • x) ∉ C ∧ ∀ g : G, g • k • x ∈ S) ↔ (x ∉ C ∧ ∀ g : G, g • x ∈ S)
    refine and_congr (hRegIff k x) ⟨?_, ?_⟩
    · intro h g
      simpa only [← mul_smul, mul_assoc, inv_mul_cancel, mul_one] using h (g * k⁻¹)
    · intro h g
      rw [← mul_smul]
      exact h (g * k)
  have hmS' : MeasurableSet S' := by
    have he : S' = Cᶜ ∩ ⋂ g : G, (fun x : Torus basis => g • x) ⁻¹' S := by
      ext x
      simp [S']
    rw [he]
    exact hmC.measurableSet.compl.inter (MeasurableSet.iInter fun g =>
      hSm.preimage (A.isometry_smul g).continuous.measurable)
  have hSub : S' ⊆ S := by
    intro x hx
    simpa only [one_smul] using hx.2 (1 : G)
  have hInv (g : G) := A.map_variation_eq_of_invariant_indicatorBoundary g f (hf g) U hU
  have hNull : U.variation C = 0 := A.variation_indicatorBoundary_nontrivial_stabilizer_eq_zero hEffective f hf U hU
  have haeS : ∀ᵐ x ∂U.variation, x ∈ S := by
    rw [hS]
    exact ae_restrict_mem hSm
  have haeG (g : G) : ∀ᵐ x ∂U.variation, g • x ∈ S := by
    have hae : ∀ᵐ x ∂U.variation.map (A.smulHomeomorph g), x ∈ S := by
      rw [hInv g]
      exact haeS
    exact ae_of_ae_map (A.isometry_smul g).continuous.measurable.aemeasurable hae
  have haeS' : ∀ᵐ x ∂U.variation, x ∈ S' := by
    filter_upwards [show ∀ᵐ x ∂U.variation, x ∉ C from ae_iff.mpr (by simpa using hNull),
      ae_all_iff.mpr haeG] with x hx hg
    exact ⟨hx, hg⟩
  have hS' : U.variation = (μH[1] : Measure (Torus basis)).restrict S' := by
    rw [← Measure.restrict_eq_self_of_ae_mem haeS', hS, Measure.restrict_restrict hmS',
      inter_eq_self_of_subset_left hSub]
  let T := q '' S'
  have hPre : q ⁻¹' T = S' := by
    apply subset_antisymm ?_ (subset_preimage_image q S')
    rintro x ⟨y, hy, he⟩
    obtain ⟨g, hg⟩ := Quotient.exact he
    change g • x = y at hg
    exact (hSat g x).mp (hg.symm ▸ hy)
  have hq : Measurable q := (continuous_torusOrbitProjection G basis).measurable
  have hT : MeasurableSet T :=
    (hq.measurableSet_preimage_iff_of_surjective Quotient.mk''_surjective).mp (hPre.symm ▸ hmS')
  have hSep : Disjoint T (q '' C) := by
    refine disjoint_left.mpr ?_
    rintro y hy ⟨x, hx, rfl⟩
    have hx' : x ∈ q ⁻¹' T := hy
    rw [hPre] at hx'
    exact hx'.1 hx
  have hClosed : IsClosed (q '' C) :=
    (hmC.isCompact.image (continuous_torusOrbitProjection G basis)).isClosed
  refine ⟨T, hT, hSep, ?_⟩
  let ν := A.quotientBoundaryMeasure U
  let η := (μH[1] : Measure (TorusOrbit G basis)).restrict T
  let R : Set (Torus basis) := Cᶜ
  have hLocal (x : R) : ∃ r : ℝ, 0 < r ∧
      ν.restrict (ball (q x.val) r) = η.restrict (ball (q x.val) r) := by
    obtain ⟨r, hr, hMass⟩ := A.exists_quotientBoundaryMeasure_apply_eq_hausdorff_of_trivial_stabilizer
      U hInv x.val ((hFree x.val).mp x.property) S' hS'
    have hImage : q '' (ball x.val r ∩ S') = ball (q x.val) r ∩ T := by
      rw [← hPre, image_inter_preimage]
      exact congrArg (fun B => B ∩ T) (image_ball_orbitQuotientProjection G (Torus basis) A.isometry_smul x.val r)
    refine ⟨r, hr, (Measure.restrict_congr_meas measurableSet_ball).mpr ?_⟩
    intro s hs hsm
    change ν s = (μH[1] : Measure (TorusOrbit G basis)).restrict T s
    rw [hMass s hsm hs, Measure.restrict_apply hsm, hImage, ← inter_assoc, inter_eq_self_of_subset_left hs]
  choose r hr hEq using hLocal
  let V (x : R) := ball (q x.val) (r x)
  have hCover : R ⊆ ⋃ x : R, q ⁻¹' V x := by
    intro x hx
    exact mem_iUnion.mpr ⟨⟨x, hx⟩, mem_ball_self (hr ⟨x, hx⟩)⟩
  obtain ⟨J, hJ, hJC⟩ := (HereditarilyLindelofSpace.isLindelof R).elim_countable_subcover
    (fun x : R => q ⁻¹' V x)
    (fun _ => isOpen_ball.preimage (continuous_torusOrbitProjection G basis)) hCover
  have hTotal : q '' C ∪ (⋃ x ∈ J, V x) = univ := by
    apply eq_univ_of_forall
    intro y
    obtain ⟨x, rfl⟩ := Quotient.mk''_surjective y
    by_cases hx : x ∈ C
    · exact Or.inl ⟨x, hx, rfl⟩
    · right
      obtain ⟨j, hj⟩ := mem_iUnion.mp (hJC (show x ∈ Cᶜ from hx))
      obtain ⟨hjJ, hjx⟩ := mem_iUnion.mp hj
      exact mem_iUnion.mpr ⟨j, mem_iUnion.mpr ⟨hjJ, hjx⟩⟩
  have hZero : ν.restrict (q '' C) = η.restrict (q '' C) := by
    rw [Measure.restrict_eq_zero.mpr (A.quotientBoundaryMeasure_singular_eq_zero hEffective f hf U hU),
      Measure.restrict_eq_zero.mpr]
    rw [Measure.restrict_apply hClosed.measurableSet, disjoint_iff_inter_eq_empty.mp hSep.symm, measure_empty]
  have hCharts : ν.restrict (⋃ x ∈ J, V x) = η.restrict (⋃ x ∈ J, V x) :=
    (Measure.restrict_biUnion_congr hJ).mpr fun x _ => hEq x
  have hUnion := (Measure.restrict_union_congr).mpr ⟨hZero, hCharts⟩
  simpa only [hTotal, Measure.restrict_univ] using hUnion

end MinMax.FlatTorus.AffineTorusAction
