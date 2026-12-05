import MinMax.FlatTorus.QuotientIntrinsicMetricCycleEquivalence
import MinMax.FlatTorus.TorusAmbientPolyhedralMassClosure

/-! # The zero component of the finite-mass intrinsic metric cycle space -/

namespace MinMax.FlatTorus.AffineTorusAction

open MeasureTheory Metric Set Topology UniformSpace
open scoped ENNReal

variable {G : Type*} [Group G] [Fintype G] {basis : LatticeBasis} (A : AffineTorusAction G basis)

attribute [local instance] torusAmbientPolyhedralFlatGroup torusIndicatorFlatMetric

/-- A completed relative boundary has finite relaxed mass exactly when its
quotient filling has finite perimeter. -/
theorem finitePerimeterQuotientRelativeBoundary_iff_hasMassBound
    (hEffective : ∀ g : G, A.linear g = 1 → A.translation g = 0 → g = 1) :
    letI := A.torusMulAction
    ∀ x : A.completedRelativePolyhedralBoundaries,
      torusIndicatorClassPerimeter
        (liftTorusOrbitFillingClass (A.relativePolyhedralBoundaryCompletionIsometry hEffective x)) ≠ ∞ ↔
      ∃ B, A.HasRelativePolyhedralMassBound x.val B := by
  let _ := A.torusMulAction
  intro x
  constructor
  · intro hPer
    obtain ⟨f, hf⟩ := A.exists_finitePerimeterFilling_of_completedRelativeBoundary hEffective ⟨x, hPer⟩
    let c := IndicatorFilling.project (latticeArea basis) f.val
    have hc : torusIndicatorClassPerimeter c ≠ ∞ := by
      simpa only [c, torusIndicatorClassPerimeter_project] using f.property
    have hMass := (hasTorusAmbientMassBound_iff_indicatorPerimeter_le c ENNReal.toReal_nonneg).mpr
      (ENNReal.ofReal_toReal hc).ge
    exact ⟨_, hf ▸ A.hasRelativePolyhedralMassBound_project hMass⟩
  · rintro ⟨B, hB⟩
    let c := liftTorusOrbitFillingClass (A.relativePolyhedralBoundaryCompletionIsometry hEffective x)
    have hMass := hB.transfer A
    change HasTorusAmbientMassBound (A.relativePolyhedralTransferOneCompletion x.val) _ at hMass
    rw [← A.quotientAmbientBoundary_relativePolyhedralBoundaryCompletionIsometry hEffective x] at hMass
    change HasTorusAmbientMassBound (torusIndicatorBoundaryInAmbientCompletion basis c) _ at hMass
    have hNonneg := (norm_nonneg _).trans (norm_le_of_hasTorusAmbientMassBound _ hMass)
    exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top
      ((hasTorusAmbientMassBound_iff_indicatorPerimeter_le c hNonneg).mp hMass)

/-- Finite-mass relative boundaries can be joined by paths which stay
within the finite-mass relative cycle space. -/
theorem isPathConnected_finiteMassRelativeBoundaries
    (hEffective : ∀ g : G, A.linear g = 1 → A.translation g = 0 → g = 1) :
    IsPathConnected {x : Completion A.RelativePolyhedralOneChains |
      x ∈ A.completedRelativePolyhedralBoundaries ∧ ∃ B, A.HasRelativePolyhedralMassBound x B} := by
  let _ := A.torusMulAction
  let J := torusIndicatorBoundaryInAmbientCompletion basis
  let P := A.projectRelativePolyhedralOneCompletion
  let S := {c : IndicatorFilling.ComplementQuotient (latticeArea basis) |
    torusIndicatorClassPerimeter c ≠ ∞}
  have hImage : P '' (J '' S) = {x : Completion A.RelativePolyhedralOneChains |
      x ∈ A.completedRelativePolyhedralBoundaries ∧ ∃ B, A.HasRelativePolyhedralMassBound x B} := by
    ext x
    constructor
    · rintro ⟨_, ⟨c, hc, rfl⟩, rfl⟩
      have hMass := (hasTorusAmbientMassBound_iff_indicatorPerimeter_le c ENNReal.toReal_nonneg).mpr
        (ENNReal.ofReal_toReal hc).ge
      exact ⟨A.projectRelativePolyhedralOneCompletion_indicatorBoundary_mem c,
        _, A.hasRelativePolyhedralMassBound_project hMass⟩
    · rintro ⟨hx, hMass⟩
      have hPer := (A.finitePerimeterQuotientRelativeBoundary_iff_hasMassBound hEffective ⟨x, hx⟩).mpr hMass
      obtain ⟨f, hf⟩ := A.exists_finitePerimeterFilling_of_completedRelativeBoundary hEffective ⟨⟨x, hx⟩, hPer⟩
      exact ⟨_, ⟨IndicatorFilling.project (latticeArea basis) f.val,
        by simpa only [S, mem_ofPred_eq, torusIndicatorClassPerimeter_project] using f.property, rfl⟩, hf⟩
  rw [← hImage]
  exact isPathConnected_ambientFinitePerimeterIndicatorBoundaries.image P.continuous

omit [Fintype G] in
private theorem zero_mem_finiteMassRelativeCycles :
    (0 : Completion A.RelativePolyhedralOneChains) ∈ {x | x ∈ A.completedRelativeCycles ∧
      ∃ B, A.HasRelativePolyhedralMassBound x B} := by
  refine ⟨map_zero _, 0, ?_⟩
  simpa only [map_zero] using A.hasRelativePolyhedralMassBound_project (hasTorusAmbientMassBound_zero basis)

/-- The zero component in the finite-mass cycle space consists of exactly
the finite-mass relative boundaries. -/
theorem connectedComponentIn_finiteMassRelativeCycles_zero
    (hEffective : ∀ g : G, A.linear g = 1 → A.translation g = 0 → g = 1) :
    connectedComponentIn {x : Completion A.RelativePolyhedralOneChains | x ∈ A.completedRelativeCycles ∧
      ∃ B, A.HasRelativePolyhedralMassBound x B} 0 =
      {x | x ∈ A.completedRelativePolyhedralBoundaries ∧ ∃ B, A.HasRelativePolyhedralMassBound x B} := by
  have hSub : {x : Completion A.RelativePolyhedralOneChains | x ∈ A.completedRelativeCycles ∧
      ∃ B, A.HasRelativePolyhedralMassBound x B} ⊆ A.completedRelativeCycles := fun _ h => h.1
  have hPath := A.isPathConnected_finiteMassRelativeBoundaries hEffective
  refine Subset.antisymm (fun x hx => ?_) (hPath.isConnected.isPreconnected.subset_connectedComponentIn ?_ ?_)
  · exact ⟨(A.connectedComponentIn_completedRelativeCycles_zero hEffective) ▸ (connectedComponentIn_mono 0 hSub hx),
      (connectedComponentIn_subset _ 0 hx).2⟩
  · exact ⟨A.completedRelativeBoundarySubgroup.zero_mem, A.zero_mem_finiteMassRelativeCycles.2⟩
  · exact fun x hx => ⟨A.relativeEndpointCompletion_eq_zero_of_mem_completedBoundaries hx.1, hx.2⟩

/-- The intrinsic metric class corresponding to the zero relative cycle. -/
noncomputable def intrinsicRelativeZeroCycle
    (hEffective : ∀ g : G, A.linear g = 1 → A.translation g = 0 → g = 1) :
    A.IntrinsicRelativeMetricCycles hEffective :=
  (A.intrinsicRelativeMetricCycleEquiv hEffective).symm ⟨0, A.zero_mem_finiteMassRelativeCycles⟩

/-- Residence in the intrinsic connected component of zero is equivalent
to being a completed relative boundary under the cycle isometry. -/
theorem mem_intrinsicRelativeZeroComponent_iff
    (hEffective : ∀ g : G, A.linear g = 1 → A.translation g = 0 → g = 1)
    (T : A.IntrinsicRelativeMetricCycles hEffective) :
    letI := A.intrinsicRelativeCyclePseudoMetric hEffective
    T ∈ connectedComponent (A.intrinsicRelativeZeroCycle hEffective) ↔
      (A.intrinsicRelativeMetricCycleEquiv hEffective T).val ∈ A.completedRelativePolyhedralBoundaries := by
  let _ := A.intrinsicRelativeCyclePseudoMetric hEffective
  let e := A.intrinsicRelativeMetricCycleEquiv hEffective
  let z := A.intrinsicRelativeZeroCycle hEffective
  have hz : e z = ⟨0, A.zero_mem_finiteMassRelativeCycles⟩ := e.apply_symm_apply _
  have hImage := e.toHomeomorph.image_connectedComponentIn (mem_univ z)
  change e '' connectedComponentIn univ z = connectedComponentIn (e '' univ) (e z) at hImage
  rw [connectedComponentIn_univ, image_univ, range_eq_univ.mpr e.surjective, connectedComponentIn_univ, hz] at hImage
  have hAmbient := connectedComponentIn_eq_image A.zero_mem_finiteMassRelativeCycles
  rw [A.connectedComponentIn_finiteMassRelativeCycles_zero hEffective] at hAmbient
  constructor
  · intro hT
    have hT' : e T ∈ connectedComponent (⟨0, A.zero_mem_finiteMassRelativeCycles⟩ :
        {x : Completion A.RelativePolyhedralOneChains | x ∈ A.completedRelativeCycles ∧
          ∃ B, A.HasRelativePolyhedralMassBound x B}) := hImage ▸ mem_image_of_mem e hT
    have hIn := mem_image_of_mem Subtype.val hT'
    rw [← hAmbient] at hIn
    exact hIn.1
  · intro hT
    have hIn : (e T).val ∈ {x | x ∈ A.completedRelativePolyhedralBoundaries ∧
        ∃ B, A.HasRelativePolyhedralMassBound x B} := ⟨hT, (e T).property.2⟩
    obtain ⟨U, hU, hEq⟩ := hAmbient ▸ hIn
    have hUT : e T ∈ connectedComponent (⟨0, A.zero_mem_finiteMassRelativeCycles⟩ :
        {x : Completion A.RelativePolyhedralOneChains | x ∈ A.completedRelativeCycles ∧
          ∃ B, A.HasRelativePolyhedralMassBound x B}) := (Subtype.ext hEq : U = e T) ▸ hU
    rw [← hImage] at hUT
    exact e.injective.mem_set_image.mp hUT

/-- The intrinsic zero component, with its flat topology inherited from
the metric cycle space. -/
noncomputable abbrev IntrinsicRelativeZeroComponent
    (hEffective : ∀ g : G, A.linear g = 1 → A.translation g = 0 → g = 1) : Type := by
  let _ := A.intrinsicRelativeCyclePseudoMetric hEffective
  exact {T // T ∈ connectedComponent (A.intrinsicRelativeZeroCycle hEffective)}

/-- The verified boundary model maps isometrically onto the connected
component of zero in the intrinsic finite-mass cycle space. -/
noncomputable def quotientIntrinsicRelativeZeroComponentIsometry
    (hEffective : ∀ g : G, A.linear g = 1 → A.translation g = 0 → g = 1) :
    letI := A.torusMulAction
    letI := A.intrinsicRelativeCyclePseudoMetric hEffective
    A.FinitePerimeterQuotientRelativeBoundary hEffective ≃ᵢ A.IntrinsicRelativeZeroComponent hEffective := by
  let _ := A.torusMulAction
  let _ := A.intrinsicRelativeCyclePseudoMetric hEffective
  let e := A.intrinsicRelativeMetricCycleEquiv hEffective
  let F (x : A.FinitePerimeterQuotientRelativeBoundary hEffective) :
      {x : Completion A.RelativePolyhedralOneChains // x ∈ A.completedRelativeCycles ∧
        ∃ B, A.HasRelativePolyhedralMassBound x B} :=
    ⟨x.val.val, A.relativeEndpointCompletion_eq_zero_of_mem_completedBoundaries x.val.property,
      (A.finitePerimeterQuotientRelativeBoundary_iff_hasMassBound hEffective x.val).mp x.property⟩
  let J (x : A.FinitePerimeterQuotientRelativeBoundary hEffective) : A.IntrinsicRelativeZeroComponent hEffective :=
    ⟨e.symm (F x), (A.mem_intrinsicRelativeZeroComponent_iff hEffective _).mpr (by
      change (e (e.symm (F x))).val ∈ _
      rw [e.apply_symm_apply]
      exact x.val.property)⟩
  have hIso : Isometry J := by
    apply Isometry.of_dist_eq
    intro x y
    change dist (e.symm (F x)) (e.symm (F y)) = dist x.val.val y.val.val
    rw [e.symm.isometry.dist_eq]
    rfl
  have hSurj : Function.Surjective J := by
    intro T
    have hBoundary := (A.mem_intrinsicRelativeZeroComponent_iff hEffective T.val).mp T.property
    let x : A.completedRelativePolyhedralBoundaries := ⟨(e T.val).val, hBoundary⟩
    have hPer := (A.finitePerimeterQuotientRelativeBoundary_iff_hasMassBound hEffective x).mpr (e T.val).property.2
    exact ⟨⟨x, hPer⟩, Subtype.ext (e.symm_apply_apply T.val)⟩
  exact ⟨Equiv.ofBijective J ⟨hIso.injective, hSurj⟩, hIso⟩

/-- Transport to the intrinsic zero component preserves the underlying
relative formal class. -/
theorem quotientIntrinsicRelativeZeroComponentIsometry_apply_class
    (hEffective : ∀ g : G, A.linear g = 1 → A.translation g = 0 → g = 1) :
    letI := A.torusMulAction
    letI := A.intrinsicRelativeCyclePseudoMetric hEffective
    ∀ x : A.FinitePerimeterQuotientRelativeBoundary hEffective,
      (A.intrinsicRelativeMetricCycleEquiv hEffective
        (A.quotientIntrinsicRelativeZeroComponentIsometry hEffective x).val).val = x.val.val := by
  let _ := A.torusMulAction
  let _ := A.intrinsicRelativeCyclePseudoMetric hEffective
  intro x
  let e := A.intrinsicRelativeMetricCycleEquiv hEffective
  let X : {z : Completion A.RelativePolyhedralOneChains // z ∈ A.completedRelativeCycles ∧
      ∃ B, A.HasRelativePolyhedralMassBound z B} :=
    ⟨x.val.val, A.relativeEndpointCompletion_eq_zero_of_mem_completedBoundaries x.val.property,
      (A.finitePerimeterQuotientRelativeBoundary_iff_hasMassBound hEffective x.val).mp x.property⟩
  change (e (e.symm X)).val = X.val
  rw [e.apply_symm_apply]

end MinMax.FlatTorus.AffineTorusAction
