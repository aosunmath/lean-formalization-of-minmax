import MinMax.FlatTorus.TorusDeRhamCycleBoundary
import MinMax.FlatTorus.TorusAmbientWindingSeparation
import MinMax.FlatTorus.TorusIntegralFlatFillingCover

/-! # Finite-perimeter fillings of the de Rham zero component -/

namespace MinMax.FlatTorus

open MeasureTheory Set Topology UniformSpace
open scoped ENNReal

variable {basis : LatticeBasis}

attribute [local instance] torusAmbientPolyhedralFlatGroup torusDeRhamIntegralFlatOneMetric
  torusIndicatorFlatMetric

private theorem ambientConnectedComponentIn_finiteMassCycles_zero :
    connectedComponentIn {x : TorusAmbientFlatChains basis |
        torusAmbientEndpoint basis x = 0 ∧ ∃ B, HasTorusAmbientMassBound x B} 0 =
      torusIndicatorBoundaryInAmbientCompletion basis '' {a | torusIndicatorClassPerimeter a ≠ ∞} := by
  let Z : Set (TorusAmbientFlatChains basis) :=
    {x | torusAmbientEndpoint basis x = 0 ∧ ∃ B, HasTorusAmbientMassBound x B}
  let C : Set (TorusAmbientFlatChains basis) := {x | torusAmbientEndpoint basis x = 0}
  let F := torusIndicatorBoundaryInAmbientCompletion basis
  have hSub : Z ⊆ C := fun _ hx => hx.1
  have hAll : connectedComponentIn Z 0 ⊆ range F :=
    (connectedComponentIn_mono 0 hSub).trans_eq connectedComponentIn_torusAmbientCycles_zero
  have hPer (a : IndicatorFilling.ComplementQuotient (latticeArea basis)) :
      (∃ B, HasTorusAmbientMassBound (F a) B) ↔ torusIndicatorClassPerimeter a ≠ ∞ := by
    constructor
    · rintro ⟨B, hB⟩
      have hB₀ := (norm_nonneg _).trans (norm_le_of_hasTorusAmbientMassBound _ hB)
      exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top
        ((hasTorusAmbientMassBound_iff_indicatorPerimeter_le a hB₀).mp hB)
    · intro ha
      refine ⟨(torusIndicatorClassPerimeter a).toReal, ?_⟩
      exact (hasTorusAmbientMassBound_iff_indicatorPerimeter_le a ENNReal.toReal_nonneg).mpr
        (ENNReal.ofReal_toReal ha).ge
  have h0Z : (0 : TorusAmbientFlatChains basis) ∈ Z :=
    ⟨map_zero _, ⟨0, hasTorusAmbientMassBound_zero basis⟩⟩
  have h0F : (0 : TorusAmbientFlatChains basis) ∈ F '' {a | torusIndicatorClassPerimeter a ≠ ∞} := by
    obtain ⟨a, ha⟩ := hAll (mem_connectedComponentIn h0Z)
    exact ⟨a, (hPer a).mp (ha ▸ h0Z.2), ha⟩
  have hIncluded : F '' {a | torusIndicatorClassPerimeter a ≠ ∞} ⊆ Z := by
    rintro _ ⟨a, ha, rfl⟩
    have hC : F a ∈ C := connectedComponentIn_subset C 0
      (connectedComponentIn_torusAmbientCycles_zero.symm ▸ mem_range_self a)
    exact ⟨hC, (hPer a).mpr ha⟩
  have hPath : IsPathConnected (F '' {a | torusIndicatorClassPerimeter a ≠ ∞}) :=
    isPathConnected_ambientFinitePerimeterIndicatorBoundaries
  refine Subset.antisymm ?_ (hPath.isConnected.isPreconnected.subset_connectedComponentIn h0F hIncluded)
  intro x hx
  obtain ⟨a, rfl⟩ := hAll hx
  exact ⟨a, (hPer a).mp ((connectedComponentIn_subset Z 0 hx).2), rfl⟩

/-- The torus indicator boundary viewed as a de Rham flat current. -/
noncomputable def torusDeRhamIndicatorBoundary (basis : LatticeBasis) :
    IndicatorFilling.ComplementQuotient (latticeArea basis) → TorusDeRhamIntegralFlatOneCompletion basis :=
  (torusDeRhamIntegralFlatOneCompletionEquiv basis).symm ∘
    torusIndicatorBoundaryInAmbientCompletion basis

theorem isometry_torusDeRhamIndicatorBoundary : Isometry (torusDeRhamIndicatorBoundary basis) :=
  (torusDeRhamIntegralFlatOneCompletionEquiv basis).symm.isometry.comp
    isometry_torusIndicatorBoundaryInAmbientCompletion

/-- The zero component of the finite-mass de Rham cycle space is exactly
the set of boundaries of finite-perimeter fillings. -/
theorem connectedComponentIn_torusDeRhamFiniteMassCycles_zero :
    connectedComponentIn {x : TorusDeRhamIntegralFlatOneCompletion basis |
        torusDeRhamIntegralFlatOneEndpoint basis x = 0 ∧ ∃ B, HasTorusDeRhamMassBound x B} 0 =
      torusDeRhamIndicatorBoundary basis '' {a | torusIndicatorClassPerimeter a ≠ ∞} := by
  let e := torusDeRhamIntegralFlatOneCompletionEquiv basis
  let Z : Set (TorusAmbientFlatChains basis) :=
    {x | torusAmbientEndpoint basis x = 0 ∧ ∃ B, HasTorusAmbientMassBound x B}
  have h0 : (0 : TorusAmbientFlatChains basis) ∈ Z :=
    ⟨map_zero _, ⟨0, hasTorusAmbientMassBound_zero basis⟩⟩
  have hPre : (0 : TorusDeRhamIntegralFlatOneCompletion basis) ∈ e ⁻¹' Z := by
    change e 0 ∈ Z
    rw [show e 0 = 0 from torusDeRhamIntegralFlatOneCompletionEquiv_zero]
    exact h0
  have hImage := e.toHomeomorph.image_connectedComponentIn hPre
  change e '' connectedComponentIn (e ⁻¹' Z) 0 =
    connectedComponentIn (e '' (e ⁻¹' Z)) (e 0) at hImage
  rw [image_preimage_eq _ e.surjective,
    show e 0 = 0 from torusDeRhamIntegralFlatOneCompletionEquiv_zero,
    ambientConnectedComponentIn_finiteMassCycles_zero] at hImage
  apply e.injective.image_injective
  change e '' connectedComponentIn (e ⁻¹' Z) 0 = e '' (torusDeRhamIndicatorBoundary basis '' _)
  rw [hImage, image_image]
  congr 1
  funext a
  exact (e.apply_symm_apply _).symm

/-- The de Rham indicator boundary has mass bounded by B exactly when the
perimeter of the filling is bounded by B. -/
theorem hasTorusDeRhamMassBound_indicatorBoundary_iff
    (a : IndicatorFilling.ComplementQuotient (latticeArea basis)) {B : ℝ} (hB : 0 ≤ B) :
    HasTorusDeRhamMassBound (torusDeRhamIndicatorBoundary basis a) B ↔
      torusIndicatorClassPerimeter a ≤ ENNReal.ofReal B := by
  rw [HasTorusDeRhamMassBound, torusDeRhamIndicatorBoundary, Function.comp_apply,
    (torusDeRhamIntegralFlatOneCompletionEquiv basis).apply_symm_apply]
  exact hasTorusAmbientMassBound_iff_indicatorPerimeter_le a hB

/-- Finite-perimeter filling classes carry the flat topology of the
finite-mass de Rham zero component. -/
noncomputable def torusDeRhamFiniteMassZeroComponentHomeomorph (basis : LatticeBasis) :
    {a : IndicatorFilling.ComplementQuotient (latticeArea basis) //
      torusIndicatorClassPerimeter a ≠ ∞} ≃ₜ
      connectedComponentIn {x : TorusDeRhamIntegralFlatOneCompletion basis |
        torusDeRhamIntegralFlatOneEndpoint basis x = 0 ∧ ∃ B, HasTorusDeRhamMassBound x B} 0 :=
  (isometry_torusDeRhamIndicatorBoundary.isEmbedding.homeomorphImage _).trans
    (Homeomorph.setCongr connectedComponentIn_torusDeRhamFiniteMassCycles_zero.symm)

/-- The complementary filling projection on the finite-mass de Rham
zero component. -/
noncomputable def torusDeRhamFiniteMassFillingProjection (basis : LatticeBasis)
    (f : FinitePerimeterFilling basis) :
    connectedComponentIn {x : TorusDeRhamIntegralFlatOneCompletion basis |
      torusDeRhamIntegralFlatOneEndpoint basis x = 0 ∧ ∃ B, HasTorusDeRhamMassBound x B} 0 :=
  torusDeRhamFiniteMassZeroComponentHomeomorph basis
    ⟨IndicatorFilling.project (latticeArea basis) f.val,
      by simpa only [torusIndicatorClassPerimeter_project] using f.property⟩

theorem isCoveringMap_torusDeRhamFiniteMassFillingProjection :
    IsCoveringMap (torusDeRhamFiniteMassFillingProjection basis) := by
  have hμ : latticeArea basis univ ≠ 0 := by
    rw [latticeArea_univ, ENNReal.ofReal_ne_zero_iff]
    exact abs_pos.mpr (signedLatticeArea_ne_zero basis)
  let S : Set (IndicatorFilling.ComplementQuotient (latticeArea basis)) :=
    {a | torusIndicatorClassPerimeter a ≠ ∞}
  have hCover : IsCoveringMap (S.restrictPreimage (IndicatorFilling.project (latticeArea basis))) :=
    (IndicatorFilling.isAddQuotientCoveringMap_project _ hμ).isCoveringMap.restrictPreimage S
  exact hCover.homeomorph_comp (torusDeRhamFiniteMassZeroComponentHomeomorph basis)

/-- The two preimages of a finite-mass zero-component boundary are its
filling and the complement of that filling. -/
theorem torusDeRhamFiniteMassFillingProjection_eq_iff
    (f g : FinitePerimeterFilling basis) :
    torusDeRhamFiniteMassFillingProjection basis f = torusDeRhamFiniteMassFillingProjection basis g ↔
      f.val = g.val ∨ f.val = IndicatorFilling.complement (latticeArea basis) g.val := by
  unfold torusDeRhamFiniteMassFillingProjection
  rw [(torusDeRhamFiniteMassZeroComponentHomeomorph basis).injective.eq_iff]
  constructor
  · intro h
    exact (IndicatorFilling.project_eq_iff _).mp (congrArg Subtype.val h)
  · intro h
    exact Subtype.ext ((IndicatorFilling.project_eq_iff _).mpr h)

end MinMax.FlatTorus
