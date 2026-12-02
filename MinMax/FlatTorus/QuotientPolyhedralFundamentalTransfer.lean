import MinMax.FlatTorus.AffinePolyhedralFundamentalDomain
import MinMax.FlatTorus.QuotientRelativeTransferRange

/-! # Transfer onto polyhedral quotient filling boundaries -/

namespace MinMax.FlatTorus.AffineTorusAction

open Filter MeasureTheory Set Topology UniformSpace
open scoped ENNReal Pointwise

variable {G : Type*} [Group G] [Fintype G] {basis : LatticeBasis} (A : AffineTorusAction G basis)

/-- An invariant polyhedral indicator is the unsigned orbit sum of a
polyhedral indicator supported in a measurable fundamental domain. -/
theorem exists_unsignedOrbitPolyhedralFilling_eq_indicator
    (hEffective : ∀ g : G, A.linear g = 1 → A.translation g = 0 → g = 1)
    (v : torusPolyhedralDensities basis) (hIndicator : ∀ᵐ x ∂latticeArea basis, v.val x = 0 ∨ v.val x = 1)
    (hInv : ∀ g : G, A.transportDensity g 1 v.val = v.val) :
    ∃ u : torusPolyhedralDensities basis, (∀ᵐ x ∂latticeArea basis, u.val x = 0 ∨ u.val x = 1) ∧
      A.orbitUnsignedPolyhedralFilling u = v := by
  classical
  let _ := A.torusMulAction
  obtain ⟨T, _, hT, hDisjoint, hCover⟩ := A.exists_polyhedral_affineFundamentalDomain hEffective
  let F : Set (Torus basis) := {x | v.val x = 1}
  have hF : (⇑v.val : Torus basis → ℝ) =ᵐ[latticeArea basis] F.indicator 1 := by
    filter_upwards [hIndicator] with x hx
    rcases hx with hx | hx <;> simp [F, indicator, hx]
  obtain ⟨u, hu⟩ := hT.inter (show HasPolyhedralIndicator F from ⟨v, hF⟩)
  refine ⟨u, hu.mono (fun x hx => by by_cases h : x ∈ T ∩ F <;> simp [hx, indicator, h]), ?_⟩
  apply Subtype.ext
  apply Lp.ext
  let V (g : G) := (A.pushUnsignedPolyhedralFilling g u).val
  have hSum : (A.orbitUnsignedPolyhedralFilling u).val = ∑ g : G, V g :=
    map_sum (torusPolyhedralDensities basis).subtype _ _
  rw [hSum]
  have hTerm (g : G) : ∀ᵐ x ∂latticeArea basis, V g x = (g • T).indicator (⇑v.val) x := by
    let m := (A.measurePreserving_flatArea_torusMulAction g⁻¹).quasiMeasurePreserving
    filter_upwards [A.ae_transportDensity g 1 u.val, m.ae hu, m.ae hF,
      A.ae_transportDensity g 1 v.val] with x hU hPart hFull hV
    change u.val (A.smulHomeomorph g⁻¹ x) = (T ∩ F).indicator 1 (A.smulHomeomorph g⁻¹ x) at hPart
    change v.val (A.smulHomeomorph g⁻¹ x) = F.indicator 1 (A.smulHomeomorph g⁻¹ x) at hFull
    rw [hInv g, one_mul] at hV
    change (A.transportDensity g 1 u.val) x = (g • T).indicator (⇑v.val) x
    rw [hU, one_mul, hPart]
    change (T ∩ F).indicator (1 : Torus basis → ℝ) (g⁻¹ • x) = (g • T).indicator (⇑v.val) x
    by_cases h : g⁻¹ • x ∈ T
    · rw [indicator_of_mem (mem_smul_set_iff_inv_smul_mem.mpr h), hV, hFull]
      change (T ∩ F).indicator (1 : Torus basis → ℝ) (g⁻¹ • x) = F.indicator 1 (g⁻¹ • x)
      by_cases hf : g⁻¹ • x ∈ F <;> simp [indicator, h, hf]
    · simp [indicator, h, mem_smul_set_iff_inv_smul_mem]
  have hAll := ae_all_iff.mpr hTerm
  filter_upwards [Lp.coeFn_finsetSum Finset.univ V, hAll, hCover] with x hLp hTerms hC
  change (x ∈ ⋃ g : G, g • T) = (x ∈ (univ : Set (Torus basis))) at hC
  obtain ⟨g, hg⟩ := mem_iUnion.mp (hC ▸ mem_univ x)
  change (∑ g : G, V g) x = _ at hLp
  rw [hLp, Finset.sum_apply, Finset.sum_eq_single g]
  · rw [hTerms g, indicator_of_mem hg]
  · intro k _ hne
    rw [hTerms k, indicator_of_notMem fun hk => disjoint_left.mp (hDisjoint hne) hk hg]
  · exact fun h => (h (Finset.mem_univ g)).elim

attribute [local instance] torusAmbientPolyhedralFlatGroup

/-- For an effective action, transfer of relative polyhedral boundaries
has dense image in the lifted quotient indicator boundary space. -/
theorem closure_image_completedRelativePolyhedralBoundaries_eq_range_quotientAmbientBoundary
    (hEffective : ∀ g : G, A.linear g = 1 → A.translation g = 0 → g = 1) :
    letI := A.torusMulAction
    closure (A.relativePolyhedralTransferOneCompletion '' A.completedRelativePolyhedralBoundaries) =
      range A.quotientAmbientBoundary := by
  let _ := A.torusMulAction
  let _ := quotientLiftedIndicatorFlatMetric (G := G) (basis := basis)
  let W := A.relativePolyhedralTransferOneCompletion '' A.completedRelativePolyhedralBoundaries
  let J := A.quotientAmbientBoundary
  have hJ := A.isClosedEmbedding_quotientAmbientBoundary
  apply le_antisymm
  · refine closure_minimal ?_ hJ.isClosed_range
    exact image_subset_iff.mpr fun x hx =>
      A.relativePolyhedralTransferOneCompletion_mem_range_quotientAmbientBoundary hx
  · have hClosure : closure A.quotientPolyhedralClasses = univ := by
      simpa only [le_top, and_true, ofPred_mem_eq, ofPred_true] using
        A.closure_quotientPolyhedralClasses_liftedPerimeter_le ∞
    have hSub : A.quotientPolyhedralClasses ⊆ J ⁻¹' closure W := by
      rintro _ ⟨f, hf, rfl⟩
      let L := liftTorusOrbitFilling f
      let v : torusPolyhedralDensities basis := ⟨L.val, hf⟩
      have hInv (g : G) : A.transportDensity g 1 v.val = v.val := by
        apply Lp.ext
        filter_upwards [A.ae_transportDensity g 1 v.val, A.ae_affineInvariant_liftTorusOrbitFilling g f]
          with x hx hx'
        rw [hx, one_mul]
        exact hx'
      obtain ⟨u, _, hU⟩ := A.exists_unsignedOrbitPolyhedralFilling_eq_indicator hEffective v L.property hInv
      let b := A.relativePolyhedralBoundaryTwo (A.projectRelativePolyhedralTwo u)
      have hB : (b : Completion A.RelativePolyhedralOneChains) ∈ A.completedRelativePolyhedralBoundaries :=
        subset_closure (mem_range_self (A.projectRelativePolyhedralTwo u))
      apply subset_closure
      refine ⟨b, hB, ?_⟩
      have hPar : torusPolyhedralParity v = IndicatorFilling.project (latticeArea basis) L := by
        unfold torusPolyhedralParity
        congr 1
        exact Subtype.ext (densityParity_eq_of_indicator L)
      change A.relativePolyhedralTransferOneCompletion
          (A.relativePolyhedralBoundaryTwo (A.projectRelativePolyhedralTwo u)) =
        torusIndicatorBoundaryInAmbientCompletion basis (liftTorusOrbitFillingClass (IndicatorFilling.project _ f))
      rw [A.relativePolyhedralTransferOneCompletion_coe, A.relativePolyhedralTransferOne_boundaryTwo_project,
        ← A.modTwoBoundary_orbitUnsignedPolyhedralFilling, hU, liftTorusOrbitFillingClass_project,
        ← hPar, ← torusParityOfPolyhedralBoundary_boundaryModTwo, torusIndicatorBoundaryInAmbientCompletion_polyhedral]
      change _ = (torusPolyhedralBoundaryInclusion basis (torusPolyhedralBoundaryModTwo basis v) :
        TorusAmbientFlatChains basis)
      rw [torusPolyhedralBoundaryInclusion_boundaryModTwo]
    have h := closure_minimal hSub (isClosed_closure.preimage hJ.continuous)
    rw [hClosure] at h
    rintro _ ⟨x, rfl⟩
    exact h (mem_univ x)

end MinMax.FlatTorus.AffineTorusAction
