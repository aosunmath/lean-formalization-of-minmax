import MinMax.FlatTorus.AffineAmbientIndicatorEquivariance
import MinMax.FlatTorus.AffinePolyhedralFundamentalDomain
import MinMax.FlatTorus.QuotientRelativeAmbientProjection
import MinMax.FlatTorus.TorusIndicatorIntersection
import MinMax.FlatTorus.TorusIntegerDensityAmbientBoundary

/-! # Relative transfer of finite-perimeter fundamental-domain fillings -/

namespace MinMax.FlatTorus.AffineTorusAction

open Filter MeasureTheory Set Topology UniformSpace
open scoped ENNReal Pointwise

variable {G : Type*} [Group G] [Fintype G] {basis : LatticeBasis} (A : AffineTorusAction G basis)

attribute [local instance] torusAmbientPolyhedralFlatGroup

private noncomputable def indicatorBoundary (f : IndicatorFilling (latticeArea basis)) : TorusAmbientFlatChains basis :=
  torusIndicatorBoundaryInAmbientCompletion basis (IndicatorFilling.project (latticeArea basis) f)

omit [Fintype G] in
/-- Projection of an ambient indicator boundary is a completed relative boundary. -/
theorem projectRelativePolyhedralOneCompletion_indicatorBoundary_mem
    (c : IndicatorFilling.ComplementQuotient (latticeArea basis)) :
    A.projectRelativePolyhedralOneCompletion (torusIndicatorBoundaryInAmbientCompletion basis c) ∈
      A.completedRelativePolyhedralBoundaries := by
  let _ := torusIndicatorFlatMetric (basis := basis)
  let J := torusIndicatorBoundaryInAmbientCompletion basis
  let P := A.projectRelativePolyhedralOneCompletion
  have hP : Continuous (P ∘ J) := P.continuous.comp isometry_torusIndicatorBoundaryInAmbientCompletion.continuous
  apply isClosed_property (denseRange_torusPolyhedralParity (basis := basis))
    (p := fun c => P (J c) ∈ A.completedRelativePolyhedralBoundaries) (isClosed_closure.preimage hP)
  intro u
  change A.projectRelativePolyhedralOneCompletion
    (torusIndicatorBoundaryInAmbientCompletion basis (torusPolyhedralParity u)) ∈ _
  rw [torusIndicatorBoundaryInAmbientCompletion_polyhedralParity, A.projectRelativePolyhedralOneCompletion_coe,
    ← A.relativePolyhedralBoundaryTwo_project]
  exact subset_closure (mem_range_self (A.projectRelativePolyhedralTwo u))

/-- An invariant finite-perimeter filling is the sum of the translates of
its restriction to a polyhedral fundamental domain. -/
theorem exists_finitePerimeterFilling_unsignedOrbitSum_eq
    (hEffective : ∀ g : G, A.linear g = 1 → A.translation g = 0 → g = 1)
    (f : FinitePerimeterFilling basis)
    (hInv : ∀ g : G, A.transportIndicatorFilling g f.val = f.val) :
    ∃ u : FinitePerimeterFilling basis,
      (∑ g : G, (A.transportIndicatorFilling g u.val).val) = f.val.val := by
  classical
  let _ := A.torusMulAction
  obtain ⟨T, _, ⟨p, hp⟩, hDisjoint, hCover⟩ := A.exists_polyhedral_affineFundamentalDomain hEffective
  let e : IndicatorFilling (latticeArea basis) := ⟨p.val, hp.mono (fun x hx => by
    by_cases h : x ∈ T <;> simp [hx, indicator, h])⟩
  let v := IndicatorFilling.inter e f.val
  obtain ⟨W, hWfin, hW⟩ := (torusAreaDensityPerimeter_ne_top_iff f.val.val).mp f.property
  let _ := hWfin
  have hPER := torusAreaDensityPerimeter_inter_le e f.val (torusPolyhedralBoundary basis p).val W
    (torusPolyhedralBoundary_apply p) hW
  let u : FinitePerimeterFilling basis := ⟨v, ne_top_of_le_ne_top (by finiteness) hPER⟩
  let V (g : G) := A.transportIndicatorFilling g v
  have hTerm (g : G) : ∀ᵐ x ∂latticeArea basis,
      (V g).val x = (g • T).indicator (⇑f.val.val) x := by
    let m := (A.measurePreserving_flatArea_torusMulAction g⁻¹).quasiMeasurePreserving
    filter_upwards [A.ae_transportDensity g 1 v.val, m.ae (IndicatorFilling.coeFn_inter e f.val),
      m.ae hp, A.ae_transportDensity g 1 f.val.val] with x hU hInter hPart hFull
    change (A.transportDensity g 1 f.val.val) x = 1 * f.val.val (A.smulHomeomorph g⁻¹ x) at hFull
    rw [show A.transportDensity g 1 f.val.val = f.val.val from congrArg Subtype.val (hInv g), one_mul] at hFull
    change (A.transportDensity g 1 v.val) x = _
    rw [hU, one_mul]
    change v.val (g⁻¹ • x) = _
    change f.val.val x = f.val.val (g⁻¹ • x) at hFull
    rw [hInter, show e.val (g⁻¹ • x) = _ from hPart, ← hFull]
    change T.indicator (1 : Torus basis → ℝ) (g⁻¹ • x) * f.val.val x = _
    by_cases hx : g⁻¹ • x ∈ T <;> simp [indicator, hx, mem_smul_set_iff_inv_smul_mem]
  refine ⟨u, ?_⟩
  apply Lp.ext
  change (⇑(∑ g : G, (V g).val) : Torus basis → ℝ) =ᵐ[latticeArea basis] ⇑f.val.val
  filter_upwards [Lp.coeFn_finsetSum Finset.univ (fun g => (V g).val), ae_all_iff.mpr hTerm, hCover]
    with x hLp hTerms hC
  obtain ⟨g, hg⟩ := mem_iUnion.mp (hC ▸ mem_univ x)
  rw [hLp, Finset.sum_apply, Finset.sum_eq_single g]
  · rw [hTerms g, indicator_of_mem hg]
  · intro k _ hne
    rw [hTerms k, indicator_of_notMem fun hk => disjoint_left.mp (hDisjoint hne) hk hg]
  · exact fun h => (h (Finset.mem_univ g)).elim

/-- Relative transfer of an indicator boundary is the boundary of the
unsigned sum of the translated indicators whenever the sum is an indicator. -/
theorem relativeProjection_transfer_indicatorBoundary_eq_of_unsignedOrbitSum
    (u f : IndicatorFilling (latticeArea basis))
    (hU : (∑ g : G, (A.transportIndicatorFilling g u).val) = f.val) :
    A.relativePolyhedralTransferOneCompletion (A.projectRelativePolyhedralOneCompletion (indicatorBoundary u)) =
      indicatorBoundary f := by
  classical
  let V (g : G) := A.transportIndicatorFilling g u
  let D (a : IndicatorFilling (latticeArea basis)) : torusIntegerAreaDensities basis :=
    ⟨a.val, a.property.mono fun x hx => by
      rcases hx with hx | hx
      · exact ⟨0, by simpa using hx⟩
      · exact ⟨1, by simpa using hx⟩⟩
  have hSum : ∑ g : G, D (V g) = D f := by
    apply Subtype.ext
    change (torusIntegerAreaDensities basis).subtype (∑ g : G, D (V g)) = f.val
    rw [map_sum]
    exact hU
  have hApply (a : IndicatorFilling (latticeArea basis)) :
      torusIntegerDensityAmbientBoundary basis (D a) = indicatorBoundary a := by
    change torusIndicatorBoundaryInAmbientCompletion basis
      (IndicatorFilling.project (latticeArea basis) (densityParityFilling (D a).val (D a).property)) = _
    rw [show densityParityFilling (D a).val (D a).property = a from Subtype.ext (densityParity_eq_of_indicator a)]
    rfl
  have hPush (g : G) : A.pushAmbientFlatChain g (indicatorBoundary u) = indicatorBoundary (V g) := by
    unfold indicatorBoundary
    rw [A.pushAmbientFlatChain_indicatorBoundary, A.transportIndicatorComplementClass_project]
  rw [A.relativePolyhedralTransferOneCompletion_project, A.orbitAmbientTransfer_apply]
  simp_rw [hPush, ← hApply]
  rw [← map_sum, hSum]

/-- Restricting an invariant finite-perimeter filling to a polyhedral
fundamental domain gives a finite-perimeter preimage of its boundary under
relative transfer. Its relative projection is a completed boundary. -/
theorem exists_finitePerimeterFilling_relativeProjection_transfer_eq_indicatorBoundary
    (hEffective : ∀ g : G, A.linear g = 1 → A.translation g = 0 → g = 1)
    (f : FinitePerimeterFilling basis)
    (hInv : ∀ g : G, A.transportIndicatorFilling g f.val = f.val) :
    ∃ u : FinitePerimeterFilling basis,
      A.projectRelativePolyhedralOneCompletion (indicatorBoundary u.val) ∈ A.completedRelativePolyhedralBoundaries ∧
      A.relativePolyhedralTransferOneCompletion (A.projectRelativePolyhedralOneCompletion (indicatorBoundary u.val)) =
        indicatorBoundary f.val := by
  obtain ⟨u, hU⟩ := A.exists_finitePerimeterFilling_unsignedOrbitSum_eq hEffective f hInv
  exact ⟨u, A.projectRelativePolyhedralOneCompletion_indicatorBoundary_mem _,
    A.relativeProjection_transfer_indicatorBoundary_eq_of_unsignedOrbitSum u.val f.val hU⟩

end MinMax.FlatTorus.AffineTorusAction
