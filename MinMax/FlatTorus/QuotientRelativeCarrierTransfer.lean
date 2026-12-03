import MinMax.FlatTorus.QuotientRelativeCarrierSheets

/-! # Transfer of the class of a regular carrier sheet -/

namespace MinMax.FlatTorus.AffineTorusAction

open Function MeasureTheory Set
open scoped ENNReal

variable {G : Type*} [Group G] [Fintype G] {basis : LatticeBasis} (A : AffineTorusAction G basis)

attribute [local instance] torusAmbientPolyhedralFlatGroup

/-- The inverse image of the projected carrier of a regular sheet consists of
its disjoint affine translates. Its torus mod-two class is the transfer of the
relative class, and its length is multiplied by the order of the group. -/
theorem relativeCarrierTransfer_of_regular_sheet {S : Set (Torus basis)}
    (hS : MeasurableSet S) (hL : (μH[1] : Measure (Torus basis)) S < ∞)
    {z : TorusAmbientFlatChains basis} (hz : HasTorusRectifiableCarrierClass S z) :
    letI := A.torusMulAction
    let q := torusOrbitProjection G basis
    Set.InjOn q S → q '' S ⊆ A.regularOrbitLocus →
    let T := q ⁻¹' (q '' S)
    HasTorusRectifiableCarrierClass T
      (A.relativePolyhedralTransferOneCompletion (A.projectRelativePolyhedralOneCompletion z)) ∧
      (μH[1] : Measure (Torus basis)) T = (Fintype.card G : ℝ≥0∞) * (μH[1] : Measure (Torus basis)) S := by
  let _ := A.torusMulAction
  intro q hInj hRegular T
  let μ := (μH[1] : Measure (Torus basis))
  let e (g : G) := A.smulHomeomorph g
  let B (g : G) := e g '' S
  let y (g : G) := A.pushAmbientFlatChain g z
  have hB (g : G) : MeasurableSet (B g) := (e g).toMeasurableEquiv.measurableSet_image.mpr hS
  have hY (g : G) : HasTorusRectifiableCarrierClass (B g) (y g) :=
    A.hasTorusRectifiableCarrierClass_push g hz
  have hLength (g : G) : μ (B g) = μ S :=
    (A.isometry_smul g).hausdorffMeasure_image (Or.inl zero_le_one) S
  have hDis : Pairwise (Disjoint on B) := by
    intro g k hne
    apply disjoint_left.mpr
    rintro _ ⟨x, hx, rfl⟩ ⟨w, hw, he⟩
    have hEq : q x = q w := (A.torusOrbitProjection_affine g x).symm.trans
      ((congrArg q he).symm.trans (A.torusOrbitProjection_affine k w))
    obtain rfl := hInj hx hw hEq
    have hStab := A.stabilizer_eq_bot_of_projection_mem_regularOrbitLocus x (hRegular (mem_image_of_mem q hx))
    have hFix : g⁻¹ * k ∈ MulAction.stabilizer G x := by
      change (g⁻¹ * k) • x = x
      rw [mul_smul, show k • x = g • x from he, inv_smul_smul]
    rw [hStab, Subgroup.mem_bot] at hFix
    exact hne (inv_mul_eq_one.mp hFix)
  have hAll : (⋃ g, B g) = T := by
    ext x
    constructor
    · rintro hx
      obtain ⟨g, w, hw, rfl⟩ := mem_iUnion.mp hx
      exact ⟨w, hw, (A.torusOrbitProjection_affine g w).symm⟩
    · rintro ⟨w, hw, hx⟩
      obtain ⟨g, hg⟩ := Quotient.exact hx.symm
      exact mem_iUnion.mpr ⟨g, w, hw, hg⟩
  have hFinite : (∑' g, μ (B g)) < ∞ := by
    rw [tsum_fintype]
    exact ENNReal.sum_lt_top.mpr fun g _ => (hLength g).trans_lt hL
  have hAEDis : Pairwise (AEDisjoint μ on B) := by
    intro g k hne
    change μ (B g ∩ B k) = 0
    rw [disjoint_iff_inter_eq_empty.mp (hDis hne), measure_empty]
  have hTransfer := hasTorusRectifiableCarrierClass_iUnion_of_pairwise B hB y hY hFinite hAEDis
  rw [hAll, tsum_fintype] at hTransfer
  constructor
  · rw [A.relativePolyhedralTransferOneCompletion_project, A.orbitAmbientTransfer_apply]
    exact hTransfer
  · change μ T = (Fintype.card G : ℝ≥0∞) * μ S
    rw [← hAll, measure_iUnion hDis hB, tsum_fintype]
    simp only [hLength, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

end MinMax.FlatTorus.AffineTorusAction
