import MinMax.FlatTorus.AffineUnsignedPolyhedralFillingTransfer
import MinMax.FlatTorus.QuotientFinitePerimeterPaths
import MinMax.FlatTorus.QuotientIntrinsicFlatAttainment
import MinMax.FlatTorus.TorusPolyhedralMass

/-!
# Area-controlled quotient fillings of relative polyhedral boundaries

The parity of the unsigned affine orbit sum of an oriented polyhedral
filling descends to the quotient.  Its quotient area is no larger than the
area of the original filling, and its boundary is the prescribed completed
relative polyhedral boundary class.
-/

namespace MinMax.FlatTorus.AffineTorusAction

open Filter MeasureTheory Set Topology UniformSpace
open scoped ENNReal

variable {G : Type*} [Group G] [Fintype G] {basis : LatticeBasis}
  (A : AffineTorusAction G basis)

attribute [local instance] torusAmbientPolyhedralFlatGroup

omit [Fintype G] in
/-- Unsigned affine transport preserves the area of a polyhedral filling. -/
theorem norm_pushUnsignedPolyhedralFilling (g : G)
    (v : torusPolyhedralDensities basis) :
    ‖(A.pushUnsignedPolyhedralFilling g v).val‖ = ‖v.val‖ := by
  change ‖A.transportDensity g 1 v.val‖ = ‖v.val‖
  rw [transportDensity, one_smul]
  exact (Lp.compMeasurePreservingₗᵢ ℝ (A.smulHomeomorph g⁻¹)
    (A.measurePreserving_flatArea_torusMulAction g⁻¹)).norm_map v.val

/-- The ordinary triangle inequality bounds the unsigned orbit area by the
covering degree times the original area. -/
theorem norm_orbitUnsignedPolyhedralFilling_le (v : torusPolyhedralDensities basis) :
    ‖(A.orbitUnsignedPolyhedralFilling v).val‖ ≤
      (Fintype.card G : ℝ) * ‖v.val‖ := by
  change ‖(↑(∑ g : G, A.pushUnsignedPolyhedralFilling g v) :
    Lp ℝ 1 (latticeArea basis))‖ ≤ _
  rw [show (↑(∑ g : G, A.pushUnsignedPolyhedralFilling g v) :
      Lp ℝ 1 (latticeArea basis)) =
    ∑ g : G, (A.pushUnsignedPolyhedralFilling g v).val from
      map_sum (torusPolyhedralDensities basis).subtype _ _]
  refine (norm_sum_le _ _).trans_eq ?_
  simp only [A.norm_pushUnsignedPolyhedralFilling, Finset.sum_const,
    Finset.card_univ, nsmul_eq_mul]

/-- Every relative polyhedral filling class has a quotient indicator filling
with exactly that boundary in the relative completion and with no larger
intrinsic quotient area. -/
theorem exists_quotientFinitePerimeterFilling_relativePolyhedralBoundary_area_le
    (hEffective : ∀ g : G, A.linear g = 1 → A.translation g = 0 → g = 1)
    (v : torusPolyhedralDensities basis) :
    letI := A.torusMulAction
    ∃ u : A.QuotientFinitePerimeterFilling,
      (A.quotientRelativeFillingProjection hEffective u.val).val =
          (A.relativePolyhedralBoundaryTwo (A.projectRelativePolyhedralTwo v) :
            Completion A.RelativePolyhedralOneChains) ∧
        ‖u.val.val‖ ≤ ‖v.val‖ := by
  let _ := A.torusMulAction
  let _ := quotientLiftedIndicatorFlatMetric (G := G) (basis := basis)
  let w := A.orbitUnsignedPolyhedralFilling v
  have hwInt : ∀ᵐ q ∂latticeArea basis, ∃ k : ℤ, w.val q = k :=
    ae_integer_of_mem_torusPolyhedralDensities w.property
  let f := densityParityFilling w.val hwInt
  have hfFinite : torusAreaDensityPerimeter f.val ≠ ∞ := by
    let p := torusPolyhedralParityDensity w
    let U := torusPolyhedralBoundary basis p
    apply (torusAreaDensityPerimeter_ne_top_iff f.val).mpr
    refine ⟨U.val, inferInstance, fun ω => ?_⟩
    exact torusPolyhedralBoundary_apply p ω
  have hwInv (g : G) : A.transportDensity g 1 w.val = w.val :=
    congrArg Subtype.val
      (A.pushUnsignedPolyhedralFilling_orbitUnsignedPolyhedralFilling g v)
  have hfTransport (g : G) : A.transportDensity g 1 f.val = f.val := by
    change A.transportDensity g 1 (densityParity w.val) = densityParity w.val
    rw [A.transportDensity_one_densityParity, hwInv]
  have hfInv (g : G) : ∀ᵐ x ∂latticeArea basis,
      f.val (A.smulHomeomorph g⁻¹ x) = f.val x := by
    have h := A.ae_transportDensity g 1 f.val
    filter_upwards [h] with x hx
    rw [hfTransport] at hx
    simpa only [one_mul] using hx.symm
  let z : {F : IndicatorFilling (latticeArea basis) //
      ∀ g : G, ∀ᵐ x ∂latticeArea basis,
        F.val (A.smulHomeomorph g⁻¹ x) = F.val x} := ⟨f, hfInv⟩
  let q : IndicatorFilling (torusOrbitArea G basis) :=
    A.quotientFillingHomeomorphInvariant.symm z
  have hLift : liftTorusOrbitFilling q = f :=
    congrArg Subtype.val (A.quotientFillingHomeomorphInvariant.apply_symm_apply z)
  let u : A.QuotientFinitePerimeterFilling := ⟨q, by
    change torusAreaDensityPerimeter (liftTorusOrbitFilling q).val ≠ ∞
    rw [hLift]
    exact hfFinite⟩
  refine ⟨u, ?_, ?_⟩
  · let x : A.completedRelativePolyhedralBoundaries :=
      ⟨(A.relativePolyhedralBoundaryTwo (A.projectRelativePolyhedralTwo v) :
          Completion A.RelativePolyhedralOneChains),
        subset_closure (mem_range_self (A.projectRelativePolyhedralTwo v))⟩
    have hParity : torusPolyhedralParity w =
        IndicatorFilling.project (latticeArea basis) f := rfl
    have hAmbient : A.quotientAmbientBoundary
          (IndicatorFilling.project (torusOrbitArea G basis) q) =
        A.relativePolyhedralTransferOneCompletion x.val := by
      change torusIndicatorBoundaryInAmbientCompletion basis
          (liftTorusOrbitFillingClass
            (IndicatorFilling.project (torusOrbitArea G basis) q)) = _
      rw [liftTorusOrbitFillingClass_project, hLift, ← hParity,
        ← torusParityOfPolyhedralBoundary_boundaryModTwo,
        torusIndicatorBoundaryInAmbientCompletion_polyhedral]
      change (torusPolyhedralBoundaryInclusion basis
          (torusPolyhedralBoundaryModTwo basis w) : TorusAmbientFlatChains basis) = _
      rw [torusPolyhedralBoundaryInclusion_boundaryModTwo,
        A.relativePolyhedralTransferOneCompletion_coe,
        A.relativePolyhedralTransferOne_boundaryTwo_project,
        ← A.modTwoBoundary_orbitUnsignedPolyhedralFilling]
    have hClass : A.quotientRelativeFillingProjection hEffective q = x := by
      apply (A.isClosedEmbedding_relativePolyhedralBoundaryTransfer hEffective).injective
      change A.relativePolyhedralTransferOneCompletion (A.quotientRelativeFillingProjection hEffective q).val = _
      rw [A.transfer_quotientRelativeFillingProjection hEffective]
      exact hAmbient
    exact congrArg Subtype.val hClass
  · have hNormLift : ‖f.val‖ = (Fintype.card G : ℝ) * ‖q.val‖ := by
      have h := A.norm_lift_finitePerimeterFilling u
      change ‖(liftTorusOrbitFilling q).val‖ = (Fintype.card G : ℝ) * ‖q.val‖ at h
      rwa [hLift] at h
    have hScaled : (Fintype.card G : ℝ) * ‖q.val‖ ≤
        (Fintype.card G : ℝ) * ‖v.val‖ := by
      rw [← hNormLift]
      exact (norm_densityParity_le w.val).trans
        (A.norm_orbitUnsignedPolyhedralFilling_le v)
    exact (mul_le_mul_iff_of_pos_left (Nat.cast_pos.mpr (Fintype.card_pos (α := G)) : (0 : ℝ) < Fintype.card G)).mp hScaled

end MinMax.FlatTorus.AffineTorusAction
