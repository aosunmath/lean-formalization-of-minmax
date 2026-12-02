import MinMax.FlatTorus.QuotientPolyhedralFundamentalTransfer
import MinMax.FlatTorus.QuotientRelativeTransferInjective

/-! # Exact degree scaling of the polyhedral relative boundary flat norm -/

namespace MinMax.FlatTorus.AffineTorusAction

open MeasureTheory Set
open scoped ENNReal

variable {G : Type*} [Group G] [Fintype G] {basis : LatticeBasis} (A : AffineTorusAction G basis)

attribute [local instance] torusAmbientPolyhedralFlatGroup

/-- An invariant torus filling has a relative filling preimage for its
mod-two boundary, with area at most the original area divided by the degree. -/
theorem exists_relativePolyhedralFilling_transfer_boundary_of_invariant
    (hEffective : ∀ g : G, A.linear g = 1 → A.translation g = 0 → g = 1)
    (u : torusPolyhedralDensities basis) (hu : ∀ g : G, A.transportDensity g 1 u.val = u.val) :
    ∃ v : torusPolyhedralDensities basis,
      A.relativePolyhedralTransferOne (A.relativePolyhedralBoundaryTwo (A.projectRelativePolyhedralTwo v)) =
        torusPolyhedralOneChainModTwo basis (torusPolyhedralBoundary basis u) ∧
      (Fintype.card G : ℝ) * ‖v.val‖ ≤ ‖u.val‖ := by
  let f := densityParityFilling u.val (ae_integer_of_mem_torusPolyhedralDensities u.property)
  let c : torusPolyhedralDensities basis := ⟨f.val, densityParity_mem_torusPolyhedralDensities u⟩
  have hInv (g : G) : A.transportDensity g 1 c.val = c.val := by
    change A.transportDensity g 1 (densityParity u.val) = densityParity u.val
    rw [A.transportDensity_one_densityParity, hu g]
  obtain ⟨v, hV, hSum⟩ := A.exists_unsignedOrbitPolyhedralFilling_eq_indicator hEffective c f.property hInv
  have hParity : torusPolyhedralParity c = torusPolyhedralParity u := by
    change torusPolyhedralParity c = IndicatorFilling.project (latticeArea basis) f
    unfold torusPolyhedralParity
    congr 1
    exact Subtype.ext (densityParity_eq_of_indicator f)
  have hB := (torusPolyhedralBoundaryModTwo_eq_iff c u).mpr hParity
  have hNonneg : ∀ᵐ q ∂latticeArea basis, 0 ≤ v.val q :=
    hV.mono fun _ h => h.elim (fun h => h ▸ le_rfl) (fun h => h ▸ zero_le_one)
  refine ⟨v, ?_, ?_⟩
  · rw [A.relativePolyhedralTransferOne_boundaryTwo_project, ← A.modTwoBoundary_orbitUnsignedPolyhedralFilling, hSum]
    simpa only [torusPolyhedralBoundaryInclusion_boundaryModTwo] using
      congrArg (torusPolyhedralBoundaryInclusion basis) hB
  · rw [← A.norm_orbitUnsignedPolyhedralFilling_eq_card_mul v hNonneg, hSum]
    exact norm_densityParity_le u.val

/-- Transfer multiplies the relative polyhedral boundary flat norm by
exactly the group order. -/
theorem norm_relativePolyhedralTransferOne_boundaryTwo_eq_card_mul
    (hEffective : ∀ g : G, A.linear g = 1 → A.translation g = 0 → g = 1)
    (v : A.RelativePolyhedralTwoChains) :
    ‖A.relativePolyhedralTransferOne (A.relativePolyhedralBoundaryTwo v)‖ =
      (Fintype.card G : ℝ) * ‖A.relativePolyhedralBoundaryTwo v‖ := by
  let _ := torusOrientedPolyhedralFlatMetric basis
  let x := A.relativePolyhedralBoundaryTwo v
  let T := A.relativePolyhedralTransferOne
  change ‖T x‖ = (Fintype.card G : ℝ) * ‖x‖
  refine le_antisymm (A.norm_relativePolyhedralTransferOne_le x) ?_
  obtain ⟨w, rfl⟩ := QuotientAddGroup.mk_surjective v
  let a := A.orbitUnsignedPolyhedralFilling w
  have hA (g : G) : A.transportDensity g 1 a.val = a.val :=
    congrArg Subtype.val (A.pushUnsignedPolyhedralFilling_orbitUnsignedPolyhedralFilling g w)
  have hZero (g : G) : A.transportDensity g 1 (0 : torusPolyhedralDensities basis).val = 0 := by
    simp [transportDensity]
  have hX : T x = torusPolyhedralOneChainModTwo basis (torusPolyhedralBoundary basis a) := by
    change A.relativePolyhedralTransferOne (A.relativePolyhedralBoundaryTwo (A.projectRelativePolyhedralTwo w)) = _
    rw [A.relativePolyhedralTransferOne_boundaryTwo_project, A.modTwoBoundary_orbitUnsignedPolyhedralFilling]
  have hNorm : ‖T x‖ = sInf (A.invariantPolyhedralFlatCosts a 0) := by
    rw [A.invariantPolyhedralFlatCost_eq_flatDist a 0 hA hZero, hX]
    let B := torusPolyhedralBoundaryModTwo basis
    let I := torusPolyhedralBoundaryInclusion basis
    calc
      _ = dist (I (B a)) (I (B 0)) := by
        simp only [I, B, torusPolyhedralBoundaryInclusion_boundaryModTwo, map_zero, dist_zero_right]
      _ = dist (B a) (B 0) := isometry_torusPolyhedralBoundaryInclusion.dist_eq _ _
      _ = _ := by
        change torusIndicatorFlatDist (torusParityOfPolyhedralBoundary (B a))
          (torusParityOfPolyhedralBoundary (B 0)) = _
        rw [torusParityOfPolyhedralBoundary_boundaryModTwo, torusParityOfPolyhedralBoundary_boundaryModTwo]
  have hNonempty : (A.invariantPolyhedralFlatCosts a 0).Nonempty := by
    refine ⟨_, 0, a, hZero, hA, ?_, rfl⟩
    rw [zero_add, sub_zero]
  rw [hNorm]
  refine le_csInf hNonempty ?_
  rintro r ⟨e, b, he, hb, hB, rfl⟩
  obtain ⟨u, hU, _⟩ := A.exists_relativePolyhedralFilling_transfer_boundary_of_invariant hEffective e he
  obtain ⟨f, hF, hArea⟩ := A.exists_relativePolyhedralFilling_transfer_boundary_of_invariant hEffective b hb
  let y := A.relativePolyhedralBoundaryTwo (A.projectRelativePolyhedralTwo u)
  let z := A.relativePolyhedralBoundaryTwo (A.projectRelativePolyhedralTwo f)
  have hY : T y = torusPolyhedralOneChainModTwo basis (torusPolyhedralBoundary basis e) := hU
  have hZ : T z = torusPolyhedralOneChainModTwo basis (torusPolyhedralBoundary basis b) := hF
  have hReconstruct : x = y + z := by
    apply A.relativePolyhedralTransferOne_injective hEffective
    rw [map_add, hX, hY, hZ]
    have h := congrArg (torusPolyhedralBoundaryInclusion basis) hB.symm
    simpa only [torusPolyhedralBoundaryInclusion_boundaryModTwo, map_add, sub_zero] using h
  obtain ⟨U, hLift, hMass⟩ := A.exists_relativePolyhedralLift_variation_mul_card hEffective y
  have hMassReal : (torusPolyhedralModTwoVariation (T y)).real univ =
      (Fintype.card G : ℝ) * U.val.variation.real univ := by
    simpa only [Measure.real_def, ENNReal.toReal_mul, ENNReal.toReal_natCast] using
      congrArg ENNReal.toReal hMass
  have hBound := torusPolyhedralModTwoVariation_le (T y) (torusPolyhedralBoundary basis e) hY.symm
  have hMassLe : (Fintype.card G : ℝ) * U.val.variation.real univ ≤
      (torusPolyhedralBoundary basis e).val.variation.real univ := by
    rw [← hMassReal]
    exact ENNReal.toReal_mono (measure_ne_top _ _) (Measure.le_iff.mp hBound univ MeasurableSet.univ)
  have hCost : ‖x‖ ≤ U.val.variation.real univ + ‖f.val‖ :=
    A.norm_relativePolyhedralOne_le_flatCost x ⟨U, f, by rw [hLift]; exact hReconstruct, rfl⟩
  calc
    _ ≤ (Fintype.card G : ℝ) * (U.val.variation.real univ + ‖f.val‖) :=
      mul_le_mul_of_nonneg_left hCost (Nat.cast_nonneg _)
    _ ≤ _ := by rw [mul_add]; exact add_le_add hMassLe hArea

end MinMax.FlatTorus.AffineTorusAction
