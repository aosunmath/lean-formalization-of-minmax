import MinMax.FlatTorus.QuotientRelativeBoundaryIsometry
import MinMax.FlatTorus.QuotientRegularArcMass
import MinMax.FlatTorus.QuotientRelativeMassRelaxation
import MinMax.FlatTorus.TorusAmbientWindingSeparation

/-! # Relaxed mass of completed relative polyhedral boundaries -/

namespace MinMax.FlatTorus.AffineTorusAction

open MeasureTheory Metric Set Topology UniformSpace
open scoped ENNReal

variable {G : Type*} [Group G] [Fintype G] {basis : LatticeBasis} (A : AffineTorusAction G basis)

attribute [local instance] torusAmbientPolyhedralFlatGroup

theorem HasRelativePolyhedralMassBound.transfer {x : Completion A.RelativePolyhedralOneChains} {B : ℝ}
    (hMass : A.HasRelativePolyhedralMassBound x B) :
    HasTorusAmbientMassBound (A.relativePolyhedralTransferOneCompletion x) ((Fintype.card G : ℝ) * B) := by
  let T := A.relativePolyhedralTransferOneCompletion
  let N : ℝ := Fintype.card G
  have hN : 0 < N := Nat.cast_pos.mpr Fintype.card_pos
  have hT : ‖T‖ ≤ N := by
    rw [show ‖T‖ = ‖A.relativePolyhedralTransferOne.mkNormedAddGroupHom (Fintype.card G)
        A.norm_relativePolyhedralTransferOne_le‖ from NormedAddGroupHom.norm_completion _]
    exact NormedAddGroupHom.mkNormedAddGroupHom_norm_le _ hN.le A.norm_relativePolyhedralTransferOne_le
  intro ε hε
  obtain ⟨U, hDist, hU⟩ := hMass (ε / N) (div_pos hε hN)
  let y : Completion A.RelativePolyhedralOneChains := A.projectRelativePolyhedralOne (torusPolyhedralOneChainModTwo basis U)
  have hTransfer : (torusPolyhedralOneChainModTwo basis (A.orbitPolyhedralLift U) : TorusAmbientFlatChains basis) =
      T y := by
    simp only [T, y, A.relativePolyhedralTransferOneCompletion_coe, A.relativePolyhedralTransferOne_project,
      A.orbitPolyhedralTransfer_mk]
  refine ⟨A.orbitPolyhedralLift U, ?_, ?_⟩
  · rw [hTransfer]
    have h := (T.lipschitz.dist_le_mul y x).trans
      (mul_le_mul_of_nonneg_right hT dist_nonneg)
    exact h.trans_lt ((mul_lt_mul_of_pos_left hDist hN).trans_eq (mul_div_cancel₀ _ hN.ne'))
  · exact (A.mass_orbitPolyhedralLift_le U).trans_lt
      ((mul_lt_mul_of_pos_left hU hN).trans_eq (by rw [mul_add, mul_div_cancel₀ _ hN.ne']))

/-- The relaxed mass of a completed relative boundary is the perimeter of
its lifted indicator divided by the covering degree. -/
theorem hasRelativePolyhedralMassBound_iff_liftedPerimeter_le
    (hEffective : ∀ g : G, A.linear g = 1 → A.translation g = 0 → g = 1)
    (x : A.completedRelativePolyhedralBoundaries) (f : IndicatorFilling (latticeArea basis))
    (hInv : ∀ g : G, A.transportIndicatorFilling g f = f)
    (hTransfer : A.relativePolyhedralTransferOneCompletion x.val =
      torusIndicatorBoundaryInAmbientCompletion basis (IndicatorFilling.project (latticeArea basis) f))
    {B : ℝ} (hB : 0 ≤ B) :
    A.HasRelativePolyhedralMassBound x.val B ↔
      torusAreaDensityPerimeter f.val ≤ ENNReal.ofReal ((Fintype.card G : ℝ) * B) := by
  let _ := torusIndicatorFlatMetric (basis := basis)
  let T := A.relativePolyhedralTransferOneCompletion
  let N : ℝ := Fintype.card G
  have hN : 0 < N := Nat.cast_pos.mpr Fintype.card_pos
  let a := IndicatorFilling.project (latticeArea basis) f
  have hPer := hasTorusAmbientMassBound_iff_indicatorPerimeter_le a (mul_nonneg hN.le hB)
  constructor
  · intro h
    have hMass := h.transfer A
    rw [hTransfer] at hMass
    simpa only [a, torusIndicatorClassPerimeter_project] using hPer.mp hMass
  · intro h ε hε
    obtain ⟨v, hv, hInvV, hd, hPerV⟩ :=
      A.exists_invariantPolyhedralIndicator_approximation f hInv (show 0 < N * ε from mul_pos hN hε)
    let u : torusPolyhedralDensities basis := ⟨v.val, hv⟩
    have hInvU (g : G) : A.transportDensity g 1 u.val = u.val := congrArg Subtype.val (hInvV g)
    obtain ⟨w, hW, _⟩ := A.exists_relativePolyhedralFilling_transfer_boundary_of_invariant hEffective u hInvU
    let y := A.relativePolyhedralBoundaryTwo (A.projectRelativePolyhedralTwo w)
    obtain ⟨U, hU, hUMass⟩ := A.exists_relativePolyhedralLift_variation_mul_card hEffective y
    refine ⟨U, ?_, ?_⟩
    · rw [hU]
      have hy : (y : Completion A.RelativePolyhedralOneChains) ∈ A.completedRelativePolyhedralBoundaries :=
        subset_closure (mem_range_self (A.projectRelativePolyhedralTwo w))
      have hyT : T (y : Completion A.RelativePolyhedralOneChains) = torusIndicatorBoundaryInAmbientCompletion basis
          (IndicatorFilling.project (latticeArea basis) v) := by
        rw [show T (y : Completion A.RelativePolyhedralOneChains) =
          (torusPolyhedralOneChainModTwo basis (torusPolyhedralBoundary basis u) : TorusAmbientFlatChains basis) by
            rw [A.relativePolyhedralTransferOneCompletion_coe]; exact congrArg _ hW]
        have hParity : torusPolyhedralParity u = IndicatorFilling.project (latticeArea basis) v := by
          unfold torusPolyhedralParity
          congr 1
          exact Subtype.ext (densityParity_eq_of_indicator v)
        rw [← hParity, ← torusParityOfPolyhedralBoundary_boundaryModTwo,
          torusIndicatorBoundaryInAmbientCompletion_polyhedral]
        exact congrArg _ (torusPolyhedralBoundaryInclusion_boundaryModTwo u).symm
      refine lt_of_mul_lt_mul_left ?_ hN.le
      rw [← A.dist_relativePolyhedralTransferOneCompletion_eq_card_mul hEffective hy x.property,
        hyT, hTransfer, isometry_torusIndicatorBoundaryInAmbientCompletion.dist_eq]
      change torusIndicatorFlatDist (IndicatorFilling.project _ v) (IndicatorFilling.project _ f) < _
      rw [torusIndicatorFlatDist_project]
      refine ((torusFillingFlatCost_comparison v f).1.trans ?_).trans_lt hd
      exact (min_le_left _ _).trans_eq (norm_sub_rev _ _)
    · rw [show A.relativePolyhedralTransferOne y = torusPolyhedralOneChainModTwo basis (torusPolyhedralBoundary basis u)
        from hW] at hUMass
      have hLeast := torusPolyhedralModTwoVariation_le _ (torusPolyhedralBoundary basis u) rfl
      have hBound : (Fintype.card G : ℝ≥0∞) * U.val.variation univ ≤ ENNReal.ofReal (N * B) := by
        rw [← hUMass]
        refine (hLeast univ).trans ?_
        rw [← torusAreaDensityPerimeter_eq_variation_univ u.val
          (torusPolyhedralBoundary basis u).val (torusPolyhedralBoundary_apply u)]
        exact hPerV.trans h
      have hReal := ENNReal.toReal_mono ENNReal.ofReal_ne_top hBound
      rw [ENNReal.toReal_mul, ENNReal.toReal_natCast, ENNReal.toReal_ofReal (mul_nonneg hN.le hB)] at hReal
      exact (le_of_mul_le_mul_left hReal hN).trans_lt (lt_add_of_pos_right _ hε)

end MinMax.FlatTorus.AffineTorusAction
