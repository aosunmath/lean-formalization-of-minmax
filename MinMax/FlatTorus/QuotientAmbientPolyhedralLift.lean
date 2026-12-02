import MinMax.FlatTorus.AffineAmbientPolyhedralFlatAction
import MinMax.FlatTorus.QuotientPolyhedralApproximation

/-! # Quotient filling boundaries in the ambient torus flat completion -/

namespace MinMax.FlatTorus.AffineTorusAction

open Filter MeasureTheory Set Topology UniformSpace
open scoped ENNReal NNReal

variable {G : Type*} [Group G] {basis : LatticeBasis} (A : AffineTorusAction G basis)

/-- Lift quotient fillings and take their ambient torus flat boundaries. -/
noncomputable def quotientAmbientBoundary [Finite G] :
    letI := A.torusMulAction
    IndicatorFilling.ComplementQuotient (torusOrbitArea G basis) → TorusAmbientFlatChains basis :=
  letI := A.torusMulAction
  torusIndicatorBoundaryInAmbientCompletion basis ∘ liftTorusOrbitFillingClass

theorem dist_quotientAmbientBoundary [Finite G] :
    letI := A.torusMulAction
    letI := torusAmbientPolyhedralFlatGroup basis
    ∀ q r : IndicatorFilling.ComplementQuotient (torusOrbitArea G basis),
      dist (A.quotientAmbientBoundary q) (A.quotientAmbientBoundary r) =
        (Nat.card G : ℝ) * quotientLiftedIndicatorFlatDist q r := by
  let _ := A.torusMulAction
  let _ := torusAmbientPolyhedralFlatGroup basis
  let _ := torusIndicatorFlatMetric (basis := basis)
  intro q r
  let L := liftTorusOrbitFillingClass (G := G) (basis := basis)
  let J := torusIndicatorBoundaryInAmbientCompletion basis
  change dist (J (L q)) (J (L r)) = (Nat.card G : ℝ) * (torusIndicatorFlatDist (L q) (L r) / (Nat.card G : ℝ))
  rw [isometry_torusIndicatorBoundaryInAmbientCompletion.dist_eq]
  change torusIndicatorFlatDist (L q) (L r) = (Nat.card G : ℝ) * (torusIndicatorFlatDist (L q) (L r) / (Nat.card G : ℝ))
  have hN : 0 < (Nat.card G : ℝ) := Nat.cast_pos.mpr (Nat.card_pos (α := G))
  rw [mul_div_cancel₀ _ hN.ne']

/-- The quotient lift embeds as a closed subset of the ambient torus flat group. -/
theorem isClosedEmbedding_quotientAmbientBoundary [Finite G] :
    letI := A.torusMulAction
    letI := torusAmbientPolyhedralFlatGroup basis
    letI := quotientLiftedIndicatorFlatMetric (G := G) (basis := basis)
    IsClosedEmbedding A.quotientAmbientBoundary := by
  let _ := A.torusMulAction
  let _ := torusAmbientPolyhedralFlatGroup basis
  let _ := quotientLiftedIndicatorFlatMetric (G := G) (basis := basis)
  let _ := completeSpace_quotientLiftedIndicatorFlatMetric (G := G) (basis := basis)
  let F := A.quotientAmbientBoundary
  let N : ℝ≥0 := Nat.card G
  have hN : 0 < (N : ℝ) := Nat.cast_pos.mpr (Nat.card_pos (α := G))
  have hD (q r : IndicatorFilling.ComplementQuotient (torusOrbitArea G basis)) :
      dist (F q) (F r) = (N : ℝ) * dist q r := A.dist_quotientAmbientBoundary q r
  have hLip : LipschitzWith N F := LipschitzWith.of_dist_le_mul fun q r => (hD q r).le
  have hAnti : AntilipschitzWith N⁻¹ F := by
    apply AntilipschitzWith.of_le_mul_dist
    intro q r
    rw [hD, NNReal.coe_inv, ← mul_assoc, inv_mul_cancel₀ hN.ne', one_mul]
  exact hAnti.isClosedEmbedding hLip.uniformContinuous

private theorem pushPolyhedralOneChainModTwo_invariantFilling_boundary (g : G) (u : torusPolyhedralDensities basis)
    (hu : A.transportDensity g 1 u.val = u.val) :
    A.pushPolyhedralOneChainModTwo g (torusPolyhedralOneChainModTwo basis (torusPolyhedralBoundary basis u)) =
      torusPolyhedralOneChainModTwo basis (torusPolyhedralBoundary basis u) := by
  let X := torusPolyhedralBoundary basis u
  have hU : A.pushPolyhedralFilling g u = u ∨ A.pushPolyhedralFilling g u = -u := by
    rcases det_isometry_eq_one_or_neg_one (A.linear g) with h | h
    · left
      apply Subtype.ext
      change A.transportDensity g (LinearMap.det (A.linear g).toLinearMap) u.val = u.val
      rwa [h]
    · right
      apply Subtype.ext
      change A.transportDensity g (LinearMap.det (A.linear g).toLinearMap) u.val = -u.val
      rw [h, show A.transportDensity g (-1) u.val = -A.transportDensity g 1 u.val by simp [transportDensity], hu]
  rw [A.pushPolyhedralOneChainModTwo_mk, A.pushPolyhedralOneChain_boundary]
  rcases hU with h | h
  · rw [h]
  · rw [h, map_neg]
    exact (torusPolyhedralOneChainModTwo_eq_iff _ _).mpr ⟨-X, by change -X - X = -X + -X; abel⟩

/-- Each lifted quotient boundary is fixed by every affine symmetry in
the ambient torus mod-two flat completion. -/
theorem pushAmbientFlatChain_quotientAmbientBoundary [Fintype G] (g : G) :
    letI := A.torusMulAction
    letI := torusAmbientPolyhedralFlatGroup basis
    ∀ q : IndicatorFilling.ComplementQuotient (torusOrbitArea G basis),
      A.pushAmbientFlatChain g (A.quotientAmbientBoundary q) = A.quotientAmbientBoundary q := by
  let _ := A.torusMulAction
  let _ := torusAmbientPolyhedralFlatGroup basis
  let _ := quotientLiftedIndicatorFlatMetric (G := G) (basis := basis)
  let F := A.quotientAmbientBoundary
  let U := A.pushAmbientFlatChain g
  have hClosure : closure A.quotientPolyhedralClasses = univ := by
    simpa only [le_top, and_true, ofPred_mem_eq, ofPred_true] using
      A.closure_quotientPolyhedralClasses_liftedPerimeter_le ∞
  have hCont : Continuous F := A.isClosedEmbedding_quotientAmbientBoundary.continuous
  have hClosed : IsClosed {q | U (F q) = F q} := isClosed_eq (U.continuous.comp hCont) hCont
  have hSub : A.quotientPolyhedralClasses ⊆ {q | U (F q) = F q} := by
    rintro _ ⟨f, hf, rfl⟩
    let L := liftTorusOrbitFilling f
    let u : torusPolyhedralDensities basis := ⟨L.val, hf⟩
    have hInv : A.transportDensity g 1 u.val = u.val := by
      apply Lp.ext
      filter_upwards [A.ae_transportDensity g 1 u.val, A.ae_affineInvariant_liftTorusOrbitFilling g f] with x h h'
      rw [h, one_mul]
      exact h'
    have hPar : torusPolyhedralParity u = IndicatorFilling.project (latticeArea basis) L := by
      unfold torusPolyhedralParity
      congr 1
      exact Subtype.ext (densityParity_eq_of_indicator L)
    have hF : F (IndicatorFilling.project (torusOrbitArea G basis) f) =
        torusPolyhedralBoundaryInAmbientCompletion basis (torusPolyhedralBoundaryModTwo basis u) := by
      change torusIndicatorBoundaryInAmbientCompletion basis
        (liftTorusOrbitFillingClass (IndicatorFilling.project (torusOrbitArea G basis) f)) = _
      rw [liftTorusOrbitFillingClass_project, ← hPar, ← torusParityOfPolyhedralBoundary_boundaryModTwo u,
        torusIndicatorBoundaryInAmbientCompletion_polyhedral]
    change U (F (IndicatorFilling.project (torusOrbitArea G basis) f)) =
      F (IndicatorFilling.project (torusOrbitArea G basis) f)
    rw [hF]
    change A.pushAmbientFlatChain g
      (torusPolyhedralBoundaryInclusion basis (torusPolyhedralBoundaryModTwo basis u) : TorusAmbientFlatChains basis) = _
    rw [A.pushAmbientFlatChain_coe]
    change ((_ : TorusPolyhedralOneChainsModTwo basis) : TorusAmbientFlatChains basis) =
      (torusPolyhedralBoundaryInclusion basis (torusPolyhedralBoundaryModTwo basis u) : TorusAmbientFlatChains basis)
    rw [torusPolyhedralBoundaryInclusion_boundaryModTwo, A.pushPolyhedralOneChainModTwo_invariantFilling_boundary g u hInv]
  intro q
  have h := closure_minimal hSub hClosed
  rw [hClosure] at h
  exact h (mem_univ q)

end MinMax.FlatTorus.AffineTorusAction
