import MinMax.FlatTorus.QuotientCountableArcTransfer
import MinMax.FlatTorus.QuotientRelativeMassRelaxation

/-! # Countable regular arcs in the relative flat completion -/

namespace MinMax.FlatTorus.AffineTorusAction

open Function MeasureTheory Metric Set Topology UniformSpace unitInterval
open scoped ENNReal NNReal

variable {G : Type*} [Group G] [Fintype G] {basis : LatticeBasis} (A : AffineTorusAction G basis)

/-- Regular torus lifts of the same arc have the same relative flat class. -/
theorem HasTorusQuotientArcLift.project_eq : letI := A.torusMulAction
    ∀ {γ : C(I, TorusOrbit G basis)} {x y : TorusAmbientFlatChains basis},
      (∀ t ∈ Ioo (0 : I) 1, γ t ∈ A.regularOrbitLocus) →
      A.HasTorusQuotientArcLift γ x → A.HasTorusQuotientArcLift γ y →
      A.projectRelativePolyhedralOneCompletion x = A.projectRelativePolyhedralOneCompletion y := by
  let _ := A.torusMulAction
  rintro γ x y hReg ⟨a, b, Γ, u, hu, _, hΓArc, _, hΓ, rfl⟩
    ⟨c, d, H, v, hv, _, hHArc, hHLip, hH, rfl⟩
  exact A.projectRelativeArc_eq_of_regularOrbitArcLifts Γ H u v hu hv hHLip hΓArc hHArc
    (fun t => (hΓ t).trans (hH t).symm) (fun t ht => (hH t).symm ▸ hReg t ht)

/-- The regular pieces of a simple Lipschitz quotient arc sum in the relative
flat completion, with flat norm and relaxed mass bounded by their Hausdorff length.
Transferring this sum gives the sum of the ambient orbit transfers. -/
theorem exists_summable_relativeRegularPieces : letI := A.torusMulAction
    letI := A.orbitMetric
    letI := torusAmbientPolyhedralFlatGroup basis
    ∀ (γ : C(I, TorusOrbit G basis)) {K : ℝ≥0},
      LipschitzWith K γ → InjOn γ (Ioo (0 : I) 1) →
      let f : C(ℝ, TorusOrbit G basis) := ⟨γ ∘ projIcc 0 1 zero_le_one, γ.continuous.comp continuous_projIcc⟩
      let U := Ioo (0 : ℝ) 1 ∩ f ⁻¹' A.regularOrbitLocus
      ∃ (J : Set (ℝ × ℝ)) (X : J → TorusAmbientFlatChains basis),
        J.Countable ∧ (∀ p ∈ J, 0 ≤ p.1 ∧ p.1 < p.2 ∧ p.2 ≤ 1) ∧
        J.PairwiseDisjoint (fun p => Ioo p.1 p.2) ∧
        U = (⋃ p ∈ J, Ioo p.1 p.2) ∧
        (∀ p ∈ J, p.1 ∉ U ∧ p.2 ∉ U) ∧
        (∀ p : J, A.HasTorusQuotientArcLift (A.affineRescaleArc f p.val.1 p.val.2) (X p)) ∧
        let R (p : J) := A.projectRelativePolyhedralOneCompletion (X p)
        Summable (fun p => ‖R p‖) ∧ Summable R ∧
        ‖∑' p, R p‖ ≤ (μH[1] (f '' U)).toReal ∧
        A.HasRelativePolyhedralMassBound (∑' p, R p) (μH[1] (f '' U)).toReal ∧
        A.relativePolyhedralTransferOneCompletion (∑' p, R p) = ∑' p, A.orbitAmbientTransfer (X p) := by
  let _ := A.torusMulAction
  let _ := A.orbitMetric
  let _ := torusAmbientPolyhedralFlatGroup basis
  intro γ K hLip hInj f U
  obtain ⟨J, X, hCount, hBounds, hDis, hCover, hEnds, hLift, hMass, hSumLength, hLength⟩ :=
    A.exists_regularPieceLifts γ hLip hInj
  let R (p : J) := A.projectRelativePolyhedralOneCompletion (X p)
  let Length (p : J) := (μH[1] (f '' Icc p.val.1 p.val.2)).toReal
  have hNorm (p : J) : ‖R p‖ ≤ Length p :=
    (A.norm_projectRelativePolyhedralOneCompletion_le (X p)).trans
      (norm_le_of_hasTorusAmbientMassBound (X p) (hMass p))
  have hAbs : Summable (fun p => ‖R p‖) :=
    hSumLength.of_nonneg_of_le (fun _ => norm_nonneg _) hNorm
  have hSum : Summable R := hAbs.of_norm
  refine ⟨J, X, hCount, hBounds, hDis, hCover, hEnds, hLift, hAbs, hSum, ?_, ?_, ?_⟩
  · exact (norm_tsum_le_tsum_norm hAbs).trans ((hAbs.tsum_le_tsum hNorm hSumLength).trans_eq hLength)
  · obtain ⟨_, hSumX, hTotal⟩ :=
      hasTorusAmbientMassBound_tsum X Length hMass (fun _ => ENNReal.toReal_nonneg) hSumLength
    have hRel := A.hasRelativePolyhedralMassBound_project hTotal
    have hProj := (hSumX.hasSum.map _ A.projectRelativePolyhedralOneCompletion.continuous).tsum_eq
    change (∑' p, R p) = A.projectRelativePolyhedralOneCompletion (∑' p, X p) at hProj
    rw [hProj, ← hLength]
    exact hRel
  · have hTransfer := (hSum.hasSum.map _ A.relativePolyhedralTransferOneCompletion.continuous).tsum_eq
    rw [← hTransfer]
    exact tsum_congr (fun p => A.relativePolyhedralTransferOneCompletion_project (X p))

/-- The relative sum is independent of the chosen maximal-interval
decomposition and of the torus lift chosen for each regular piece. -/
theorem tsum_projectRelativeRegularPieces_eq : letI := A.torusMulAction
    ∀ (f : C(ℝ, TorusOrbit G basis)) (U : Set ℝ),
      (∀ t ∈ U, f t ∈ A.regularOrbitLocus) →
      ∀ (J L : Set (ℝ × ℝ)) (X : J → TorusAmbientFlatChains basis) (Y : L → TorusAmbientFlatChains basis),
        U = (⋃ p ∈ J, Ioo p.1 p.2) → U = (⋃ p ∈ L, Ioo p.1 p.2) →
        (∀ p ∈ J, p.1 < p.2) → (∀ p ∈ L, p.1 < p.2) →
        (∀ p ∈ J, p.1 ∉ U ∧ p.2 ∉ U) → (∀ p ∈ L, p.1 ∉ U ∧ p.2 ∉ U) →
        (∀ p : J, A.HasTorusQuotientArcLift (A.affineRescaleArc f p.val.1 p.val.2) (X p)) →
        (∀ p : L, A.HasTorusQuotientArcLift (A.affineRescaleArc f p.val.1 p.val.2) (Y p)) →
        (∑' p, A.projectRelativePolyhedralOneCompletion (X p)) =
          ∑' p, A.projectRelativePolyhedralOneCompletion (Y p) := by
  let _ := A.torusMulAction
  intro f U hReg J L X Y hJ hL hneJ hneL hEndJ hEndL hX hY
  have hEq : J = L := eq_of_maximal_openInterval_covers hJ hL hneJ hneL hEndJ hEndL
  subst L
  apply tsum_congr
  intro p
  refine HasTorusQuotientArcLift.project_eq A
    (A.affineRescaleArc_regular_of_Ioo_subset f (hneJ p.val p.property) ?_) (hX p) (hY p)
  intro t ht
  apply hReg
  rw [hJ]
  exact mem_iUnion₂.mpr ⟨p.val, p.property, ht⟩

end MinMax.FlatTorus.AffineTorusAction
