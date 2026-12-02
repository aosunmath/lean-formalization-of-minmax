import MinMax.FlatTorus.QuotientArcIntervalTransfer
import MinMax.FlatTorus.QuotientRegularArcDecomposition
import MinMax.FlatTorus.TorusAmbientMassAlgebra

/-! # Summing the regular pieces of a quotient arc -/

namespace MinMax.FlatTorus.AffineTorusAction

open Function MeasureTheory Metric Set Topology unitInterval
open scoped ENNReal NNReal

variable {G : Type*} [Group G] [Fintype G] {basis : LatticeBasis} (A : AffineTorusAction G basis)

/-- The regular pieces of a simple Lipschitz quotient arc admit torus lifts
with a summable bound on their masses given by their quotient lengths. -/
theorem exists_regularPieceLifts : letI := A.torusMulAction
    letI := A.orbitMetric
    letI := torusAmbientPolyhedralFlatGroup basis
    ∀ (γ : C(I, TorusOrbit G basis)) {K : ℝ≥0},
      LipschitzWith K γ → InjOn γ (Ioo (0 : I) 1) →
      let f : C(ℝ, TorusOrbit G basis) := ⟨γ ∘ projIcc 0 1 zero_le_one, γ.continuous.comp continuous_projIcc⟩
      let U := Ioo (0 : ℝ) 1 ∩ f ⁻¹' A.regularOrbitLocus
      ∃ (J : Set (ℝ × ℝ)) (Z : J → TorusAmbientFlatChains basis),
        J.Countable ∧ (∀ p ∈ J, 0 ≤ p.1 ∧ p.1 < p.2 ∧ p.2 ≤ 1) ∧
        J.PairwiseDisjoint (fun p => Ioo p.1 p.2) ∧
        U = (⋃ p ∈ J, Ioo p.1 p.2) ∧
        (∀ p ∈ J, p.1 ∉ U ∧ p.2 ∉ U) ∧
        let L (p : J) := (μH[1] (f '' Icc p.val.1 p.val.2)).toReal
        (∀ p : J, A.HasTorusQuotientArcLift (A.affineRescaleArc f p.val.1 p.val.2) (Z p)) ∧
        (∀ p, HasTorusAmbientMassBound (Z p) (L p)) ∧
        Summable L ∧ (∑' p, L p) = (μH[1] (f '' U)).toReal := by
  let _ := A.torusMulAction
  let _ := A.orbitMetric
  let _ := torusAmbientPolyhedralFlatGroup basis
  intro γ K hLip hInj f U
  obtain ⟨J, hCount, hBounds, hDis, hCover, hEnds, hLength⟩ :=
    A.exists_regularParameterIntervals_additive_length γ hInj
  change U = ⋃ p ∈ J, Ioo p.1 p.2 at hCover
  let _ : Countable J := hCount.to_subtype
  have hFLip : LipschitzWith K f := by
    change LipschitzWith K (γ ∘ projIcc 0 1 zero_le_one)
    simpa only [mul_one] using hLip.comp (LipschitzWith.projIcc (by norm_num : (0 : ℝ) ≤ 1))
  have hFInj : InjOn f (Ioo 0 1) := injOn_clamped_unitInterval hInj
  have hSub (p : J) : Ioo p.val.1 p.val.2 ⊆ U := by
    intro t ht
    rw [hCover]
    exact mem_iUnion₂.mpr ⟨p.val, p.property, ht⟩
  let Length (p : J) := (μH[1] : Measure (TorusOrbit G basis)) (f '' Icc p.val.1 p.val.2)
  have hPiece (p : J) : ∃ z : TorusAmbientFlatChains basis,
      A.HasTorusQuotientArcLift (A.affineRescaleArc f p.val.1 p.val.2) z ∧
      HasTorusAmbientMassBound z (Length p).toReal :=
    A.exists_torusLift_of_regularInterval f (hBounds p.val p.property).2.1 hFLip
      (hFInj.mono fun _ ht => (hSub p ht).1) (fun _ ht => (hSub p ht).2)
  choose Z hZ hZMass using hPiece
  have hBound : (μH[1] : Measure (TorusOrbit G basis)) (f '' U) < ∞ := by
    refine (measure_mono (image_mono (fun x hx => Ioo_subset_Icc_self hx.1))).trans_lt ?_
    refine (hausdorffMeasure_image_Icc_le_eVariationOn hFLip zero_le_one).trans_lt ?_
    exact (eVariationOn_Icc_le_of_lipschitz hFLip 0 1).trans_lt (by simp)
  have hLengthEq : (∑' p : J, Length p) = (μH[1] : Measure (TorusOrbit G basis)) (f '' U) := hLength.symm
  have hLengthNe : (∑' p : J, Length p) ≠ ∞ := hLengthEq.trans_ne hBound.ne
  exact ⟨J, Z, hCount, hBounds, hDis, hCover, hEnds, hZ, hZMass,
    ENNReal.summable_toReal hLengthNe,
    (ENNReal.tsum_toReal_eq (ENNReal.ne_top_of_tsum_ne_top hLengthNe)).symm.trans (congrArg _ hLengthEq)⟩

/-- A simple Lipschitz quotient arc has an absolutely convergent sum of
transfers of its regular pieces. Its relaxed ambient mass is bounded by
the regular trace length times the covering degree. -/
theorem exists_summable_regularPieceTransfer : letI := A.torusMulAction
    letI := A.orbitMetric
    letI := torusAmbientPolyhedralFlatGroup basis
    ∀ (γ : C(I, TorusOrbit G basis)) {K : ℝ≥0},
      LipschitzWith K γ → InjOn γ (Ioo (0 : I) 1) →
      let f : C(ℝ, TorusOrbit G basis) := ⟨γ ∘ projIcc 0 1 zero_le_one, γ.continuous.comp continuous_projIcc⟩
      let U := Ioo (0 : ℝ) 1 ∩ f ⁻¹' A.regularOrbitLocus
      ∃ (J : Set (ℝ × ℝ)) (Z : J → TorusAmbientFlatChains basis),
        J.Countable ∧ (∀ p ∈ J, 0 ≤ p.1 ∧ p.1 < p.2 ∧ p.2 ≤ 1) ∧
        J.PairwiseDisjoint (fun p => Ioo p.1 p.2) ∧
        U = (⋃ p ∈ J, Ioo p.1 p.2) ∧
        (∀ p ∈ J, p.1 ∉ U ∧ p.2 ∉ U) ∧
        (∀ p : J, A.HasAmbientQuotientArcTransfer (A.affineRescaleArc f p.val.1 p.val.2) (Z p)) ∧
        Summable (fun p => ‖Z p‖) ∧ Summable Z ∧
        HasTorusAmbientMassBound (∑' p, Z p) ((Fintype.card G : ℝ) * (μH[1] (f '' U)).toReal) := by
  let _ := A.torusMulAction
  let _ := A.orbitMetric
  let _ := torusAmbientPolyhedralFlatGroup basis
  intro γ K hLip hInj f U
  obtain ⟨J, X, hCount, hBounds, hDis, hCover, hEnds, hLift, hMass, hSumLength, hLength⟩ :=
    A.exists_regularPieceLifts γ hLip hInj
  let Z (p : J) := A.orbitAmbientTransfer (X p)
  let Length (p : J) := (μH[1] (f '' Icc p.val.1 p.val.2)).toReal
  let c : ℝ := Fintype.card G
  let B (p : J) := c * Length p
  have hSum : Summable B := hSumLength.mul_left c
  have hBSum : (∑' p, B p) = c * (μH[1] (f '' U)).toReal := by
    rw [show (∑' p, B p) = c * (∑' p, Length p) from hSumLength.tsum_mul_left c, hLength]
  have hPos (p : J) : 0 ≤ B p := mul_nonneg (Nat.cast_nonneg _) ENNReal.toReal_nonneg
  obtain ⟨hAbs, hSummable, hTotalMass⟩ := hasTorusAmbientMassBound_tsum Z B
    (fun p => A.hasTorusAmbientMassBound_orbitAmbientTransfer (X p) (hMass p)) hPos hSum
  rw [hBSum] at hTotalMass
  exact ⟨J, Z, hCount, hBounds, hDis, hCover, hEnds,
    fun p => (hLift p).hasAmbientQuotientArcTransfer A, hAbs, hSummable, hTotalMass⟩

omit [Fintype G] in
theorem affineRescaleArc_regular_of_Ioo_subset : letI := A.torusMulAction
    ∀ (f : C(ℝ, TorusOrbit G basis)) {a b : ℝ},
      a < b → Ioo a b ⊆ f ⁻¹' A.regularOrbitLocus →
        ∀ t ∈ Ioo (0 : I) 1, A.affineRescaleArc f a b t ∈ A.regularOrbitLocus := by
  let _ := A.torusMulAction
  intro f a b hab hReg t ht
  change f (a + t.val * (b - a)) ∈ A.regularOrbitLocus
  have hd := sub_pos.mpr hab
  change (0 : ℝ) < t.val ∧ t.val < 1 at ht
  exact hReg ⟨by linarith [mul_pos ht.1 hd], by linarith [mul_lt_mul_of_pos_right ht.2 hd]⟩

/-- The sum of the regular-piece transfers depends only on the path and
its regular parameter set. Each piece and each transfer is unique. -/
theorem tsum_regularPieceTransfer_eq : letI := A.torusMulAction
    letI := torusAmbientPolyhedralFlatGroup basis
    ∀ (f : C(ℝ, TorusOrbit G basis)) (U : Set ℝ),
      (∀ t ∈ U, f t ∈ A.regularOrbitLocus) →
      ∀ (J L : Set (ℝ × ℝ)) (Z : J → TorusAmbientFlatChains basis) (W : L → TorusAmbientFlatChains basis),
        U = (⋃ p ∈ J, Ioo p.1 p.2) → U = (⋃ p ∈ L, Ioo p.1 p.2) →
        (∀ p ∈ J, p.1 < p.2) → (∀ p ∈ L, p.1 < p.2) →
        (∀ p ∈ J, p.1 ∉ U ∧ p.2 ∉ U) → (∀ p ∈ L, p.1 ∉ U ∧ p.2 ∉ U) →
        (∀ p : J, A.HasAmbientQuotientArcTransfer (A.affineRescaleArc f p.val.1 p.val.2) (Z p)) →
        (∀ p : L, A.HasAmbientQuotientArcTransfer (A.affineRescaleArc f p.val.1 p.val.2) (W p)) →
        (∑' p, Z p) = ∑' p, W p := by
  let _ := A.torusMulAction
  let _ := torusAmbientPolyhedralFlatGroup basis
  intro f U hReg J L Z W hJ hL hneJ hneL hEndJ hEndL hZ hW
  have hEq : J = L := eq_of_maximal_openInterval_covers hJ hL hneJ hneL hEndJ hEndL
  subst L
  apply tsum_congr
  intro p
  refine HasAmbientQuotientArcTransfer.unique A
    (A.affineRescaleArc_regular_of_Ioo_subset f (hneJ p.val p.property) ?_) (hZ p) (hW p)
  intro t ht
  apply hReg
  rw [hJ]
  exact mem_iUnion₂.mpr ⟨p.val, p.property, ht⟩

end MinMax.FlatTorus.AffineTorusAction
