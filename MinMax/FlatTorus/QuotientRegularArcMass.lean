import MinMax.FlatTorus.QuotientRegularArcLength
import MinMax.FlatTorus.QuotientRegularArcTransfer
import MinMax.FlatTorus.TorusAmbientArcMass

/-! # Relaxed mass bounds for transferred quotient arcs -/

namespace MinMax.FlatTorus.AffineTorusAction

open MeasureTheory Set Topology unitInterval
open scoped ENNReal NNReal

variable {G : Type*} [Group G] [Fintype G] {basis : LatticeBasis} (A : AffineTorusAction G basis)

/-- Transferring a polyhedral chain increases mass by at most the group order. -/
theorem mass_orbitPolyhedralLift_le (U : torusPolyhedralOneChains basis) :
    (A.orbitPolyhedralLift U).val.variation.real univ ≤ (Fintype.card G : ℝ) * U.val.variation.real univ := by
  unfold orbitPolyhedralLift
  change ((torusPolyhedralOneChains basis).subtype (∑ g : G, A.pushPolyhedralOneChain g U)).variation.real univ ≤ _
  rw [map_sum (torusPolyhedralOneChains basis).subtype]
  let V (g : G) := (A.pushPolyhedralOneChain g U).val
  change (∑ g, V g).variation.real univ ≤ _
  have hVolume (g : G) : (V g).variation univ = U.val.variation univ := by
    change (A.pushPolyhedralOneChain g U).val.variation univ = _
    rw [A.variation_pushPolyhedralOneChain,
      Measure.map_apply (A.smulHomeomorph g).continuous.measurable MeasurableSet.univ, preimage_univ]
  have hVariation := VectorMeasure.variation_finsetSum_le Finset.univ V univ
  have hLe : (∑ g, V g).variation univ ≤
      (Fintype.card G : ℝ≥0∞) * U.val.variation univ := by
    simpa only [Measure.finsetSum_apply, hVolume, Finset.sum_const,
      Finset.card_univ, nsmul_eq_mul] using hVariation
  have hFinite : (Fintype.card G : ℝ≥0∞) * U.val.variation univ ≠ ∞ :=
    ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) (measure_ne_top _ _)
  simpa only [Measure.real, ENNReal.toReal_mul, ENNReal.toReal_natCast] using ENNReal.toReal_mono hFinite hLe

/-- The relaxed ambient mass bound transports through orbit transfer. -/
theorem hasTorusAmbientMassBound_orbitAmbientTransfer (x : TorusAmbientFlatChains basis) {B : ℝ}
    (hx : HasTorusAmbientMassBound x B) :
    letI := torusAmbientPolyhedralFlatGroup basis
    HasTorusAmbientMassBound (A.orbitAmbientTransfer x) ((Fintype.card G : ℝ) * B) := by
  let _ := torusAmbientPolyhedralFlatGroup basis
  intro ε hε
  let c : ℝ := Fintype.card G
  have hc : 0 < c := by dsimp [c]; exact_mod_cast Fintype.card_pos (α := G)
  obtain ⟨U, hU, hMass⟩ := hx (ε / c) (div_pos hε hc)
  refine ⟨A.orbitPolyhedralLift U, ?_, ?_⟩
  · rw [← A.orbitPolyhedralTransfer_mk, ← A.orbitAmbientTransfer_coe]
    have hD := A.lipschitzWith_orbitAmbientTransfer.dist_le_mul
      (torusPolyhedralOneChainModTwo basis U : TorusAmbientFlatChains basis) x
    rw [NNReal.coe_natCast] at hD
    exact hD.trans_lt ((mul_lt_mul_of_pos_left hU hc).trans_eq (mul_div_cancel₀ _ hc.ne'))
  · exact (A.mass_orbitPolyhedralLift_le U).trans_lt
      ((mul_lt_mul_of_pos_left hMass hc).trans_eq (by rw [mul_add, mul_div_cancel₀ _ hc.ne']))

/-- The ambient transfer of a regular quotient arc has relaxed mass at
most the group order times the quotient arc length. -/
theorem hasTorusAmbientMassBound_transfer_regularOrbitArc {a b : Torus basis} (Γ : Path a b)
    (x : Plane) (hx : (x : Torus basis) = a) {K : ℝ≥0} (hΓLip : LipschitzWith K Γ)
    (hArc : ArcGeneratedMeasure (univ : Set (Torus basis)) (torusPathVectorMeasure x Γ hx)) :
    letI := A.torusMulAction
    letI := A.orbitMetric
    letI := torusAmbientPolyhedralFlatGroup basis
    ∀ γ : C(I, TorusOrbit G basis),
      (∀ t, torusOrbitProjection G basis (Γ t) = γ t) →
      (∀ t ∈ Ioo (0 : I) 1, γ t ∈ A.regularOrbitLocus) →
      HasTorusAmbientMassBound (A.orbitAmbientTransfer (torusArcGeneratedInAmbientCompletion basis ⟨_, hArc⟩))
        ((Fintype.card G : ℝ) * (eVariationOn γ univ).toReal) := by
  let _ := A.torusMulAction
  let _ := A.orbitMetric
  let _ := torusAmbientPolyhedralFlatGroup basis
  intro γ hΓ hReg
  rw [← A.eVariationOn_eq_of_regularOrbitArcLift Γ.toContinuousMap γ hΓ hReg]
  exact A.hasTorusAmbientMassBound_orbitAmbientTransfer _
    (hasTorusAmbientMassBound_torusArcGeneratedInAmbientCompletion_arc x Γ hx hΓLip hArc)

end MinMax.FlatTorus.AffineTorusAction
