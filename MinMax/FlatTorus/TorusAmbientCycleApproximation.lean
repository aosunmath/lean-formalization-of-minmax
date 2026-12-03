import MinMax.FlatTorus.TorusPolyhedralEndpointMass

/-! # Correcting endpoints in flat approximations of torus cycles -/

namespace MinMax.FlatTorus

open MeasureTheory Metric Set Topology UniformSpace
open scoped ENNReal

variable {basis : LatticeBasis}

/-- The flat norm of a polyhedral representative is bounded by its mass. -/
theorem norm_torusPolyhedralOneChainModTwo_le_mass (U : torusPolyhedralOneChains basis) :
    letI := torusAmbientPolyhedralFlatGroup basis
    ‖torusPolyhedralOneChainModTwo basis U‖ ≤ U.val.variation.real univ := by
  let _ := torusAmbientPolyhedralFlatGroup basis
  let F := torusPolyhedralOneChainModTwo basis
  change sInf (torusPolyhedralOneChainFlatCosts (F U)) ≤ _
  apply csInf_le
  · refine ⟨0, ?_⟩
    rintro _ ⟨V, v, _, rfl⟩
    exact add_nonneg ENNReal.toReal_nonneg (norm_nonneg _)
  · refine ⟨U, 0, by rw [map_zero, add_zero], ?_⟩
    change _ = _ + ‖(0 : Lp ℝ 1 (latticeArea basis))‖
    rw [norm_zero, add_zero]

private theorem mass_torusPolyhedral_sub_le (U W : torusPolyhedralOneChains basis) :
    (U - W).val.variation.real univ ≤ U.val.variation.real univ + W.val.variation.real univ := by
  change (U.val - W.val).variation.real univ ≤ _
  have h := ENNReal.toReal_mono (measure_ne_top (U.val.variation + W.val.variation) univ)
    (VectorMeasure.variation_sub_le (μ := U.val) (ν := W.val) univ)
  rwa [Measure.add_apply, ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _)] at h

/-- A polyhedral approximant to an ambient flat chain whose endpoint is
polyhedral can be corrected to have those same finite mod-two endpoints. -/
theorem exists_torusPolyhedralOneChain_near_with_endpoints (x : TorusAmbientFlatChains basis)
    (P U : torusPolyhedralOneChains basis)
    (hx : torusAmbientEndpoint basis x =
      torusAmbientEndpoint basis (torusPolyhedralOneChainModTwo basis P : TorusAmbientFlatChains basis))
    {ε : ℝ} (hε : 0 < ε) :
    letI := torusAmbientPolyhedralFlatGroup basis
    let F := torusPolyhedralOneChainModTwo basis
    let d := dist (F U : TorusAmbientFlatChains basis) x
    ∃ V : torusPolyhedralOneChains basis,
      torusPolyhedralEndpointModTwo basis (F V) = torusPolyhedralEndpointModTwo basis (F P) ∧
      dist (F V : TorusAmbientFlatChains basis) x < 2 * d + ε ∧
      V.val.variation.real univ < U.val.variation.real univ + d + ε := by
  let _ := torusAmbientPolyhedralFlatGroup basis
  dsimp only
  let F := torusPolyhedralOneChainModTwo basis
  let Q := torusPolyhedralEndpointQuotientNormed basis
  let d := dist (F U : TorusAmbientFlatChains basis) x
  let y := x - (F P : TorusAmbientFlatChains basis)
  let z := F U - F P
  have hy : torusAmbientEndpoint basis y = 0 := by
    change torusAmbientEndpoint basis (x - (F P : TorusAmbientFlatChains basis)) = 0
    rw [map_sub, hx, sub_self]
  have hY := (torusAmbientEndpoint_eq_zero_iff y).mp hy
  have hQ : ‖Q z‖ ≤ d := by
    have h := norm_torusAmbientEndpoint_eq_infDist (x := (z : TorusAmbientFlatChains basis))
    change ‖Q.completion (z : TorusAmbientFlatChains basis)‖ = _ at h
    rw [NormedAddGroupHom.completion_coe, Completion.norm_coe] at h
    rw [h, ← infDist_closure]
    refine (infDist_le_dist_of_mem hY).trans_eq ?_
    change dist (↑(F U - F P) : TorusAmbientFlatChains basis) (x - ↑(F P)) = _
    rw [Completion.coe_sub, dist_sub_right]
  let T := torusPolyhedralEndpointMassCosts (Q z)
  have hT : T.Nonempty := ⟨_, U - P, by change Q (F (U - P)) = Q z; rw [map_sub], rfl⟩
  have hLimit : sInf T < d + ε := by
    change sInf (torusPolyhedralEndpointMassCosts (Q z)) < d + ε
    rw [← norm_torusPolyhedralEndpointGroup_eq_inf_mass]
    exact hQ.trans_lt (lt_add_of_pos_right _ hε)
  obtain ⟨_, ⟨W, hW, rfl⟩, hClose⟩ := exists_lt_of_csInf_lt hT hLimit
  have hAgree : torusPolyhedralEndpointModTwo basis (F W) = torusPolyhedralEndpointModTwo basis z :=
    (torusPolyhedralEndpointQuotient_eq_iff _ _).mp hW
  let V := U - W
  have hV : torusPolyhedralEndpointModTwo basis (F V) = torusPolyhedralEndpointModTwo basis (F P) := by
    change torusPolyhedralEndpointModTwo basis (F (U - W)) = _
    rw [map_sub, map_sub, hAgree, show z = F U - F P from rfl, map_sub, sub_sub_cancel]
  have hFlat : dist (F V : TorusAmbientFlatChains basis) (F U : TorusAmbientFlatChains basis) ≤
      W.val.variation.real univ := by
    have hDiff : F V - F U = -F W := by
      change F (U - W) - F U = -F W
      rw [map_sub]
      abel
    rw [Completion.dist_eq, dist_eq_norm, hDiff, norm_neg]
    exact norm_torusPolyhedralOneChainModTwo_le_mass W
  refine ⟨V, hV, ?_, ?_⟩
  · change dist (F V : TorusAmbientFlatChains basis) x < 2 * d + ε
    have hTri := dist_triangle (F V : TorusAmbientFlatChains basis) (F U : TorusAmbientFlatChains basis) x
    change _ ≤ _ + d at hTri
    linarith only [hTri, hFlat, hClose]
  · change V.val.variation.real univ < U.val.variation.real univ + d + ε
    have hMass := mass_torusPolyhedral_sub_le U W
    linarith only [hMass, hClose]

/-- A polyhedral approximant to a flat cycle can be corrected to have
zero mod-two endpoints at a mass cost controlled by its flat error. -/
theorem exists_closed_torusPolyhedralOneChain_near_of_near (x : TorusAmbientFlatChains basis)
    (hx : torusAmbientEndpoint basis x = 0) (U : torusPolyhedralOneChains basis) {ε : ℝ} (hε : 0 < ε) :
    letI := torusAmbientPolyhedralFlatGroup basis
    let F := torusPolyhedralOneChainModTwo basis
    let d := dist (F U : TorusAmbientFlatChains basis) x
    ∃ V : torusPolyhedralOneChains basis, torusPolyhedralEndpointModTwo basis (F V) = 0 ∧
      dist (F V : TorusAmbientFlatChains basis) x < 2 * d + ε ∧
      V.val.variation.real univ < U.val.variation.real univ + d + ε := by
  let _ := torusAmbientPolyhedralFlatGroup basis
  have h := exists_torusPolyhedralOneChain_near_with_endpoints x 0 U
    (by simpa only [map_zero, Completion.coe_zero] using hx) hε
  simpa only [map_zero] using h

/-- When the completed endpoint is polyhedral, prescribing it exactly
in the polyhedral approximants preserves the relaxed mass bound. -/
theorem torusAmbient_hasMassBound_iff_approximation_with_endpoints (x : TorusAmbientFlatChains basis)
    (P : torusPolyhedralOneChains basis)
    (hx : torusAmbientEndpoint basis x =
      torusAmbientEndpoint basis (torusPolyhedralOneChainModTwo basis P : TorusAmbientFlatChains basis))
    (B : ℝ) :
    letI := torusAmbientPolyhedralFlatGroup basis
    let F := torusPolyhedralOneChainModTwo basis
    (∀ ε > (0 : ℝ), ∃ U : torusPolyhedralOneChains basis,
      dist (F U : TorusAmbientFlatChains basis) x < ε ∧ U.val.variation.real univ < B + ε) ↔
    (∀ ε > (0 : ℝ), ∃ U : torusPolyhedralOneChains basis,
      torusPolyhedralEndpointModTwo basis (F U) = torusPolyhedralEndpointModTwo basis (F P) ∧
      dist (F U : TorusAmbientFlatChains basis) x < ε ∧ U.val.variation.real univ < B + ε) := by
  let _ := torusAmbientPolyhedralFlatGroup basis
  dsimp only
  constructor
  · intro h ε hε
    obtain ⟨U, hd, hM⟩ := h (ε / 4) (by positivity)
    obtain ⟨V, hV, hD, hMass⟩ := exists_torusPolyhedralOneChain_near_with_endpoints x P U hx
      (show 0 < ε / 4 by positivity)
    exact ⟨V, hV, by linarith only [hd, hD, hε], by linarith only [hd, hM, hMass, hε]⟩
  · intro h ε hε
    obtain ⟨U, _, hd, hM⟩ := h ε hε
    exact ⟨U, hd, hM⟩

/-- The relaxed mass bound of a completed cycle can be checked using only
polyhedral approximants that are already mod-two cycles. -/
theorem torusAmbientCycle_hasMassBound_iff_closed_approximation (x : TorusAmbientFlatChains basis)
    (hx : torusAmbientEndpoint basis x = 0) (B : ℝ) :
    letI := torusAmbientPolyhedralFlatGroup basis
    let F := torusPolyhedralOneChainModTwo basis
    (∀ ε > (0 : ℝ), ∃ U : torusPolyhedralOneChains basis,
      dist (F U : TorusAmbientFlatChains basis) x < ε ∧ U.val.variation.real univ < B + ε) ↔
    (∀ ε > (0 : ℝ), ∃ U : torusPolyhedralOneChains basis, torusPolyhedralEndpointModTwo basis (F U) = 0 ∧
      dist (F U : TorusAmbientFlatChains basis) x < ε ∧ U.val.variation.real univ < B + ε) := by
  let _ := torusAmbientPolyhedralFlatGroup basis
  have h := torusAmbient_hasMassBound_iff_approximation_with_endpoints x 0
    (by simpa only [map_zero, Completion.coe_zero] using hx) B
  simpa only [map_zero] using h

end MinMax.FlatTorus
