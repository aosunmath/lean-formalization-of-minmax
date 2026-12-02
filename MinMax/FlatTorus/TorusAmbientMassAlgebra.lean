import MinMax.FlatTorus.TorusAmbientMassComparison
import Mathlib.Analysis.Normed.Group.InfiniteSum

/-! # Relaxed ambient mass under addition and summable limits -/

namespace MinMax.FlatTorus

open Filter MeasureTheory Metric Set Topology UniformSpace

variable {basis : LatticeBasis}

/-- The flat norm is bounded above by relaxed ambient mass. -/
theorem norm_le_of_hasTorusAmbientMassBound (x : TorusAmbientFlatChains basis) {B : ℝ}
    (h : HasTorusAmbientMassBound x B) :
    letI := torusAmbientPolyhedralFlatGroup basis
    ‖x‖ ≤ B := by
  let _ := torusAmbientPolyhedralFlatGroup basis
  apply le_of_forall_pos_le_add
  intro ε hε
  obtain ⟨U, hU, hm⟩ := h (ε / 2) (half_pos hε)
  have hD : dist x (torusPolyhedralOneChainModTwo basis U : TorusAmbientFlatChains basis) ≤ ε / 2 := by
    rw [dist_comm]
    exact hU.le
  have hx := norm_le_norm_add_const_of_dist_le (a := x)
    (b := (torusPolyhedralOneChainModTwo basis U : TorusAmbientFlatChains basis)) hD
  rw [Completion.norm_coe] at hx
  have hp := norm_torusPolyhedralOneChainModTwo_le_mass U
  linarith

theorem hasTorusAmbientMassBound_zero (basis : LatticeBasis) :
    letI := torusAmbientPolyhedralFlatGroup basis
    HasTorusAmbientMassBound (0 : TorusAmbientFlatChains basis) 0 := by
  let _ := torusAmbientPolyhedralFlatGroup basis
  intro ε hε
  refine ⟨0, ?_, ?_⟩
  · simpa only [map_zero, Completion.coe_zero, dist_self] using hε
  · change (0 : VectorMeasure (Torus basis) Plane).variation.real univ < 0 + ε
    simpa only [VectorMeasure.variation_zero, measureReal_zero_apply, zero_add] using hε

theorem HasTorusAmbientMassBound.mono_bound {x : TorusAmbientFlatChains basis} {B C : ℝ}
    (h : HasTorusAmbientMassBound x B) (hBC : B ≤ C) : HasTorusAmbientMassBound x C := by
  intro ε hε
  obtain ⟨U, hU, hm⟩ := h ε hε
  exact ⟨U, hU, hm.trans_le (by linarith)⟩

/-- Relaxed ambient mass is subadditive. -/
theorem HasTorusAmbientMassBound.add {x y : TorusAmbientFlatChains basis} {B C : ℝ}
    (hx : HasTorusAmbientMassBound x B) (hy : HasTorusAmbientMassBound y C) :
    letI := torusAmbientPolyhedralFlatGroup basis
    HasTorusAmbientMassBound (x + y) (B + C) := by
  let _ := torusAmbientPolyhedralFlatGroup basis
  intro ε hε
  obtain ⟨U, hU, hUm⟩ := hx (ε / 2) (half_pos hε)
  obtain ⟨V, hV, hVm⟩ := hy (ε / 2) (half_pos hε)
  refine ⟨U + V, ?_, ?_⟩
  · rw [map_add, Completion.coe_add]
    exact (dist_add_add_le _ _ _ _).trans_lt ((add_lt_add hU hV).trans_eq (by ring))
  · change (U.val + V.val).variation.real univ < _
    have hLe := ENNReal.toReal_mono (measure_ne_top (U.val.variation + V.val.variation) univ)
      (VectorMeasure.variation_add_le (μ := U.val) (ν := V.val) univ)
    rw [Measure.add_apply, ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _)] at hLe
    exact hLe.trans_lt ((add_lt_add hUm hVm).trans_eq (by ring))

/-- Relaxed ambient mass bounds pass to limits in flat distance. -/
theorem hasTorusAmbientMassBound_of_tendsto {ι : Type*} {l : Filter ι} [l.NeBot]
    (x : TorusAmbientFlatChains basis) (u : ι → TorusAmbientFlatChains basis) {B : ℝ}
    (hB : ∀ i, HasTorusAmbientMassBound (u i) B) :
    letI := torusAmbientPolyhedralFlatGroup basis
    Tendsto u l (𝓝 x) → HasTorusAmbientMassBound x B := by
  let _ := torusAmbientPolyhedralFlatGroup basis
  intro hu ε hε
  obtain ⟨i, hi⟩ := ((Metric.tendsto_nhds.mp hu) (ε / 2) (half_pos hε)).exists
  obtain ⟨P, hP, hm⟩ := hB i (ε / 2) (half_pos hε)
  refine ⟨P, (dist_triangle _ (u i) x).trans_lt ((add_lt_add hP hi).trans_eq (by ring)), ?_⟩
  exact hm.trans (by linarith)

/-- A summable series of nonnegative mass bounds gives an absolutely
convergent series of flat chains whose relaxed mass is bounded by that sum. -/
theorem hasTorusAmbientMassBound_tsum {ι : Type*} (x : ι → TorusAmbientFlatChains basis)
    (B : ι → ℝ) (hB : ∀ i, HasTorusAmbientMassBound (x i) (B i))
    (hPos : ∀ i, 0 ≤ B i) (hSum : Summable B) :
    letI := torusAmbientPolyhedralFlatGroup basis
    Summable (fun i => ‖x i‖) ∧ Summable x ∧
      HasTorusAmbientMassBound (∑' i, x i) (∑' i, B i) := by
  let _ := torusAmbientPolyhedralFlatGroup basis
  have hNorm (i : ι) := norm_le_of_hasTorusAmbientMassBound (x i) (hB i)
  have hAbs : Summable fun i => ‖x i‖ := hSum.of_nonneg_of_le (fun _ => norm_nonneg _) hNorm
  have hX : Summable x := hAbs.of_norm
  refine ⟨hAbs, hX, ?_⟩
  have hFinite (s : Finset ι) : HasTorusAmbientMassBound (∑ i ∈ s, x i) (∑ i ∈ s, B i) := by
    classical
    induction s using Finset.induction_on with
    | empty => simpa only [Finset.sum_empty] using hasTorusAmbientMassBound_zero basis
    | insert i s hi ih => simpa only [Finset.sum_insert hi] using (hB i).add ih
  refine hasTorusAmbientMassBound_of_tendsto (l := atTop) _ (fun s : Finset ι => ∑ i ∈ s, x i)
    (fun s => (hFinite s).mono_bound (hSum.sum_le_tsum s (fun i _ => hPos i))) ?_
  exact hX.hasSum

end MinMax.FlatTorus
