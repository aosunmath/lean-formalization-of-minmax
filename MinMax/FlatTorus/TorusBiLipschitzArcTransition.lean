import MinMax.FlatTorus.TorusArcChartTransition
import MinMax.VolumeSpectrum.DerivativeOfBiLipschitzRestriction
import Mathlib.MeasureTheory.Constructions.UnitInterval

/-! # A Lipschitz extension of the transition between two arc patches -/

namespace MinMax.FlatTorus

open Function MeasureTheory Metric Set unitInterval

variable {basis : LatticeBasis}

/-- If two embedded arc patches have a positive lower distance bound in
their own parameters, their transition has a real Lipschitz extension with
nonzero derivative almost everywhere on the source patch. -/
theorem exists_real_extension_of_biLipschitz_torusArcTransition
    {a b c d : Torus basis} {γ : Path a b} {η : Path c d} {K L : NNReal}
    (hγ : LipschitzWith K γ) (hη : LipschitzWith L η)
    {S : Set I} (hS : MeasurableSet S) {φ : I → I} (hAgree : ∀ t ∈ S, γ t = η (φ t))
    {m n : ℝ} (hm : 0 < m) (hn : 0 < n)
    (hLowerγ : ∀ u ∈ S, ∀ v ∈ S, m * dist u v ≤ dist (γ u) (γ v))
    (hLowerη : ∀ u ∈ φ '' S, ∀ v ∈ φ '' S, n * dist u v ≤ dist (η u) (η v)) :
    ∃ (f : ℝ → ℝ) (C : NNReal), LipschitzWith C f ∧ (∀ t ∈ S, f t = (φ t : ℝ)) ∧
      ∀ᵐ t ∂(volume : Measure ℝ).restrict (Subtype.val '' S), deriv f t ≠ 0 := by
  let A : Set ℝ := Subtype.val '' S
  let g (t : ℝ) : ℝ := φ (projIcc 0 1 zero_le_one t)
  let C : NNReal := ⟨(K : ℝ) / n, div_nonneg K.coe_nonneg hn.le⟩
  have hAg (t : I) : g (t : ℝ) = (φ t : ℝ) := by
    dsimp only [g]
    rw [projIcc_of_mem zero_le_one t.property]
  have hLip : LipschitzOnWith C g A := by
    apply LipschitzOnWith.of_dist_le_mul
    rintro _ ⟨u, hu, rfl⟩ _ ⟨v, hv, rfl⟩
    rw [hAg, hAg]
    change dist (φ u) (φ v) ≤ (C : ℝ) * dist u v
    have hLower := hLowerη (φ u) (mem_image_of_mem φ hu) (φ v) (mem_image_of_mem φ hv)
    rw [← hAgree u hu, ← hAgree v hv] at hLower
    have hBound := (le_div_iff₀' hn).mpr (hLower.trans (hγ.dist_le_mul u v))
    exact hBound.trans_eq (show (K : ℝ) * dist u v / n = (C : ℝ) * dist u v by
      change _ = (K : ℝ) / n * dist u v
      ring)
  obtain ⟨f, hf, hEq⟩ := hLip.extend_real
  have hIdent (u : I) (hu : u ∈ S) : f (u : ℝ) = (φ u : ℝ) :=
    (hEq (mem_image_of_mem Subtype.val hu)).symm.trans (hAg u)
  refine ⟨f, C, hf, hIdent, ?_⟩
  have hL : 0 < (L : ℝ) + 1 := add_pos_of_nonneg_of_pos L.coe_nonneg zero_lt_one
  have hPos : 0 < m / ((L : ℝ) + 1) := div_pos hm hL
  apply ae_deriv_ne_zero_of_dist_lower hf (unitInterval.measurableEmbedding_coe.measurableSet_image' hS) hPos
  rintro _ ⟨u, hu, rfl⟩ _ ⟨v, hv, rfl⟩
  rw [hIdent u hu, hIdent v hv]
  change m / ((L : ℝ) + 1) * dist u v ≤ dist (φ u) (φ v)
  have hLower := hLowerγ u hu v hv
  rw [hAgree u hu, hAgree v hv] at hLower
  calc
    m / ((L : ℝ) + 1) * dist u v = m * dist u v / ((L : ℝ) + 1) := by ring
    _ ≤ dist (φ u) (φ v) := by
      apply (div_le_iff₀' hL).mpr
      exact hLower.trans ((hη.dist_le_mul _ _).trans (by gcongr; linarith))

end MinMax.FlatTorus
