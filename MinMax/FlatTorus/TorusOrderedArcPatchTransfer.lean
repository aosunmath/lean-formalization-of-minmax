import MinMax.FlatTorus.TorusArcParameterSpeed
import MinMax.FlatTorus.TorusBiLipschitzArcTransition

/-! # Transferring ordered real parameter patches to a torus arc -/

namespace MinMax.FlatTorus

open Function MeasureTheory Set unitInterval
open scoped ENNReal

variable {basis : LatticeBasis}

/-- Ordered patches for a real extension of a chart transition descend to
compact subsets of the shared torus trace, with the same full-length coverage. -/
theorem exists_compact_ordered_carriers_of_parameter_patches
    {a b c d : Torus basis} {γ : Path a b} {η : Path c d} {x : Plane}
    {hx : (x : Torus basis) = a} {K : NNReal} (hγ : LipschitzWith K γ) (hγI : Injective γ)
    {S : Set (Torus basis)} (hS : IsCompact S) (hSγ : S ⊆ range γ)
    {f : ℝ → ℝ} (hF : ∀ t ∈ γ ⁻¹' S, f (t : ℝ) =
      ((invFun (η : I → Torus basis) (γ t) : I) : ℝ))
    (Q : ℕ → Set ℝ) (hQ : ∀ n, IsCompact (Q n))
    (hOrder : ∀ n, StrictMonoOn f (Q n) ∨ StrictAntiOn f (Q n))
    (hNull : (volume : Measure ℝ) ((Subtype.val '' (γ ⁻¹' S)) \ ⋃ n, Q n) = 0) :
    ∃ P : ℕ → Set (Torus basis), (∀ n, IsCompact (P n)) ∧ (∀ n, P n ⊆ S) ∧
      (μH[1] : Measure (Torus basis)) (S \ ⋃ n, P n) = 0 ∧
      ∀ n, StrictMonoOn (invFun (η : I → Torus basis) ∘ γ) (γ ⁻¹' P n) ∨
        StrictAntiOn (invFun (η : I → Torus basis) ∘ γ) (γ ⁻¹' P n) := by
  let D (n : ℕ) : Set I := (γ ⁻¹' S) ∩ (Subtype.val ⁻¹' Q n)
  let P (n : ℕ) : Set (Torus basis) := γ '' D n
  have hD (n : ℕ) : IsCompact (D n) :=
    ((hS.isClosed.preimage γ.continuous).inter ((hQ n).isClosed.preimage continuous_subtype_val)).isCompact
  have hP (n : ℕ) : IsCompact (P n) := (hD n).image γ.continuous
  have hPS (n : ℕ) : P n ⊆ S := by
    rintro _ ⟨t, ht, rfl⟩
    exact ht.1
  refine ⟨P, hP, hPS, ?_, ?_⟩
  · let A := S \ ⋃ n, P n
    have hAm : MeasurableSet A := hS.isClosed.measurableSet.diff
      (MeasurableSet.iUnion fun n => (hP n).isClosed.measurableSet)
    have hSub : Subtype.val '' (γ ⁻¹' A) ⊆ (Subtype.val '' (γ ⁻¹' S)) \ ⋃ n, Q n := by
      rintro _ ⟨t, ht, rfl⟩
      refine ⟨⟨t, ht.1, rfl⟩, ?_⟩
      intro h
      obtain ⟨n, hn⟩ := mem_iUnion.mp h
      exact ht.2 (mem_iUnion.mpr ⟨n, t, ⟨ht.1, hn⟩, rfl⟩)
    have hVol : (volume : Measure I) (γ ⁻¹' A) = 0 := by
      rw [unitInterval.volume_apply]
      exact measure_mono_null hSub hNull
    have hμ := torusArcParameterVariation_absolutelyContinuous x γ hx hγ hγI hVol
    rw [torusArcParameterVariation_preimage_eq_hausdorff x γ hx hγ hγI hAm (sdiff_subset.trans hSγ)] at hμ
    exact hμ
  · intro n
    have hDom : γ ⁻¹' P n = D n := preimage_image_eq _ hγI
    rw [hDom]
    rcases hOrder n with h | h
    · left
      intro u hu v hv huv
      have hReal := h hu.2 hv.2 (show (u : ℝ) < (v : ℝ) from huv)
      rwa [hF u hu.1, hF v hv.1] at hReal
    · right
      intro u hu v hv huv
      have hReal := h hu.2 hv.2 (show (u : ℝ) < (v : ℝ) from huv)
      rwa [hF u hu.1, hF v hv.1] at hReal

end MinMax.FlatTorus
