import MinMax.FlatTorus.TorusArcChartTransition
import MinMax.FlatTorus.TorusPairedArcChords
import MinMax.VolumeSpectrum.CompactIntervalMeasureApproximation

/-! # Chart independence of compact restrictions with an ordered transition -/

namespace MinMax.FlatTorus

open Function MeasureTheory Metric Set unitInterval
open scoped symmDiff

variable {basis : LatticeBasis}

attribute [local instance] torusAmbientPolyhedralFlatGroup

/-- Two restrictions to matching compact parameter sets agree modulo two
when their transition preserves or reverses the order. -/
theorem HasTorusMeasurableArcRestriction.eq_of_compact_ordered_transition
    {a b c d : Torus basis} {γ : Path a b} {η : Path c d} {x y : Plane}
    {hx : (x : Torus basis) = a} {hy : (y : Torus basis) = c}
    {K L : NNReal} (hγ : LipschitzWith K γ) (hη : LipschitzWith L η)
    (hγI : Injective γ) (hηI : Injective η)
    {S : Set I} (hS : IsCompact S) {φ : I → I} (hφ : ContinuousOn φ S)
    (hOrder : StrictMonoOn φ S ∨ StrictAntiOn φ S)
    (hAgree : ∀ t ∈ S, γ t = η (φ t)) {z w : TorusAmbientFlatChains basis}
    (hZ : HasTorusMeasurableArcRestriction x γ hx S z)
    (hW : HasTorusMeasurableArcRestriction y η hy (φ '' S) w) : z = w := by
  let μ := torusArcParameterVariation x γ hx
  let ν := torusArcParameterVariation y η hy
  let A := torusArcGeneratedInAmbientCompletion basis
  let _ : IsFiniteMeasure μ := isFiniteMeasure_torusArcParameterVariation x γ hx hγ hγI
  let _ : IsFiniteMeasure ν := isFiniteMeasure_torusArcParameterVariation y η hy hη hηI
  let _ : NullSingletonClass μ := nullSingletonClass_torusArcParameterVariation x γ hx hγ hγI
  let _ : NullSingletonClass ν := nullSingletonClass_torusArcParameterVariation y η hy hη hηI
  obtain ⟨ρ, hρ, hPair⟩ := exists_torusArcGenerated_restrict_paired_Ioo_dist_le basis
  apply dist_eq_zero.mp
  apply le_antisymm _ dist_nonneg
  apply le_of_forall_pos_lt_add
  intro ε hε
  have hε₀ : 0 < ε / 3 := by positivity
  obtain ⟨δ₁, hδ₁, hFirst⟩ := exists_measureReal_symmDiff_iUnion_Ioo_lt_of_isCompact μ hS hε₀
  obtain ⟨δ₂, hδ₂, hSecond⟩ :=
    exists_measureReal_symmDiff_iUnion_Ioo_lt_of_isCompact ν (hS.image_of_continuousOn hφ) hε₀
  let D : ℝ := (K : ℝ) + L + (K : ℝ) ^ 2 / 4 + (L : ℝ) ^ 2 / 4 + 1
  have hD : 0 < D := by dsimp [D]; positivity
  let δ₀ := min ρ (ε / 3) / D
  let δ := min δ₀ (min δ₁ δ₂)
  have hδ₀ : 0 < δ₀ := div_pos (lt_min hρ hε₀) hD
  have hδ : 0 < δ := lt_min hδ₀ (lt_min hδ₁ hδ₂)
  have hSpend : D * δ ≤ min ρ (ε / 3) := by
    have hSmall : δ ≤ min ρ (ε / 3) / D := min_le_left _ _
    exact (le_div_iff₀' hD).mp hSmall
  have hKδ : (K : ℝ) * δ < ρ := by
    have hLT : (K : ℝ) < D := by
      dsimp [D]
      linarith [L.coe_nonneg, sq_nonneg (K : ℝ), sq_nonneg (L : ℝ)]
    exact (mul_lt_mul_of_pos_right hLT hδ).trans_le (hSpend.trans (min_le_left _ _))
  have hLδ : (L : ℝ) * δ < ρ := by
    have hLT : (L : ℝ) < D := by dsimp [D]; linarith [K.coe_nonneg, sq_nonneg (K : ℝ), sq_nonneg (L : ℝ)]
    exact (mul_lt_mul_of_pos_right hLT hδ).trans_le (hSpend.trans (min_le_left _ _))
  have hTotal : (K : ℝ) ^ 2 * δ / 4 + (L : ℝ) ^ 2 * δ / 4 < ε / 3 := by
    have hLT : (K : ℝ) ^ 2 / 4 + (L : ℝ) ^ 2 / 4 < D := by
      dsimp [D]
      linarith [K.coe_nonneg, L.coe_nonneg]
    have h := (mul_lt_mul_of_pos_right hLT hδ).trans_le (hSpend.trans (min_le_right _ _))
    linarith
  obtain ⟨s, l, r, p, q, hMem, hOrd, hMesh, hC, hC', hDis, hDis', hEnds⟩ :=
    exists_paired_compactIntervalCover_unitInterval hS hφ hOrder hδ
  have hGeom (j : s) : (γ (l j) = η (p j) ∧ γ (r j) = η (q j)) ∨
      (γ (l j) = η (q j) ∧ γ (r j) = η (p j)) := by
    rcases hEnds j with ⟨hl, hr⟩ | ⟨hl, hr⟩
    · exact Or.inl ⟨hl.symm ▸ hAgree _ (hMem j).1, hr.symm ▸ hAgree _ (hMem j).2⟩
    · exact Or.inr ⟨hl.symm ▸ hAgree _ (hMem j).1, hr.symm ▸ hAgree _ (hMem j).2⟩
  obtain ⟨U, V, hU, hV, hDist⟩ := hPair x y γ η hx hy hγ hη hγI hηI l r p q
    (fun j => (hOrd j).1) (fun j => (hOrd j).2) hDis hDis' hδ.le hKδ hLδ
    (fun j => (hMesh j).1) (fun j => (hMesh j).2) hGeom
  have hU' := hasTorusMeasurableArcRestriction_of_stepSet x γ hx
    (MeasurableSet.iUnion fun _ => measurableSet_Ioo) (isIntervalStepSet_iUnion_Ioo l r) U hU
  have hV' := hasTorusMeasurableArcRestriction_of_stepSet y η hy
    (MeasurableSet.iUnion fun _ => measurableSet_Ioo) (isIntervalStepSet_iUnion_Ioo p q) V hV
  have hLeft := (dist_torusMeasurableArcRestrictions_le hγ hγI hZ hU').trans_lt
    (hFirst l r (fun j => (hMem j).1) hC
      (fun j => (hMesh j).1.trans ((min_le_right _ _).trans (min_le_left _ _))))
  have hRight := (dist_torusMeasurableArcRestrictions_le hη hηI hW hV').trans_lt
    (hSecond p q (fun j => by
      rcases hEnds j with ⟨he, _⟩ | ⟨_, he⟩
      · rw [he]; exact mem_image_of_mem _ (hMem j).1
      · rw [he]; exact mem_image_of_mem _ (hMem j).2) hC'
      (fun j => (hMesh j).2.trans ((min_le_right _ _).trans (min_le_right _ _))))
  have hTri₁ := dist_triangle z (A U) w
  have hTri₂ := dist_triangle (A U) (A V) w
  rw [dist_comm (A V) w] at hTri₂
  change dist (A U) (A V) ≤ _ at hDist
  linarith only [hLeft, hRight, hDist, hTotal, hTri₁, hTri₂]

/-- Compact restrictions on a common carrier agree for an ordered change
of parameter between the embedded charts. -/
theorem HasTorusMeasurableArcRestriction.eq_of_compact_common_carrier
    {a b c d : Torus basis} {γ : Path a b} {η : Path c d} {x y : Plane}
    {hx : (x : Torus basis) = a} {hy : (y : Torus basis) = c}
    {K L : NNReal} (hγ : LipschitzWith K γ) (hη : LipschitzWith L η)
    (hγI : Injective γ) (hηI : Injective η)
    {S : Set (Torus basis)} (hS : IsCompact S) (hSγ : S ⊆ range γ) (hSη : S ⊆ range η)
    (hOrder : StrictMonoOn (invFun (η : I → Torus basis) ∘ γ) (γ ⁻¹' S) ∨
      StrictAntiOn (invFun (η : I → Torus basis) ∘ γ) (γ ⁻¹' S))
    {z w : TorusAmbientFlatChains basis}
    (hZ : HasTorusMeasurableArcRestriction x γ hx (γ ⁻¹' S) z)
    (hW : HasTorusMeasurableArcRestriction y η hy (η ⁻¹' S) w) : z = w := by
  let φ := invFun (η : I → Torus basis) ∘ γ
  have hMaps : MapsTo γ (γ ⁻¹' S) (range η) := fun _ ht => hSη ht
  have hAgree (t : I) (ht : t ∈ γ ⁻¹' S) : γ t = η (φ t) := (invFun_eq (hMaps ht)).symm
  have hImage : φ '' (γ ⁻¹' S) = η ⁻¹' S := by
    ext u
    constructor
    · rintro ⟨t, ht, rfl⟩
      change η (φ t) ∈ S
      rwa [← hAgree t ht]
    · intro hu
      obtain ⟨t, ht⟩ := hSγ hu
      exact ⟨t, show γ t ∈ S by rwa [ht], hηI ((invFun_eq (hSη (show γ t ∈ S by rwa [ht]))).trans ht)⟩
  have hC : IsCompact (γ ⁻¹' S) := (hS.isClosed.preimage γ.continuous).isCompact
  rw [← hImage] at hW
  exact hZ.eq_of_compact_ordered_transition hγ hη hγI hηI hC
    (continuousOn_invFun_comp_torusArc γ η hηI hMaps) hOrder hAgree hW

end MinMax.FlatTorus
