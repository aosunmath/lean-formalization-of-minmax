import MinMax.FlatTorus.TorusArcChordApproximation

/-! # Comparing finite arc restrictions with paired chord endpoints -/

namespace MinMax.FlatTorus

open Function MeasureTheory Metric Set UniformSpace unitInterval
open scoped NNReal

variable {basis : LatticeBasis}

attribute [local instance] torusAmbientPolyhedralFlatGroup

/-- On a uniform short scale, a segment modulo two is determined by its
two unordered torus endpoints. -/
theorem exists_eq_torusPolyhedralModTwoSegment_of_same_unordered_endpoints (basis : LatticeBasis) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∀ {a b c d : Plane}, dist a b < ρ → dist c d < ρ →
      (((a : Torus basis) = (c : Torus basis) ∧ (b : Torus basis) = (d : Torus basis)) ∨
        ((a : Torus basis) = (d : Torus basis) ∧ (b : Torus basis) = (c : Torus basis))) →
      (torusPolyhedralOneChainModTwo basis (torusPolyhedralSegment basis a b) : TorusAmbientFlatChains basis) =
        (torusPolyhedralOneChainModTwo basis (torusPolyhedralSegment basis c d) : TorusAmbientFlatChains basis) := by
  obtain ⟨ρ, hρ, hEq⟩ := exists_eq_torusPolyhedralSegment_of_same_endpoints basis
  refine ⟨ρ, hρ, fun {a b c d} hab hcd hEnds => ?_⟩
  rcases hEnds with ⟨hStart, hEnd⟩ | ⟨hStart, hEnd⟩
  · rw [hEq hStart hEnd hab hcd]
  · have hdc : dist d c < ρ := (dist_comm d c).trans_lt hcd
    rw [hEq hStart hEnd hab hdc]
    have hRev : torusPolyhedralSegment basis d c = -torusPolyhedralSegment basis c d :=
      Subtype.ext (torusSegmentVectorMeasure_reverse c d)
    rw [hRev, map_neg, Completion.coe_neg]
    exact neg_eq_iff_add_eq_zero.mpr (torusAmbientFlatChains_add_self _)

/-- Two finite disjoint interval restrictions with matching unordered
chord endpoints are flat-close, with error controlled by their meshes. -/
theorem exists_torusArcGenerated_restrict_paired_Ioo_dist_le (basis : LatticeBasis) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∀ {J : Type} [Fintype J] (x y : Plane) {a b c d : Torus basis}
      (γ : Path a b) (η : Path c d) (hx : (x : Torus basis) = a) (hy : (y : Torus basis) = c)
      {K L : ℝ≥0}, LipschitzWith K γ → LipschitzWith L η → Injective γ → Injective η →
      ∀ (l r p q : J → I), (∀ j, l j ≤ r j) → (∀ j, p j ≤ q j) →
      Pairwise (Disjoint on fun j => Ioo (l j) (r j)) →
      Pairwise (Disjoint on fun j => Ioo (p j) (q j)) →
      ∀ {δ : ℝ}, 0 ≤ δ → (K : ℝ) * δ < ρ → (L : ℝ) * δ < ρ →
      (∀ j, dist (l j) (r j) ≤ δ) → (∀ j, dist (p j) (q j) ≤ δ) →
      (∀ j, (γ (l j) = η (p j) ∧ γ (r j) = η (q j)) ∨
        (γ (l j) = η (q j) ∧ γ (r j) = η (p j))) →
      ∃ U V : torusArcGeneratedOneChains basis,
        U.val = (torusPathVectorMeasure x γ hx).restrict (γ '' (⋃ j, Ioo (l j) (r j))) ∧
        V.val = (torusPathVectorMeasure y η hy).restrict (η '' (⋃ j, Ioo (p j) (q j))) ∧
        dist (torusArcGeneratedInAmbientCompletion basis U) (torusArcGeneratedInAmbientCompletion basis V) ≤
          (K : ℝ) ^ 2 * δ / 4 + (L : ℝ) ^ 2 * δ / 4 := by
  obtain ⟨ρ, hρ, hEq⟩ := exists_eq_torusPolyhedralModTwoSegment_of_same_unordered_endpoints basis
  refine ⟨ρ, hρ, ?_⟩
  intro J _ x y a b c d γ η hx hy K L hγ hη hγInj hηInj l r p q
    hOrder hOrder' hDis hDis' δ hδ hKδ hLδ hMesh hMesh' hEnds
  let F := liftTorusPath basis x γ hx
  let G := liftTorusPath basis y η hy
  let P (u v : Plane) : TorusAmbientFlatChains basis :=
    torusPolyhedralOneChainModTwo basis (torusPolyhedralSegment basis u v)
  let A := torusArcGeneratedInAmbientCompletion basis
  obtain ⟨U, hU, hUdist⟩ := exists_torusArcGenerated_restrict_disjoint_Ioo_close_chords_of_mesh
    x γ hx hγ hγInj l r hOrder hDis hδ hMesh
  obtain ⟨V, hV, hVdist⟩ := exists_torusArcGenerated_restrict_disjoint_Ioo_close_chords_of_mesh
    y η hy hη hηInj p q hOrder' hDis' hδ hMesh'
  have hPair (j : J) : P (F (l j)) (F (r j)) = P (G (p j)) (G (q j)) := by
    apply hEq
    · exact ((lipschitzWith_liftTorusPath basis x γ hx hγ).dist_le_mul _ _).trans_lt
        ((mul_le_mul_of_nonneg_left (hMesh j) K.coe_nonneg).trans_lt hKδ)
    · exact ((lipschitzWith_liftTorusPath basis y η hy hη).dist_le_mul _ _).trans_lt
        ((mul_le_mul_of_nonneg_left (hMesh' j) L.coe_nonneg).trans_lt hLδ)
    · simp only [F, G, congrFun (liftTorusPath_lifts basis x γ hx),
        congrFun (liftTorusPath_lifts basis y η hy)]
      exact hEnds j
  change dist (A U) (∑ j, P (F (l j)) (F (r j))) ≤ _ at hUdist
  change dist (A V) (∑ j, P (G (p j)) (G (q j))) ≤ _ at hVdist
  have hSum : (∑ j, P (F (l j)) (F (r j))) = ∑ j, P (G (p j)) (G (q j)) :=
    Finset.sum_congr rfl (fun j _ => hPair j)
  rw [hSum] at hUdist
  refine ⟨U, V, hU, hV, (dist_triangle (A U) (∑ j, P (G (p j)) (G (q j))) (A V)).trans ?_⟩
  rw [dist_comm _ (A V)]
  exact add_le_add hUdist hVdist

end MinMax.FlatTorus
