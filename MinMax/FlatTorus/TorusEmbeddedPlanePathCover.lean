import MinMax.FlatTorus.TorusRectifiableCarrierChains

/-! # Embedded torus arcs covering a projected Lipschitz plane graph -/

namespace MinMax.FlatTorus

open Function Metric Set unitInterval
open scoped ENNReal

variable {basis : LatticeBasis}

/-- An injective real-parametrized Lipschitz plane curve projects into a
countable union of embedded torus arcs. Each arc is a short parameter interval. -/
theorem exists_embeddedTorusArc_cover_of_injective_lipschitz_plane_curve
    (basis : LatticeBasis) {g : ℝ → Plane} {K : NNReal} (hg : LipschitzWith K g)
    (hInj : Injective g) :
    ∃ α : ℤ → EmbeddedTorusArc basis,
      range (fun t => (g t : Torus basis)) ⊆ ⋃ n, range (α n).path := by
  obtain ⟨R, hR, hIso⟩ := exists_torusProjection_edist_eq_of_lt basis
  let D := (K : ℝ) + 1
  have hD : 0 < D := add_pos_of_nonneg_of_pos K.coe_nonneg zero_lt_one
  let δ := R / D
  have hδ : 0 < δ := div_pos hR hD
  let Δ : NNReal := ⟨δ, hδ.le⟩
  let τ (n : ℤ) (u : I) := ((n : ℝ) + (u : ℝ)) * δ
  have hτ (n : ℤ) : LipschitzWith Δ (τ n) := by
    apply LipschitzWith.of_dist_le_mul
    intro u v
    rw [Real.dist_eq, Subtype.dist_eq, Real.dist_eq]
    change |((n : ℝ) + (u : ℝ)) * δ - ((n : ℝ) + (v : ℝ)) * δ| ≤ δ * |(u : ℝ) - v|
    rw [show ((n : ℝ) + (u : ℝ)) * δ - ((n : ℝ) + (v : ℝ)) * δ =
      δ * ((u : ℝ) - v) by ring, abs_mul, abs_of_pos hδ]
  let π (p : Plane) := (p : Torus basis)
  let q (n : ℤ) := π ∘ g ∘ τ n
  have hQ (n : ℤ) : LipschitzWith (K * Δ) (q n) := by
    simpa only [one_mul] using (lipschitzWith_torusProjection basis).comp (hg.comp (hτ n))
  have hSmall (n : ℤ) (u v : I) : dist (g (τ n u)) (g (τ n v)) < R := by
    have hUnit : dist u v ≤ 1 := by
      rw [Subtype.dist_eq, Real.dist_eq, abs_le]
      exact ⟨by linarith [u.property.1, v.property.2], by linarith [u.property.2, v.property.1]⟩
    calc
      dist (g (τ n u)) (g (τ n v)) ≤ (K : ℝ) * dist (τ n u) (τ n v) := hg.dist_le_mul _ _
      _ ≤ (K : ℝ) * (δ * dist u v) := mul_le_mul_of_nonneg_left ((hτ n).dist_le_mul u v) K.coe_nonneg
      _ ≤ (K : ℝ) * δ := by
        have h := mul_le_mul_of_nonneg_left hUnit hδ.le
        rw [mul_one] at h
        exact mul_le_mul_of_nonneg_left h K.coe_nonneg
      _ < D * δ := mul_lt_mul_of_pos_right (lt_add_of_pos_right _ zero_lt_one) hδ
      _ = R := by dsimp only [δ]; field_simp
  have hInjQ (n : ℤ) : Injective (q n) := by
    intro u v huv
    have h := hIso (g (τ n u)) (g (τ n v)) (hSmall n u v)
    change edist (q n u) (q n v) = _ at h
    rw [huv, edist_self] at h
    have hEq := hInj (edist_eq_zero.mp h.symm)
    apply Subtype.ext
    exact add_left_cancel (mul_right_cancel₀ hδ.ne' hEq)
  let α (n : ℤ) : EmbeddedTorusArc basis := {
    source := q n 0
    target := q n 1
    path := ⟨⟨q n, (hQ n).continuous⟩, rfl, rfl⟩
    initialLift := g (τ n 0)
    projects := rfl
    lipConstant := K * Δ
    lipschitz := hQ n
    injective := hInjQ n
  }
  refine ⟨α, ?_⟩
  rintro _ ⟨t, rfl⟩
  let n := ⌊t / δ⌋
  let u : I := ⟨t / δ - n,
    ⟨sub_nonneg.mpr (Int.floor_le _), by linarith [Int.lt_floor_add_one (t / δ)]⟩⟩
  have ht : τ n u = t := by
    change ((n : ℝ) + (t / δ - n)) * δ = t
    rw [show (n : ℝ) + (t / δ - n) = t / δ by ring, div_mul_cancel₀ _ hδ.ne']
  exact mem_iUnion.mpr ⟨n, u, congrArg (fun x => (g x : Torus basis)) ht⟩

end MinMax.FlatTorus
