import MinMax.FlatTorus.LipschitzPathGraphCover
import MinMax.FlatTorus.PlanarLipschitzGraph
import MinMax.FlatTorus.TorusEmbeddedPlanePathCover

/-! # Recovering embedded arcs from all nonzero-speed points of a plane path -/

namespace MinMax.FlatTorus

open Function Set unitInterval
open scoped NNReal

/-- The projected nonzero-speed points of any Lipschitz plane path lie
in a countable union of embedded Lipschitz torus arcs. -/
theorem exists_embeddedTorusArc_cover_of_nonzero_planePathVelocity (basis : LatticeBasis)
    (F : C(I, Plane)) {K : NNReal} (hF : LipschitzWith K F) :
    ∃ α : ℕ → EmbeddedTorusArc basis,
      ∀ t : ℝ, planePathVelocity F t ≠ 0 → (pathExtension F t : Torus basis) ∈ ⋃ n, range (α n).path := by
  let coordinate (i : Fin 2) : Plane →L[ℝ] ℝ := PiLp.proj 2 (fun _ : Fin 2 => ℝ) i
  let f (i : Fin 2) (t : ℝ) := pathExtension F t i
  have hLip (i : Fin 2) : LipschitzWith (‖coordinate i‖₊ * K) (f i) :=
    (coordinate i).lipschitzWith.comp (lipschitzWith_pathExtension hF)
  obtain ⟨g₀, hG₀, hCov₀⟩ := exists_countable_lipschitz_graph_cover_of_deriv_ne_zero (f 0) (f 1)
    _ (hLip 1)
  obtain ⟨g₁, hG₁, hCov₁⟩ := exists_countable_lipschitz_graph_cover_of_deriv_ne_zero (f 1) (f 0)
    _ (hLip 0)
  let J := ℕ × ℚ × ℚ
  let g (i : Fin 2) : J → ℝ → ℝ := if i = 0 then g₀ else g₁
  have hG (i : Fin 2) (j : J) : ∃ L : NNReal, LipschitzWith L (g i j) := by
    by_cases hi : i = 0
    · simpa only [g, ite_eq_left hi] using hG₀ j
    · simpa only [g, ite_eq_right hi] using hG₁ j
  have hCover (t : ℝ) (hNZ : planePathVelocity F t ≠ 0) :
      ∃ i j, pathExtension F t (1 - i) = g i j (pathExtension F t i) := by
    by_cases hx : deriv (f 0) t = 0
    · have hy : deriv (f 1) t ≠ 0 := by
        intro he
        apply hNZ
        ext i
        fin_cases i
        · exact hx
        · exact he
      obtain ⟨j, hj⟩ := hCov₁ t hy
      exact ⟨1, j, by simpa [g, f] using hj.symm⟩
    · obtain ⟨j, hj⟩ := hCov₀ t hx
      exact ⟨0, j, by simpa [g, f] using hj.symm⟩
  have hArc (i : Fin 2) (j : J) : ∃ α : ℤ → EmbeddedTorusArc basis,
      range (fun u => (planeGraphPoint i (g i j) u : Torus basis)) ⊆ ⋃ n, range (α n).path := by
    obtain ⟨L, hL⟩ := hG i j
    obtain ⟨_, hGraph⟩ := exists_lipschitzWith_planeGraphPoint i hL
    exact exists_embeddedTorusArc_cover_of_injective_lipschitz_plane_curve basis hGraph
      (injective_planeGraphPoint i (g i j))
  choose α hα using hArc
  obtain ⟨e, he⟩ := exists_surjective_nat (Fin 2 × J × ℤ)
  refine ⟨fun n => α (e n).1 (e n).2.1 (e n).2.2, fun t ht => ?_⟩
  obtain ⟨i, j, hGraph⟩ := hCover t ht
  have hIn : (pathExtension F t : Torus basis) ∈
      range (fun u => (planeGraphPoint i (g i j) u : Torus basis)) :=
    ⟨pathExtension F t i, congrArg (fun p : Plane => (p : Torus basis)) (planeGraphPoint_eq i (g i j) hGraph)⟩
  obtain ⟨n, hn⟩ := mem_iUnion.mp (hα i j hIn)
  obtain ⟨k, hk⟩ := he (i, j, n)
  refine mem_iUnion.mpr ⟨k, ?_⟩
  change (pathExtension F t : Torus basis) ∈ range (α (e k).1 (e k).2.1 (e k).2.2).path
  rw [hk]
  exact hn

/-- Every flat torus admits an embedded Lipschitz arc. -/
theorem nonempty_embeddedTorusArc (basis : LatticeBasis) : Nonempty (EmbeddedTorusArc basis) := by
  let g : ℝ → ℝ := fun _ => 0
  obtain ⟨_, hLip⟩ := exists_lipschitzWith_planeGraphPoint 0 (show LipschitzWith 0 g from LipschitzWith.const _)
  obtain ⟨α, _⟩ := exists_embeddedTorusArc_cover_of_injective_lipschitz_plane_curve basis
    hLip (injective_planeGraphPoint 0 g)
  exact ⟨α 0⟩

end MinMax.FlatTorus
