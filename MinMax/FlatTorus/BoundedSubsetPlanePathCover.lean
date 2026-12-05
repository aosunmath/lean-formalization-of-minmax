import MinMax.FlatTorus.TorusRectifiableCarrierAlgebra
import MinMax.FlatTorus.TorusRectifiableLipschitzCover

/-!
# Rectifiable covers from bounded planar parameter subsets

A Lipschitz map defined only on a bounded subset of the real line is extended
coordinate by coordinate by the McShane theorem, then reparametrized as a path
on the unit interval.  Its projected image in any flat torus is therefore
covered, up to zero Hausdorff length, by countably many embedded Lipschitz arcs.

## Main results

* `exists_coordinatewise_lipschitz_plane_extension` constructs the explicit
  two-coordinate extension.
* `exists_lipschitz_planePath_cover_image_of_bounded` packages the extension as
  a unit-interval plane path whose range contains the prescribed subset image.
* `torusArcRectifiableCarrier_image_of_lipschitzOn_bounded` obtains the embedded
  torus-arc cover.
* `exists_embeddedTorusArc_cover_image_of_lipschitzOn_bounded` states the
  resulting Hausdorff-null remainder explicitly.
-/

namespace MinMax.FlatTorus

open Function MeasureTheory Metric Set unitInterval
open scoped ENNReal NNReal

/-- Extending the two real coordinates separately gives a plane-valued
Lipschitz extension.  The factor two is the triangle-inequality bound for the
sum of the two coordinate-axis extensions. -/
theorem exists_coordinatewise_lipschitz_plane_extension
    (f : ℝ → Plane) {S : Set ℝ} {K : NNReal} (hf : LipschitzOnWith K f S) :
    ∃ F : ℝ → Plane, LipschitzWith (K + K) F ∧ EqOn f F S := by
  have hCoord (i : Fin 2) : LipschitzOnWith K (fun t => f t i) S := by
    apply LipschitzOnWith.of_dist_le_mul
    intro x hx y hy
    exact (PiLp.dist_apply_le (f x) (f y) i).trans (hf.dist_le_mul x hx y hy)
  choose g hg hEq using fun i => (hCoord i).extend_real
  let F : ℝ → Plane := fun t =>
    EuclideanSpace.single 0 (g 0 t) + EuclideanSpace.single 1 (g 1 t)
  have hSingle (i : Fin 2) :
      LipschitzWith K (fun t => EuclideanSpace.single i (g i t)) := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    rw [PiLp.dist_single_same 2 (fun _ : Fin 2 => ℝ)]
    exact (hg i).dist_le_mul x y
  refine ⟨F, (hSingle 0).add (hSingle 1), ?_⟩
  intro t ht
  ext i
  fin_cases i <;> simp [F, ← hEq _ ht]

/-- A Lipschitz map on a subset of a nondegenerate bounded interval extends to
a Lipschitz plane path whose range contains the original subset image. -/
theorem exists_lipschitz_planePath_cover_image_of_bounded
    (f : ℝ → Plane) {S : Set ℝ} {a b : ℝ} {K : NNReal}
    (hS : S ⊆ Icc a b) (hab : a < b) (hf : LipschitzOnWith K f S) :
    ∃ F : C(I, Plane), ∃ L : NNReal,
      LipschitzWith L F ∧ f '' S ⊆ range F := by
  obtain ⟨g, hg, hEq⟩ := exists_coordinatewise_lipschitz_plane_extension f hf
  let Δ : NNReal := ⟨b - a, sub_nonneg.mpr hab.le⟩
  let τ (u : I) : ℝ := a + (b - a) * (u : ℝ)
  have hτ : LipschitzWith Δ τ := by
    apply LipschitzWith.of_dist_le_mul
    intro u v
    rw [Real.dist_eq, Subtype.dist_eq, Real.dist_eq]
    change |a + (b - a) * (u : ℝ) - (a + (b - a) * (v : ℝ))| ≤
      (b - a) * |(u : ℝ) - (v : ℝ)|
    rw [show a + (b - a) * (u : ℝ) - (a + (b - a) * (v : ℝ)) =
      (b - a) * ((u : ℝ) - (v : ℝ)) by ring, abs_mul, abs_of_pos (sub_pos.mpr hab)]
  let F : C(I, Plane) := ⟨g ∘ τ, (hg.comp hτ).continuous⟩
  refine ⟨F, (K + K) * Δ, hg.comp hτ, ?_⟩
  rintro _ ⟨t, ht, rfl⟩
  have htI := hS ht
  let u : I := ⟨(t - a) / (b - a), by
    constructor
    · exact div_nonneg (sub_nonneg.mpr htI.1) (sub_nonneg.mpr hab.le)
    · exact (div_le_one (sub_pos.mpr hab)).mpr (by linarith [htI.2])⟩
  refine ⟨u, ?_⟩
  change g (τ u) = f t
  have hτu : τ u = t := by
    change a + (b - a) * ((t - a) / (b - a)) = t
    rw [mul_div_cancel₀ (t - a) (sub_ne_zero.mpr hab.ne')]
    ring
  rw [hτu, ← hEq ht]

/-- The image of a bounded parameter subset under a planar Lipschitz map is an
arc-rectifiable carrier after projection to any flat torus.  In particular,
the conclusion includes an explicit countable embedded-arc cover with a
Hausdorff-length-null remainder. -/
theorem torusArcRectifiableCarrier_image_of_lipschitzOn_bounded
    (basis : LatticeBasis) (f : ℝ → Plane) {S : Set ℝ} {a b : ℝ} {K : NNReal}
    (hS : S ⊆ Icc a b) (hab : a < b) (hf : LipschitzOnWith K f S) :
    TorusArcRectifiableCarrier ((fun t => (f t : Torus basis)) '' S) := by
  obtain ⟨F, L, hF, hSub⟩ :=
    exists_lipschitz_planePath_cover_image_of_bounded f hS hab hf
  let γ : C(I, Torus basis) :=
    ⟨fun u => (F u : Torus basis),
      (lipschitzWith_torusProjection basis).continuous.comp F.continuous⟩
  let p : Path (γ 0) (γ 1) := ⟨γ, rfl, rfl⟩
  have hp : LipschitzWith L p := by
    change LipschitzWith L ((fun x : Plane => (x : Torus basis)) ∘ F)
    simpa only [one_mul] using (lipschitzWith_torusProjection basis).comp hF
  apply (torusArcRectifiableCarrier_range_of_lipschitzPath p hp).mono
  rintro _ ⟨t, ht, rfl⟩
  obtain ⟨u, hu⟩ := hSub ⟨t, ht, rfl⟩
  refine ⟨u, ?_⟩
  exact congrArg (fun x : Plane => (x : Torus basis)) hu

/-- Explicit form of
`torusArcRectifiableCarrier_image_of_lipschitzOn_bounded`: the uncovered part
of the projected subset image has zero one-dimensional Hausdorff measure. -/
theorem exists_embeddedTorusArc_cover_image_of_lipschitzOn_bounded
    (basis : LatticeBasis) (f : ℝ → Plane) {S : Set ℝ} {a b : ℝ} {K : NNReal}
    (hS : S ⊆ Icc a b) (hab : a < b) (hf : LipschitzOnWith K f S) :
    ∃ α : ℕ → EmbeddedTorusArc basis,
      (μH[1] : Measure (Torus basis))
        (((fun t => (f t : Torus basis)) '' S) \ ⋃ n, range (α n).path) = 0 := by
  simpa only [TorusArcRectifiableCarrier] using
    torusArcRectifiableCarrier_image_of_lipschitzOn_bounded basis f hS hab hf

end MinMax.FlatTorus
