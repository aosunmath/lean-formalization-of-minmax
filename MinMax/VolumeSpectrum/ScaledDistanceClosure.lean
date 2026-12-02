import Mathlib.Topology.MetricSpace.Antilipschitz
import Mathlib.Topology.MetricSpace.Lipschitz
import Mathlib.Topology.Algebra.Ring.Real

/-!
# Scaled distance identities on closures

This module extends an exact scaled distance identity from a subset to its closure. For a
positive scale between complete metric spaces, it then identifies the restricted map as a
closed embedding and identifies its image with the closure of the original image.
-/

namespace MinMax

open Set Topology
open scoped NNReal

variable {X Y : Type*} {f : X → Y} {S : Set X} {d : ℝ}

/-- A scaled distance identity for a continuous map extends from a subset to its closure. -/
theorem dist_eq_mul_dist_on_closure [PseudoMetricSpace X] [PseudoMetricSpace Y]
    (hf : Continuous f)
    (h : ∀ ⦃x⦄, x ∈ S → ∀ ⦃y⦄, y ∈ S → dist (f x) (f y) = d * dist x y) :
    ∀ ⦃x⦄, x ∈ closure S → ∀ ⦃y⦄, y ∈ closure S →
      dist (f x) (f y) = d * dist x y := by
  let E : Set (X × X) := {p | dist (f p.1) (f p.2) = d * dist p.1 p.2}
  have hE : IsClosed E := by
    exact isClosed_eq ((hf.comp continuous_fst).dist (hf.comp continuous_snd))
      (continuous_const.mul (continuous_fst.dist continuous_snd))
  have hSS : S ×ˢ S ⊆ E := by
    rintro ⟨x, y⟩ ⟨hx, hy⟩
    exact h hx hy
  intro x hx y hy
  have hxy : (x, y) ∈ closure (S ×ˢ S) := by
    rw [closure_prod_eq]
    exact ⟨hx, hy⟩
  exact closure_minimal hSS hE hxy

/-- A continuous positive rescaling of distance on a subset restricts to a closed embedding
on its closure when the domain is complete. -/
theorem isClosedEmbedding_restrict_closure_of_dist_eq_mul [MetricSpace X] [MetricSpace Y]
    [CompleteSpace X] (hf : Continuous f) (hd : 0 < d)
    (h : ∀ ⦃x⦄, x ∈ S → ∀ ⦃y⦄, y ∈ S → dist (f x) (f y) = d * dist x y) :
    IsClosedEmbedding (fun x : closure S => f x) := by
  let D : ℝ≥0 := ⟨d, hd.le⟩
  let F : closure S → Y := fun x => f x
  have hdist (x y : closure S) : dist (F x) (F y) = d * dist x y :=
    dist_eq_mul_dist_on_closure hf h x.2 y.2
  have hLip : LipschitzWith D F := LipschitzWith.of_dist_le_mul fun x y => (hdist x y).le
  have hAnti : AntilipschitzWith D⁻¹ F := by
    apply AntilipschitzWith.of_le_mul_dist
    intro x y
    change dist x y ≤ d⁻¹ * dist (F x) (F y)
    rw [hdist, ← mul_assoc, inv_mul_cancel₀ hd.ne', one_mul]
  let _ : CompleteSpace (closure S) := isClosed_closure.completeSpace_coe
  exact hAnti.isClosedEmbedding hLip.uniformContinuous

/-- Under a positive scaled distance identity, the image of the closure is exactly the closure
of the image. -/
theorem image_closure_eq_closure_image_of_dist_eq_mul [MetricSpace X] [MetricSpace Y]
    [CompleteSpace X] (hf : Continuous f) (hd : 0 < d)
    (h : ∀ ⦃x⦄, x ∈ S → ∀ ⦃y⦄, y ∈ S → dist (f x) (f y) = d * dist x y) :
    f '' closure S = closure (f '' S) := by
  have hEmbedding := isClosedEmbedding_restrict_closure_of_dist_eq_mul hf hd h
  have hClosed : IsClosed (f '' closure S) := by
    rw [show f '' closure S = range (fun x : closure S => f x) by
      ext y
      constructor
      · rintro ⟨x, hx, rfl⟩
        exact ⟨⟨x, hx⟩, rfl⟩
      · rintro ⟨x, rfl⟩
        exact ⟨x, x.2, rfl⟩]
    exact hEmbedding.isClosed_range
  exact Subset.antisymm (image_closure_subset_closure_image hf)
    (closure_minimal (image_mono subset_closure) hClosed)

end MinMax
