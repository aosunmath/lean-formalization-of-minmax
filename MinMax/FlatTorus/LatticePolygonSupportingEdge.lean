import MinMax.FlatTorus.Perimeter
import Mathlib.Order.Filter.Finite
import Mathlib.Topology.Connected.Clopen

/-!
# A supporting edge of a nonsingleton lattice polygon

If every direction uniquely exposed a generator, the exposed generator
would be locally constant as the direction rotates. Connectedness would
make the same generator extremal in every direction, forcing all the
generators to agree.
-/

namespace MinMax.FlatTorus.LatticePolygon

open Filter Set Topology
open scoped InnerProductSpace

variable {basis : LatticeBasis}

private theorem direction_add_pi (θ : ℝ) : direction (θ + Real.pi) = -direction θ := by
  ext i
  fin_cases i <;> simp [direction, Real.cos_add_pi, Real.sin_add_pi]

theorem norm_direction_eq_one (θ : ℝ) : ‖direction θ‖ = 1 := by
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]
  simp [direction, Real.norm_eq_abs, sq_abs, Real.cos_sq_add_sin_sq]

/-- A nonsingleton lattice polygon has two distinct lattice generators on
one of its supporting lines. -/
theorem exists_distinct_generators_on_support (points : Finset (lattice basis))
    (hP : ∃ a ∈ points, ∃ b ∈ points, a ≠ b) :
    ∃ (θ : ℝ) (a b : lattice basis), a ∈ points ∧ b ∈ points ∧ a ≠ b ∧
      ⟪direction θ, (a : Plane)⟫_ℝ = ⟪direction θ, (b : Plane)⟫_ℝ ∧
      ∀ w ∈ points, ⟪direction θ, (w : Plane)⟫_ℝ ≤ ⟪direction θ, (a : Plane)⟫_ℝ := by
  classical
  have hNonempty : points.Nonempty := by obtain ⟨a, ha, _⟩ := hP; exact ⟨a, ha⟩
  let Smax (θ : ℝ) := points.sup' hNonempty fun z : lattice basis => ⟪direction θ, (z : Plane)⟫_ℝ
  have hLe (θ : ℝ) {z : lattice basis} (hz : z ∈ points) : ⟪direction θ, (z : Plane)⟫_ℝ ≤ Smax θ :=
    Finset.le_sup' (fun z : lattice basis => ⟪direction θ, (z : Plane)⟫_ℝ) hz
  by_contra hContra
  have hUnique (θ : ℝ) {a b : lattice basis} (ha : a ∈ points) (hb : b ∈ points)
      (hA : Smax θ = ⟪direction θ, (a : Plane)⟫_ℝ)
      (hB : Smax θ = ⟪direction θ, (b : Plane)⟫_ℝ) : a = b := by
    by_contra hne
    exact hContra ⟨θ, a, b, ha, hb, hne, hA.symm.trans hB, fun w hw => (hLe θ hw).trans_eq hA⟩
  have hChoice (θ : ℝ) : ∃ z ∈ points, Smax θ = ⟪direction θ, (z : Plane)⟫_ℝ :=
    Finset.exists_mem_eq_sup' hNonempty _
  choose v hv hV using hChoice
  have hLocal (θ : ℝ) : ∀ᶠ t in 𝓝 θ, v t = v θ := by
    have hStrict : ∀ᶠ t in 𝓝 θ, ∀ w ∈ points.erase (v θ),
        ⟪direction t, (w : Plane)⟫_ℝ < ⟪direction t, (v θ : Plane)⟫_ℝ := by
      apply (eventually_all_finset _).mpr
      intro w hw
      obtain ⟨hne, hw⟩ := Finset.mem_erase.mp hw
      have hwLe := hLe θ hw
      rw [hV θ] at hwLe
      have hlt : ⟪direction θ, (w : Plane)⟫_ℝ < ⟪direction θ, (v θ : Plane)⟫_ℝ :=
        lt_of_le_of_ne hwLe fun he => hne (hUnique θ hw (hv θ) ((hV θ).trans he.symm) (hV θ))
      exact (continuous_direction.inner continuous_const).continuousAt.eventually_lt
        (continuous_direction.inner continuous_const).continuousAt hlt
    filter_upwards [hStrict] with t ht
    by_contra hne
    have hLt := ht (v t) (Finset.mem_erase.mpr ⟨hne, hv t⟩)
    have hvLe := hLe t (hv θ)
    rw [hV t] at hvLe
    exact hLt.not_ge hvLe
  let S : Set ℝ := {θ | v θ = v 0}
  have hOpen : IsOpen S := isOpen_iff_mem_nhds.mpr fun θ hθ =>
    (hLocal θ).mono fun t ht => ht.trans hθ
  have hClosed : IsClosed S := by
    apply isOpen_compl_iff.mp
    apply isOpen_iff_mem_nhds.mpr
    intro θ hθ
    exact (hLocal θ).mono fun t ht he => hθ (ht.symm.trans he)
  have hS : S = univ := IsClopen.eq_univ ⟨hClosed, hOpen⟩ ⟨0, rfl⟩
  have hConst (θ : ℝ) : v θ = v 0 := by
    change θ ∈ S
    rw [hS]
    exact mem_univ _
  have hInner (θ : ℝ) (w : lattice basis) (hw : w ∈ points) :
      ⟪direction θ, (w : Plane)⟫_ℝ = ⟪direction θ, (v 0 : Plane)⟫_ℝ := by
    have hMax (t : ℝ) := hLe t hw
    have h₁ := hMax θ
    have h₂ := hMax (θ + Real.pi)
    rw [hV θ, hConst θ] at h₁
    rw [hV (θ + Real.pi), hConst (θ + Real.pi), direction_add_pi, inner_neg_left, inner_neg_left] at h₂
    exact le_antisymm h₁ (neg_le_neg_iff.mp h₂)
  obtain ⟨a, ha, b, hb, hne⟩ := hP
  apply hne
  apply Subtype.ext
  have h₀ := (hInner 0 a ha).trans (hInner 0 b hb).symm
  have h₁ := (hInner (Real.pi / 2) a ha).trans (hInner (Real.pi / 2) b hb).symm
  ext i
  fin_cases i
  · simpa [direction, PiLp.inner_apply, Fin.sum_univ_two] using h₀
  · simpa [direction, PiLp.inner_apply, Fin.sum_univ_two] using h₁

end MinMax.FlatTorus.LatticePolygon
