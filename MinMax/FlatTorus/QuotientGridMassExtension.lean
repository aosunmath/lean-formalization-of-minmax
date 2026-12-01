import MinMax.FlatTorus.QuotientControlledMassInterpolation
import MinMax.VolumeSpectrum.UnitGridComplexExtension

/-!
# Continuous quotient interpolation of fine cubical vertex data

The quotient mass contractions extend a mass-fine lattice labeling over
all skeleta of a finite unit-grid complex with controlled perimeter.
-/

namespace MinMax.FlatTorus.AffineTorusAction

open Metric

variable {G : Type*} [Group G] [Finite G] {basis : LatticeBasis} (A : AffineTorusAction G basis)

/-- Fine vertex data on a finite cubical complex extend continuously in
quotient mass, with an arbitrarily small normalized perimeter excess
over each face's lower vertex. -/
theorem exists_quotientMass_extension_of_fine_grid_uniform
    {ι : Type*} [DecidableEq ι]
    (hEffective : ∀ g : G, A.linear g = 1 → A.translation g = 0 → g = 1)
    (n : ℕ) {ε : ℝ} (hε : 0 < ε) :
    letI := A.torusMulAction
    letI := quotientIndicatorMassMetric (G := G) (basis := basis)
    ∃ δ > 0, ∀ (K : UnitGridComplex ι) (v : (ι → ℤ) → FinitePerimeterQuotientIndicatorClass G basis),
      (∀ f ∈ K.faces, ∀ i ∈ f.active, dist (v f.lower) (v (f.fixCoordinate i true).lower) ≤ δ) →
      ∃ F : C(K.skeleton n, FinitePerimeterQuotientIndicatorClass G basis),
        (∀ f (hf : f ∈ K.faces) (hDim : f.active.card = 0) (x : f.carrier),
          F ⟨x.val, K.carrier_subset_skeleton hf (hDim.trans_le (Nat.zero_le n)) x.property⟩ = v f.lower) ∧
        ∀ f (hf : f ∈ K.faces) (hDim : f.active.card ≤ n) (x : f.carrier),
          dist (v f.lower) (F ⟨x.val, K.carrier_subset_skeleton hf hDim x.property⟩) ≤ ε ∧
          quotientMassPerimeter (F ⟨x.val, K.carrier_subset_skeleton hf hDim x.property⟩) ≤
            quotientMassPerimeter (v f.lower) + ε := by
  let _ := A.torusMulAction
  let _ := quotientIndicatorMassMetric (G := G) (basis := basis)
  obtain ⟨δ, hδ, hExt⟩ := UnitGridComplex.exists_continuous_extension_of_small_grid_steps_uniform (ι := ι) quotientMassPerimeter
    (fun d _ hε => A.exists_quotientMass_ball_extension_near_anchor (V := Fin (d + 1) → ℝ) hEffective hε) n hε
  refine ⟨δ, hδ, fun K v hFine => hExt K (fun f => v f.lower) ?_⟩
  intro f hf i hi upper
  cases upper with
  | false =>
    have h : (f.fixCoordinate i false).lower = f.lower := by
      funext j
      simp [UnitGridFace.fixCoordinate]
    rw [h, dist_self]
    exact hδ.le
  | true => exact hFine f hf i hi

/-- Continuous realization on a given finite unit-grid complex. -/
theorem exists_quotientMass_extension_of_fine_grid
    {ι : Type*} [DecidableEq ι] (K : UnitGridComplex ι)
    (hEffective : ∀ g : G, A.linear g = 1 → A.translation g = 0 → g = 1)
    (n : ℕ) {ε : ℝ} (hε : 0 < ε) :
    letI := A.torusMulAction
    letI := quotientIndicatorMassMetric (G := G) (basis := basis)
    ∃ δ > 0, ∀ v : (ι → ℤ) → FinitePerimeterQuotientIndicatorClass G basis,
      (∀ f ∈ K.faces, ∀ i ∈ f.active, dist (v f.lower) (v (f.fixCoordinate i true).lower) ≤ δ) →
      ∃ F : C(K.skeleton n, FinitePerimeterQuotientIndicatorClass G basis),
        (∀ f (hf : f ∈ K.faces) (hDim : f.active.card = 0) (x : f.carrier),
          F ⟨x.val, K.carrier_subset_skeleton hf (hDim.trans_le (Nat.zero_le n)) x.property⟩ = v f.lower) ∧
        ∀ f (hf : f ∈ K.faces) (hDim : f.active.card ≤ n) (x : f.carrier),
          dist (v f.lower) (F ⟨x.val, K.carrier_subset_skeleton hf hDim x.property⟩) ≤ ε ∧
          quotientMassPerimeter (F ⟨x.val, K.carrier_subset_skeleton hf hDim x.property⟩) ≤
            quotientMassPerimeter (v f.lower) + ε := by
  let _ := A.torusMulAction
  let _ := quotientIndicatorMassMetric (G := G) (basis := basis)
  obtain ⟨δ, hδ, hExt⟩ := A.exists_quotientMass_extension_of_fine_grid_uniform (ι := ι) hEffective n hε
  exact ⟨δ, hδ, hExt K⟩

end MinMax.FlatTorus.AffineTorusAction
