import MinMax.FlatTorus.QuotientDensitySpectrum
import MinMax.FlatTorus.QuotientPolygonCompetitors
import MinMax.FlatTorus.TrivialAffineSpectrum
import MinMax.FlatTorus.PolygonWidthRigidity
import MinMax.VolumeSpectrum.ProjectiveSignedSimplexRealization

/-! # Exact cubical density widths for flat tori and their affine quotients -/

namespace MinMax.FlatTorus

open scoped ENNReal

namespace AffineTorusAction

variable {G : Type*} [Group G] [Fintype G] {basis : LatticeBasis} (A : AffineTorusAction G basis)

/-- The width in the quotient density model equals the normalized polygon
minimum. The index `n` represents the positive sweepout degree `n + 1`. -/
theorem quotientDensityWidth_eq_quotientPolygonWidth
    (hEffective : ∀ g : G, A.linear g = 1 → A.translation g = 0 → g = 1) (n : ℕ) :
    letI := A.frequencyMulAction
    A.quotientDensityWidth n = quotientPolygonWidth A.frequencyPhase (n + 1) :=
  A.quotientDensityWidth_eq_quotientPolygonWidth_of_projective (ProjectiveSignedSimplex.parameterComplex (n + 1)) n
    (ProjectiveSignedSimplex.parameterComplexHomeomorph (n + 1)) hEffective

/-- A Fourier sweepout on the finite cubical projective parameter realizes
the width in the effective affine quotient density model. -/
theorem exists_quotientDensitySweepout_eq_quotientDensityWidth
    (hEffective : ∀ g : G, A.linear g = 1 → A.translation g = 0 → g = 1) (n : ℕ) :
    ∃ s : A.QuotientDensitySweepout (ProjectiveSignedSimplex.parameterComplex (n + 1)) n,
      s.maxMass A = A.quotientDensityWidth n := by
  classical
  let _ := A.frequencyMulAction
  obtain ⟨P, hP, _, hW⟩ := A.exists_quotientPolygonWidth_compatible_minimizer_at_index (n + 1)
  obtain ⟨s, hs⟩ := A.exists_quotientDensitySweepout_fourier (ProjectiveSignedSimplex.parameterComplex (n + 1)) n
    (ProjectiveSignedSimplex.parameterComplexHomeomorph (n + 1)) P hP
  refine ⟨s, le_antisymm ?_ (A.quotientDensityWidth_le s)⟩
  rw [A.quotientDensityWidth_eq_quotientPolygonWidth hEffective, hW]
  exact hs

end AffineTorusAction

/-- The torus density width with the manuscript's positive degree convention,
and value zero at degree zero. -/
noncomputable def torusDensityWidth (basis : LatticeBasis) : ℕ → ℝ≥0∞
  | 0 => 0
  | n + 1 => (AffineTorusAction.trivialAction basis).quotientDensityWidth n

set_option maxHeartbeats 750000 in
theorem torusDensityWidth_eq_polygonWidth (basis : LatticeBasis) (p : ℕ) :
    torusDensityWidth basis p = polygonWidth basis p := by
  cases p with
  | zero =>
    let P := LatticePolygon.ofSegment (0 : lattice basis)
    have hP : 1 ≤ P.latticePointCount := by
      simpa using P.card_add_one_le_latticePointCount ∅ (by simp) (by simp)
    have hW : polygonWidth basis 0 ≤ P.halfPerimeter :=
      iInf_le (fun Q : {Q : LatticePolygon basis // 1 ≤ Q.latticePointCount} => Q.val.halfPerimeter) ⟨P, hP⟩
    have hZero : P.halfPerimeter = 0 := by simp [P, LatticePolygon.halfPerimeter_ofSegment]
    exact (le_antisymm (hW.trans_eq hZero) zero_le).symm
  | succ n =>
    exact ((AffineTorusAction.trivialAction basis).quotientDensityWidth_eq_quotientPolygonWidth
      (AffineTorusAction.trivialAction_effective basis) n).trans (AffineTorusAction.quotientPolygonWidth_trivialAction basis (n + 1))

/-- The positive torus density widths occur in consecutive pairs. -/
theorem torusDensityWidth_pairs (basis : LatticeBasis) (k : ℕ) :
    torusDensityWidth basis (2 * k + 1) = torusDensityWidth basis (2 * k + 2) := by
  simpa only [torusDensityWidth_eq_polygonWidth] using polygonWidth_pairs basis k

/-- The torus density widths determine the flat torus up to isometry. -/
theorem nonempty_torusIsometry_of_torusDensityWidth_eq {basis₁ basis₂ : LatticeBasis}
    (he : ∀ p : ℕ, torusDensityWidth basis₁ p = torusDensityWidth basis₂ p) :
    Nonempty (Torus basis₁ ≃ᵢ Torus basis₂) :=
  nonempty_torusIsometry_of_polygonWidth_eq fun p => by simpa only [torusDensityWidth_eq_polygonWidth] using he p

end MinMax.FlatTorus
