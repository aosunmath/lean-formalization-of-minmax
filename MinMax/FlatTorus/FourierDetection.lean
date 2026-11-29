import MinMax.FlatTorus.QuotientFilling
import MinMax.VolumeSpectrum.ProjectiveChambers

/-!
# Cup-power detection for the Fourier complement covers

On the torus and on a finite affine quotient, the Fourier parameter
families detect the corresponding power of the complement-cover class
in singular cohomology with mod-two coefficients.
-/

namespace MinMax.FlatTorus

open MeasureTheory ProjectiveSignSimplices Set

variable {basis : LatticeBasis}

/-- At the lattice-point threshold the projective Fourier family detects
the complement-cover power of degree `n + 1`. -/
theorem LatticePolygon.exists_fourierFilling_detects_coverPower
    (P : LatticePolygon basis) {n : ℕ} (hn : n + 2 ≤ P.latticePointCount) :
    ∃ (hμ : latticeArea basis univ ≠ 0)
      (b : C(EquivariantSphere.AntipodalQuotient (ParameterSpace (n + 1)),
        IndicatorFilling.ComplementQuotient (latticeArea basis))),
      DetectsCoverPower (IndicatorFilling.isAddQuotientCoveringMap_project (latticeArea basis) hμ) n b := by
  have hμ : latticeArea basis univ ≠ 0 := by
    rw [latticeArea_univ, ENNReal.ofReal_ne_zero_iff]
    exact abs_pos.mpr (signedLatticeArea_ne_zero basis)
  obtain ⟨_, _, b, e, he, _⟩ := P.exists_fourierFilling_projective_pullback (p := n + 1) hn
  exact ⟨hμ, b,
    edgePower_detected_of_projective_pullback
      (IndicatorFilling.isAddQuotientCoveringMap_project (latticeArea basis) hμ) n b e he⟩

variable {G : Type*} [Group G]

/-- The quotient Fourier family detects the complement-cover power at the
compatible orbit threshold. -/
theorem AffineTorusAction.exists_affineQuotientFourierFilling_detects_coverPower
    (A : AffineTorusAction G basis) [Fintype G]
    (P : @InvariantPolygon G basis _ A.frequencyMulAction) {n : ℕ}
    (hn : letI := A.frequencyMulAction; n + 2 ≤ P.orbitCount A.frequencyPhase) :
    letI := A.torusMulAction
    let μ := torusOrbitArea G basis
    ∃ (hμ : μ univ ≠ 0)
      (b : C(EquivariantSphere.AntipodalQuotient (ParameterSpace (n + 1)),
        IndicatorFilling.ComplementQuotient μ)),
      DetectsCoverPower (IndicatorFilling.isAddQuotientCoveringMap_project μ hμ) n b := by
  let := A.torusMulAction
  let μ := torusOrbitArea G basis
  have hμ : μ univ ≠ 0 := by
    change torusOrbitArea G basis univ ≠ 0
    rw [torusOrbitArea_univ, ENNReal.ofReal_ne_zero_iff]
    exact div_pos (abs_pos.mpr (signedLatticeArea_ne_zero basis))
      (Nat.cast_pos.mpr (Nat.card_pos (α := G)))
  obtain ⟨_, _, b, e, he, _⟩ :=
    A.exists_affineQuotientFourierFilling_projective_pullback P (p := n + 1) hn
  exact ⟨hμ, b, edgePower_detected_of_projective_pullback
    (IndicatorFilling.isAddQuotientCoveringMap_project μ hμ) n b e he⟩

end MinMax.FlatTorus
