import MinMax.FlatTorus.TorusLatticeSawtooth

/-!
# Affine heights of torus densities with prescribed winding

The linear height has integral monodromy. Adding it to the sawtooth
on the covering plane gives an integer, including on the seams of the
fundamental parallelogram.
-/

namespace MinMax.FlatTorus

open scoped InnerProductSpace

variable {basis : LatticeBasis}

/-- The transverse linear height in the winding direction `z`. -/
noncomputable def latticeHeight (z : lattice basis) : Plane →ₗ[ℝ] ℝ :=
  latticeOrientation basis • detInBasis basis (z : Plane)

/-- The affine lattice height uses the Euclidean determinant divided by
the unsigned area of a lattice cell. -/
theorem absArea_mul_latticeHeight (z : lattice basis) (w : Plane) :
    |signedLatticeArea basis| * latticeHeight z w = (z : Plane) 0 * w 1 - (z : Plane) 1 * w 0 := by
  rw [euclideanDet_eq_basisDet_mul basis]
  change |signedLatticeArea basis| * (signedLatticeArea basis / |signedLatticeArea basis| *
    detInBasis basis (z : Plane) w) = signedLatticeArea basis * detInBasis basis (z : Plane) w
  field_simp [abs_ne_zero.mpr (signedLatticeArea_ne_zero basis)]

theorem absArea_mul_latticeHeight_clockwiseQuarterTurn (z : lattice basis) (a : Plane) :
    |signedLatticeArea basis| * latticeHeight z (clockwiseQuarterTurn a) = -⟪a, (z : Plane)⟫_ℝ := by
  rw [absArea_mul_latticeHeight, PiLp.inner_apply, Fin.sum_univ_two]
  change (z : Plane) 0 * (-a 0) - (z : Plane) 1 * a 1 =
    -((z : Plane) 0 * a 0 + (z : Plane) 1 * a 1)
  ring

theorem latticeSawtoothFunction_eq_neg_latticeHeight (z : lattice basis) (q : Torus basis) :
    latticeSawtoothFunction basis (z : Plane) q = -latticeHeight z (torusFractionalLift basis q) := by
  simp only [latticeSawtoothFunction, latticeHeight, LinearMap.smul_apply, smul_eq_mul, detInBasis_apply]
  ring

theorem latticeHeight_apply_lattice (z w : lattice basis) :
    ∃ n : ℤ, latticeHeight z (w : Plane) = n := by
  have h := (abs_eq (by norm_num : 0 ≤ (1 : ℝ))).mp (abs_latticeOrientation basis)
  change _ = 1 ∨ _ = -1 at h
  change ∃ n : ℤ, latticeOrientation basis * detInBasis basis (z : Plane) (w : Plane) = n
  rw [← latticeFrequency_cast basis z w]
  rcases h with h | h
  · exact ⟨latticeFrequency basis z w, by rw [h, one_mul]⟩
  · exact ⟨-latticeFrequency basis z w, by rw [h, neg_one_mul, Int.cast_neg]⟩

/-- A lattice translation changes the plane height by an integer independent of the base point. -/
theorem exists_integer_latticeHeight_monodromy (z w : lattice basis) :
    ∃ n : ℤ, ∀ p : Plane, latticeHeight z (p + w) = latticeHeight z p + n := by
  obtain ⟨n, hn⟩ := latticeHeight_apply_lattice z w
  exact ⟨n, fun p => by rw [map_add, hn]⟩

/-- The sawtooth and affine parts cancel modulo one at every lift. -/
theorem exists_integer_latticeSawtoothFunction_add_latticeHeight (z : lattice basis) (p : Plane) :
    ∃ n : ℤ, latticeSawtoothFunction basis (z : Plane) (p : Torus basis) + latticeHeight z p = n := by
  rw [latticeSawtoothFunction_eq_neg_latticeHeight, torusFractionalLift_coe, ZSpan.fract_apply, map_sub]
  have h : -((latticeHeight z) p - (latticeHeight z) (ZSpan.floor basis p : Plane)) +
      (latticeHeight z) p = (latticeHeight z) (ZSpan.floor basis p : Plane) := by ring
  rw [h]
  exact latticeHeight_apply_lattice z (ZSpan.floor basis p)

end MinMax.FlatTorus
