import MinMax.FlatTorus.PrimitiveLatticeCoordinates
import MinMax.FlatTorus.Systole

/-!
# A lattice basis beginning with a shortest vector

A shortest nonzero vector can be chosen primitive. Bézout coordinates
then extend it to a basis of the original lattice.
-/

namespace MinMax.FlatTorus

/-- The shortest nonzero lattice length is attained by a primitive vector. -/
theorem exists_primitive_latticeSystole (basis : LatticeBasis) :
    ∃ e : lattice basis, e ≠ 0 ∧ IsPrimitiveLatticeVector e ∧ latticeSystole basis = ENNReal.ofReal ‖(e : Plane)‖ := by
  obtain ⟨z, hz, hMin⟩ := exists_latticeSystole_eq basis
  obtain ⟨n, e, hn, he, hne⟩ := exists_pos_integer_smul_primitive hz
  have he₀ : e ≠ 0 := by
    intro h
    apply hz
    simpa only [h, smul_zero] using hne.symm
  have hNorm : ‖(z : Plane)‖ = (n : ℝ) * ‖(e : Plane)‖ := by
    have h := congrArg (fun z : lattice basis => (z : Plane)) hne
    change (n : ℤ) • (e : Plane) = (z : Plane) at h
    rw [← Int.cast_smul_eq_zsmul ℝ, Int.cast_natCast] at h
    rw [← h, norm_smul, Real.norm_of_nonneg (Nat.cast_nonneg n)]
  have hOne : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  refine ⟨e, he₀, he, le_antisymm (latticeSystole_le_norm he₀) ?_⟩
  rw [hMin, hNorm]
  exact ENNReal.ofReal_le_ofReal (by
    simpa only [one_mul] using mul_le_mul_of_nonneg_right hOne (norm_nonneg (e : Plane)))

/-- Every planar lattice has a lattice basis beginning with a shortest
nonzero vector, in positive orientation relative to the given basis. -/
theorem exists_same_lattice_basis_startingWith_systole (basis : LatticeBasis) :
    ∃ B : LatticeBasis, lattice B = lattice basis ∧
      latticeSystole basis = ENNReal.ofReal ‖B 0‖ ∧ detInBasis basis (B 0) (B 1) = 1 := by
  obtain ⟨e, _, he, hMin⟩ := exists_primitive_latticeSystole basis
  obtain ⟨B, hSame, hFirst, hDet⟩ := exists_same_lattice_basis_of_primitive e he
  refine ⟨B, hSame, ?_, ?_⟩
  · rw [hFirst]
    exact hMin
  · rw [hFirst]
    exact hDet

end MinMax.FlatTorus
