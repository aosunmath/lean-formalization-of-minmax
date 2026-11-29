import MinMax.FlatTorus.DirectionalWidth
import MinMax.FlatTorus.LatticeZonotopeCount
import MinMax.FlatTorus.RigiditySpectrumRecovery
import MinMax.FlatTorus.Spectrum

/-!
# Polygon competitors from primitive direction families

An admissible family has an integral center. Its centered zonotope is a
polygon competitor with the exact half-perimeter and lattice-point count
of the direction-family problem.
-/

namespace MinMax.FlatTorus.DirectionFamily

open scoped ENNReal

private noncomputable def integerCoords (basis : LatticeBasis) : lattice basis ≃ₗ[ℤ] (Fin 2 →₀ ℤ) :=
  (basis.restrictScalars ℤ).repr

/-- Interpret a direction's integer coordinates in the given lattice basis. -/
noncomputable def directionVector (basis : LatticeBasis) (e : PrimitiveDirection) : lattice basis :=
  e.horizontal • latticeBasisVector basis 0 + (e.vertical : ℤ) • latticeBasisVector basis 1

private theorem integerCoords_unit (basis : LatticeBasis) (i j : Fin 2) :
    integerCoords basis (latticeBasisVector basis j) i = if j = i then 1 else 0 := by
  have h : latticeBasisVector basis j = (basis.restrictScalars ℤ) j := by
    apply Subtype.ext
    exact (basis.restrictScalars_apply ℤ j).symm
  rw [h]
  change (basis.restrictScalars ℤ).repr ((basis.restrictScalars ℤ) j) i = _
  rw [Module.Basis.repr_self, Finsupp.single_apply]

private theorem integerCoords_directionVector_zero (basis : LatticeBasis) (e : PrimitiveDirection) :
    integerCoords basis (directionVector basis e) 0 = e.horizontal := by
  simp [directionVector, integerCoords_unit]

private theorem integerCoords_directionVector_one (basis : LatticeBasis) (e : PrimitiveDirection) :
    integerCoords basis (directionVector basis e) 1 = (e.vertical : ℤ) := by
  simp [directionVector, integerCoords_unit]

theorem isPrimitive_directionVector (basis : LatticeBasis) (e : PrimitiveDirection) :
    IsPrimitiveLatticeVector (directionVector basis e) := by
  change (integerCoords basis (directionVector basis e) 0).natAbs.Coprime
    (integerCoords basis (directionVector basis e) 1).natAbs
  rw [integerCoords_directionVector_zero, integerCoords_directionVector_one, Int.natAbs_natCast]
  exact e.coprime

private theorem latticeFrequency_directionVector (basis : LatticeBasis) (e f : PrimitiveDirection) :
    (latticeFrequency basis (directionVector basis e) (directionVector basis f)).natAbs = e.detAbs f := by
  change (integerCoords basis (directionVector basis e) 0 * integerCoords basis (directionVector basis f) 1 -
    integerCoords basis (directionVector basis e) 1 * integerCoords basis (directionVector basis f) 0).natAbs = _
  simp only [integerCoords_directionVector_zero, integerCoords_directionVector_one, PrimitiveDirection.detAbs]
  rw [mul_comm (e.vertical : ℤ)]

private theorem sum_directionVector (basis : LatticeBasis) (r : List PrimitiveDirection) :
    (r.map (directionVector basis)).sum = horizontalSum r • latticeBasisVector basis 0 +
      (height r : ℤ) • latticeBasisVector basis 1 := by
  induction r with
  | nil => simp [horizontalSum]
  | cons e r ih =>
    change directionVector basis e + (r.map (directionVector basis)).sum =
      (e.horizontal + horizontalSum r) • latticeBasisVector basis 0 + ((e.vertical + height r : ℕ) : ℤ) •
        latticeBasisVector basis 1
    simp only [ih, directionVector, Int.natCast_add, add_zsmul]
    abel

private theorem exists_center_of_admissible (basis : LatticeBasis) {r : List PrimitiveDirection} (hr : Admissible r) :
    ∃ c : lattice basis, c + c = (r.map (directionVector basis)).sum := by
  obtain ⟨⟨m, hm⟩, ⟨n, hn⟩⟩ := hr
  refine ⟨m • latticeBasisVector basis 0 + (n : ℤ) • latticeBasisVector basis 1, ?_⟩
  rw [sum_directionVector, hm, hn, Int.natCast_add, add_zsmul, add_zsmul]
  abel

private theorem zonotopeDeterminantSum_directionVectors (basis : LatticeBasis) (r : List PrimitiveDirection) :
    zonotopeDeterminantSum (r.map (directionVector basis)) = determinantSum r := by
  induction r with
  | nil => rfl
  | cons e r ih =>
    have h : (fun w => (latticeFrequency basis (directionVector basis e) w).natAbs) ∘ directionVector basis =
        e.detAbs := funext (latticeFrequency_directionVector basis e)
    simp only [List.map_cons, zonotopeDeterminantSum, List.map_map, h, ih, determinantSum]

private theorem norm_directionVector {basis : LatticeBasis} {A x : ℝ}
    (hu : basis 0 = WithLp.toLp 2 ![1, 0]) (hv : basis 1 = WithLp.toLp 2 ![x, A]) (e : PrimitiveDirection) :
    ‖(directionVector basis e : Plane)‖ = reducedLatticeVectorLength A x e.horizontal e.vertical := by
  change ‖e.horizontal • basis 0 + (e.vertical : ℤ) • basis 1‖ = _
  rw [← Int.cast_smul_eq_zsmul ℝ, ← Int.cast_smul_eq_zsmul ℝ, hu, hv,
    EuclideanSpace.norm_eq, Fin.sum_univ_two]
  simp [reducedLatticeVectorLength, shearLength, Real.norm_eq_abs, sq_abs]
  rw [mul_pow, mul_pow, sq_abs]

/-- Every admissible family supplies its centered lattice polygon with exact
count and cost. The construction works for a segment and the singleton. -/
theorem exists_polygon_of_admissible {basis : LatticeBasis} {A x : ℝ}
    (hu : basis 0 = WithLp.toLp 2 ![1, 0]) (hv : basis 1 = WithLp.toLp 2 ![x, A])
    {r : List PrimitiveDirection} (hr : Admissible r) :
    ∃ P : LatticePolygon basis, P.latticePointCount = pointIndex r + 1 ∧
      P.halfPerimeter = ENNReal.ofReal (cost A x r) := by
  let v := r.map (directionVector basis)
  obtain ⟨c, hc⟩ := exists_center_of_admissible basis hr
  have hp : ∀ z ∈ v, IsPrimitiveLatticeVector z := by
    intro z hz
    obtain ⟨e, _, rfl⟩ := List.mem_map.mp hz
    exact isPrimitive_directionVector basis e
  refine ⟨centeredZonotope v c hc, ?_, ?_⟩
  · rw [latticePointCount_centeredZonotope v c hc hp, pointIndex]
    simp only [v, List.length_map, zonotopeDeterminantSum_directionVectors]
    ac_rfl
  · rw [halfPerimeter_centeredZonotope]
    have h : (fun e : lattice basis => ‖(e : Plane)‖) ∘ directionVector basis =
        fun e : PrimitiveDirection => reducedLatticeVectorLength A x e.horizontal e.vertical :=
      funext (norm_directionVector hu hv)
    simp only [v, List.map_map, h, cost]

/-- In a reduced basis the polygon width is bounded above by the
admissible-family width. -/
theorem polygonWidth_toReal_le_width {basis : LatticeBasis} {A x : ℝ}
    (hu : basis 0 = WithLp.toLp 2 ![1, 0]) (hv : basis 1 = WithLp.toLp 2 ![x, A]) (p : ℕ) :
    (polygonWidth basis p).toReal ≤ width A x p := by
  apply le_width
  intro r hr hp
  obtain ⟨P, hCount, hPerim⟩ := exists_polygon_of_admissible hu hv hr
  have h₁ : polygonWidth basis p ≤ P.halfPerimeter :=
    iInf_le (fun Q : {Q : LatticePolygon basis // p + 1 ≤ Q.latticePointCount} => Q.val.halfPerimeter)
      ⟨P, by rw [hCount]; omega⟩
  rw [hPerim] at h₁
  have h₂ := ENNReal.toReal_mono ENNReal.ofReal_ne_top h₁
  have hC : 0 ≤ cost A x r := by
    unfold cost
    apply List.sum_nonneg
    intro b hb
    obtain ⟨e, _, rfl⟩ := List.mem_map.mp hb
    exact shearLength_nonneg _ _
  rwa [ENNReal.toReal_ofReal hC] at h₂

end MinMax.FlatTorus.DirectionFamily
