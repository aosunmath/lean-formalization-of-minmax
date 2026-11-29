import MinMax.FlatTorus.DirectionalWidth
import MinMax.FlatTorus.LatticePolygonZonotope
import MinMax.FlatTorus.RigidityFivePoints
import MinMax.FlatTorus.RigiditySpectrumRecovery
import MinMax.FlatTorus.Spectrum

/-!
# Polygon competitors from primitive direction families

An admissible family has an integral center. Its centered zonotope is a
polygon competitor with the exact half-perimeter and lattice-point count
of the direction-family problem.
-/

namespace MinMax.FlatTorus.DirectionFamily

open Set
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
  rwa [ENNReal.toReal_ofReal (cost_nonneg A x r)] at h₂

private def Matches (basis : LatticeBasis) (e : PrimitiveDirection) (z : lattice basis) : Prop :=
  directionVector basis e = z ∨ directionVector basis e = -z

private theorem isPrimitive_neg {basis : LatticeBasis} {z : lattice basis} (hz : IsPrimitiveLatticeVector z) :
    IsPrimitiveLatticeVector (-z) := by
  change (integerCoords basis z 0).natAbs.Coprime (integerCoords basis z 1).natAbs at hz
  change (integerCoords basis (-z) 0).natAbs.Coprime (integerCoords basis (-z) 1).natAbs
  simpa only [map_neg, Finsupp.neg_apply, Int.natAbs_neg] using hz

private theorem exists_matches {basis : LatticeBasis} {z : lattice basis} (hz : IsPrimitiveLatticeVector z) :
    ∃ e : PrimitiveDirection, Matches basis e z := by
  let m := integerCoords basis z 0
  let n := integerCoords basis z 1
  have hMake (v : lattice basis) (hv : IsPrimitiveLatticeVector v) (hv₁ : 0 ≤ integerCoords basis v 1)
      (hv₀ : integerCoords basis v 1 = 0 → integerCoords basis v 0 = 1) :
      ∃ e : PrimitiveDirection, directionVector basis e = v := by
    let p := integerCoords basis v 0
    let q := integerCoords basis v 1
    have hq : (q.toNat : ℤ) = q := Int.toNat_of_nonneg hv₁
    have hAbs : q.natAbs = q.toNat := by omega
    change p.natAbs.Coprime q.natAbs at hv
    rw [hAbs] at hv
    let e : PrimitiveDirection := ⟨p, q.toNat, hv, fun he => hv₀ (by omega)⟩
    refine ⟨e, (integerCoords basis).injective ?_⟩
    ext i
    fin_cases i
    · exact integerCoords_directionVector_zero basis e
    · exact (integerCoords_directionVector_one basis e).trans hq
  have hChoices : (0 < n ∨ n = 0 ∧ m = 1) ∨ (n < 0 ∨ n = 0 ∧ m = -1) := by
    by_cases hn : n = 0
    · change m.natAbs.Coprime n.natAbs at hz
      rw [hn, Int.natAbs_zero] at hz
      have hm : m.natAbs = (1 : ℤ).natAbs := by simpa using hz
      rcases Int.natAbs_eq_natAbs_iff.mp hm with h | h
      · exact Or.inl (Or.inr ⟨hn, h⟩)
      · exact Or.inr (Or.inr ⟨hn, h⟩)
    · omega
  rcases hChoices with h | h
  · obtain ⟨e, he⟩ := hMake z hz (by change 0 ≤ n; omega) (by change n = 0 → m = 1; omega)
    exact ⟨e, Or.inl he⟩
  · obtain ⟨e, he⟩ := hMake (-z) (isPrimitive_neg hz) (by
      simp only [map_neg, Finsupp.neg_apply]
      change 0 ≤ -n
      omega) (by
      simp only [map_neg, Finsupp.neg_apply]
      change -n = 0 → -m = 1
      omega)
    exact ⟨e, Or.inr he⟩

private theorem exists_list_matches {basis : LatticeBasis} (r : List (lattice basis))
    (hr : ∀ z ∈ r, IsPrimitiveLatticeVector z) : ∃ s : List PrimitiveDirection, List.Forall₂ (Matches basis) s r := by
  induction r with
  | nil => exact ⟨[], .nil⟩
  | cons z r ih =>
    obtain ⟨e, he⟩ := exists_matches (hr z (by simp))
    obtain ⟨s, hs⟩ := ih (fun a ha => hr a (List.mem_cons_of_mem _ ha))
    exact ⟨e :: s, .cons he hs⟩

private theorem exists_doubled_difference_of_matches {basis : LatticeBasis}
    {s : List PrimitiveDirection} {r : List (lattice basis)} (h : List.Forall₂ (Matches basis) s r) :
    ∃ q : lattice basis, (s.map (directionVector basis)).sum = r.sum + (q + q) := by
  induction h with
  | nil => exact ⟨0, by simp⟩
  | @cons e z s r he _ ih =>
    obtain ⟨q, hq⟩ := ih
    simp only [List.map_cons, List.sum_cons]
    rcases he with he | he
    · exact ⟨q, by rw [he, hq]; abel⟩
    · exact ⟨q - z, by rw [he, hq]; abel⟩

private theorem admissible_of_exists_center {basis : LatticeBasis} {r : List PrimitiveDirection}
    {c : lattice basis} (hc : c + c = (r.map (directionVector basis)).sum) : Admissible r := by
  rw [sum_directionVector] at hc
  have h₀ := congrArg (fun z : lattice basis => integerCoords basis z 0) hc
  have h₁ := congrArg (fun z : lattice basis => integerCoords basis z 1) hc
  simp [integerCoords_unit] at h₀ h₁
  exact ⟨⟨_, h₀.symm⟩, ⟨height r / 2, by omega⟩⟩

private theorem latticeFrequency_neg_left {basis : LatticeBasis} (z w : lattice basis) :
    latticeFrequency basis (-z) w = -latticeFrequency basis z w := by
  change integerCoords basis (-z) 0 * integerCoords basis w 1 - integerCoords basis (-z) 1 *
    integerCoords basis w 0 = -(integerCoords basis z 0 * integerCoords basis w 1 -
      integerCoords basis z 1 * integerCoords basis w 0)
  simp only [map_neg, Finsupp.neg_apply]
  ring

private theorem latticeFrequency_neg_right {basis : LatticeBasis} (z w : lattice basis) :
    latticeFrequency basis z (-w) = -latticeFrequency basis z w := by
  change integerCoords basis z 0 * integerCoords basis (-w) 1 - integerCoords basis z 1 *
    integerCoords basis (-w) 0 = -(integerCoords basis z 0 * integerCoords basis w 1 -
      integerCoords basis z 1 * integerCoords basis w 0)
  simp only [map_neg, Finsupp.neg_apply]
  ring

private theorem detAbs_eq_of_matches {basis : LatticeBasis} {e f : PrimitiveDirection} {z w : lattice basis}
    (he : Matches basis e z) (hf : Matches basis f w) : (latticeFrequency basis z w).natAbs = e.detAbs f := by
  rw [← latticeFrequency_directionVector basis e f]
  rcases he with he | he <;> rcases hf with hf | hf <;>
    simp [he, hf, latticeFrequency_neg_left, latticeFrequency_neg_right]

private theorem determinantSum_eq_of_matches {basis : LatticeBasis} {s : List PrimitiveDirection} {r : List (lattice basis)}
    (h : List.Forall₂ (Matches basis) s r) : determinantSum s = zonotopeDeterminantSum r := by
  induction h with
  | nil => rfl
  | @cons e z s r he h ih =>
    have hRow : (s.map e.detAbs).sum = (r.map fun w => (latticeFrequency basis z w).natAbs).sum := by
      clear ih
      induction h with
      | nil => rfl
      | @cons f w s r hf _ hRow => simp only [List.map_cons, List.sum_cons, detAbs_eq_of_matches he hf, hRow]
    simp only [determinantSum, zonotopeDeterminantSum, hRow, ih]

private theorem cost_eq_of_matches {basis : LatticeBasis} {A x : ℝ}
    (hu : basis 0 = WithLp.toLp 2 ![1, 0]) (hv : basis 1 = WithLp.toLp 2 ![x, A])
    {s : List PrimitiveDirection} {r : List (lattice basis)} (h : List.Forall₂ (Matches basis) s r) :
    cost A x s = (r.map fun z : lattice basis => ‖(z : Plane)‖).sum := by
  induction h with
  | nil => rfl
  | @cons e z s r he _ ih =>
    change reducedLatticeVectorLength A x e.horizontal e.vertical + cost A x s =
      ‖(z : Plane)‖ + (r.map fun z : lattice basis => ‖(z : Plane)‖).sum
    rw [← norm_directionVector hu hv, ih]
    rcases he with he | he <;> simp [he]

/-- Every centered lattice polygon in a reduced basis has an admissible
direction family with the exact lattice count and half-perimeter. -/
theorem exists_admissible_of_polygon {basis : LatticeBasis} {A x : ℝ}
    (hu : basis 0 = WithLp.toLp 2 ![1, 0]) (hv : basis 1 = WithLp.toLp 2 ![x, A])
    (P : LatticePolygon basis) : ∃ r : List PrimitiveDirection, Admissible r ∧
      P.latticePointCount = pointIndex r + 1 ∧ P.halfPerimeter = ENNReal.ofReal (cost A x r) := by
  obtain ⟨z, c, hc, hPrimitive, hCarrier⟩ := P.exists_centeredZonotope
  let Q := centeredZonotope z c hc
  obtain ⟨r, hr⟩ := exists_list_matches z hPrimitive
  obtain ⟨q, hSum⟩ := exists_doubled_difference_of_matches hr
  have hCenter : (c + q) + (c + q) = (r.map (directionVector basis)).sum := by
    rw [hSum, ← hc]
    abel
  have hCount : P.latticePointCount = Q.latticePointCount := by
    exact Fintype.card_congr (Equiv.subtypeEquivRight (fun v : lattice basis => by
      change ((v : Plane) ∈ P.carrier ↔ (v : Plane) ∈ Q.carrier)
      rw [hCarrier]))
  have hPerim : P.halfPerimeter = Q.halfPerimeter := le_antisymm
    (P.halfPerimeter_mono hCarrier.le) (Q.halfPerimeter_mono hCarrier.ge)
  refine ⟨r, admissible_of_exists_center hCenter, ?_, ?_⟩
  · rw [hCount, latticePointCount_centeredZonotope z c hc hPrimitive, pointIndex,
      hr.length_eq, determinantSum_eq_of_matches hr]
    ac_rfl
  · rw [hPerim, halfPerimeter_centeredZonotope z c hc, cost_eq_of_matches hu hv hr]

/-- The admissible direction-family spectrum agrees with the polygon
spectrum in the same normalized lattice. -/
theorem width_eq_polygonWidth_toReal {basis : LatticeBasis} {A x : ℝ}
    (hu : basis 0 = WithLp.toLp 2 ![1, 0]) (hv : basis 1 = WithLp.toLp 2 ![x, A]) (p : ℕ) :
    width A x p = (polygonWidth basis p).toReal := by
  refine le_antisymm ?_ (polygonWidth_toReal_le_width hu hv p)
  obtain ⟨P, hP, hp⟩ := exists_polygonWidth_minimizer basis p
  obtain ⟨r, hr, hCount, hCost⟩ := exists_admissible_of_polygon hu hv P
  rw [hp, hCost, ENNReal.toReal_ofReal (cost_nonneg A x r)]
  apply width_le_cost hr
  rw [hCount] at hP
  omega

/-- The full polygon spectrum determines the shear when the normalized
height is fixed. -/
theorem eq_shear_of_polygonWidth_eq {basis₁ basis₂ : LatticeBasis} {A x y : ℝ} (hA : 0 < A)
    (hx : x ∈ Icc 0 (1 / 2)) (hy : y ∈ Icc 0 (1 / 2))
    (hxShortest : 1 ≤ x ^ 2 + A ^ 2) (hyShortest : 1 ≤ y ^ 2 + A ^ 2)
    (hu₁ : basis₁ 0 = WithLp.toLp 2 ![1, 0]) (hv₁ : basis₁ 1 = WithLp.toLp 2 ![x, A])
    (hu₂ : basis₂ 0 = WithLp.toLp 2 ![1, 0]) (hv₂ : basis₂ 1 = WithLp.toLp 2 ![y, A])
    (he : ∀ p : ℕ, polygonWidth basis₁ p = polygonWidth basis₂ p) : x = y := by
  by_cases hlt : polygonWidth basis₁ 3 < 4
  · exact eq_shear_of_polygonWidth_three_eq_of_lt_four hA hx hy hxShortest hyShortest hu₁ hv₁ hu₂ hv₂ (he 3) hlt
  have hD : (4 : ℝ≥0∞) ≤ ENNReal.ofReal (shearDiagonalSum A x) := by
    have h := le_of_not_gt hlt
    rw [polygonWidth_three_eq_min_diagonal hA hx hxShortest hu₁ hv₁] at h
    exact h.trans (min_le_right _ _)
  have hNonneg : 0 ≤ shearDiagonalSum A x := add_nonneg (shearLength_nonneg _ _) (shearLength_nonneg _ _)
  have hD' : 4 ≤ shearDiagonalSum A x := by
    simpa only [ENNReal.toReal_ofNat, ENNReal.toReal_ofReal hNonneg] using ENNReal.toReal_mono ENNReal.ofReal_ne_top hD
  apply eq_shear_of_width_eq_of_elongated (five_div_three_lt_height_of_four_le_shearDiagonalSum hA hx hD')
    hx hy hxShortest hyShortest
  intro p
  rw [width_eq_polygonWidth_toReal hu₁ hv₁, width_eq_polygonWidth_toReal hu₂ hv₂, he p]

end MinMax.FlatTorus.DirectionFamily
