import MinMax.FlatTorus.DirectionalWidth
import MinMax.FlatTorus.RigidityTwoDirections
import MinMax.FlatTorus.Spectrum

/-!
# Polygon widths at the five-point threshold

A centered polygon with at least five lattice points contains two distinct
nonzero antipodal pairs. Their hull supplies the lower perimeter bound.
-/

namespace MinMax.FlatTorus

open Set
open scoped ENNReal InnerProductSpace

namespace LatticePolygon

variable {basis : LatticeBasis}

/-- The hull of two antipodal pairs of lattice points. -/
noncomputable def ofAntipodalPairs (a b : lattice basis) : LatticePolygon basis := by
  classical
  exact
    { generators := {a, -a, b, -b}
      nonempty_generators := ⟨a, by simp⟩
      neg_mem_generators := by
        intro z hz
        simp only [Finset.mem_insert, Finset.mem_singleton] at hz ⊢
        rcases hz with rfl | rfl | rfl | rfl <;> simp }

private theorem abs_add_add_abs_sub (s t : ℝ) : |s + t| + |s - t| = 2 * max |s| |t| := by
  rcases le_total 0 (s + t) with h₁ | h₁ <;> rcases le_total 0 (s - t) with h₂ | h₂
  · have hs : 0 ≤ s := by linarith
    rw [abs_of_nonneg h₁, abs_of_nonneg h₂, abs_of_nonneg hs,
      max_eq_left (abs_le.mpr ⟨by linarith, by linarith⟩)]
    ring
  · have ht : 0 ≤ t := by linarith
    rw [abs_of_nonneg h₁, abs_of_nonpos h₂, abs_of_nonneg ht,
      max_eq_right (abs_le.mpr ⟨by linarith, by linarith⟩)]
    ring
  · have ht : t ≤ 0 := by linarith
    rw [abs_of_nonpos h₁, abs_of_nonneg h₂, abs_of_nonpos ht,
      max_eq_right (abs_le.mpr ⟨by linarith, by linarith⟩)]
    ring
  · have hs : s ≤ 0 := by linarith
    rw [abs_of_nonpos h₁, abs_of_nonpos h₂, abs_of_nonpos hs,
      max_eq_left (abs_le.mpr ⟨by linarith, by linarith⟩)]
    ring

theorem support_ofAntipodalPairs (a b : lattice basis) (u : Plane) :
    (ofAntipodalPairs a b).support u = max |⟪u, (a : Plane)⟫_ℝ| |⟪u, (b : Plane)⟫_ℝ| := by
  classical
  apply le_antisymm
  · apply Finset.sup'_le
    intro z hz
    change z ∈ ({a, -a, b, -b} : Finset (lattice basis)) at hz
    simp only [Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl | rfl | rfl
    · exact (le_abs_self _).trans (le_max_left _ _)
    · simpa only [Submodule.coe_neg, inner_neg_right] using (neg_le_abs _).trans (le_max_left _ _)
    · exact (le_abs_self _).trans (le_max_right _ _)
    · simpa only [Submodule.coe_neg, inner_neg_right] using (neg_le_abs _).trans (le_max_right _ _)
  · apply max_le
    · exact (ofAntipodalPairs a b).abs_inner_le_support
        ((ofAntipodalPairs a b).mem_carrier_of_mem_generators (by simp [ofAntipodalPairs])) u
    · exact (ofAntipodalPairs a b).abs_inner_le_support
        ((ofAntipodalPairs a b).mem_carrier_of_mem_generators (by simp [ofAntipodalPairs])) u

theorem halfPerimeter_ofAntipodalPairs (a b : lattice basis) :
    (ofAntipodalPairs a b).halfPerimeter = ENNReal.ofReal (‖(a : Plane) + b‖ + ‖(a : Plane) - b‖) := by
  have hSupport (θ : ℝ) : (ofAntipodalPairs a b).support (direction θ) =
      (|⟪direction θ, (a : Plane) + b⟫_ℝ| + |⟪direction θ, (a : Plane) - b⟫_ℝ|) / 2 := by
    rw [support_ofAntipodalPairs, inner_add_right, inner_sub_right, abs_add_add_abs_sub]
    ring
  rw [halfPerimeter]
  congr 1
  simp only [hSupport]
  rw [intervalIntegral.integral_div, intervalIntegral.integral_add
      ((continuous_direction.inner continuous_const).abs.intervalIntegrable _ _)
      ((continuous_direction.inner continuous_const).abs.intervalIntegrable _ _),
    integral_abs_inner_direction, integral_abs_inner_direction]
  ring

theorem halfPerimeter_ofAntipodalPairs_le {P : LatticePolygon basis} {a b : lattice basis}
    (ha : a ∈ P.latticePoints) (hb : b ∈ P.latticePoints) :
    (ofAntipodalPairs a b).halfPerimeter ≤ P.halfPerimeter := by
  classical
  apply halfPerimeter_mono
  apply convexHull_min ?_ P.convex_carrier
  rintro x ⟨z, hz, rfl⟩
  change z ∈ ({a, -a, b, -b} : Finset (lattice basis)) at hz
  simp only [Finset.mem_insert, Finset.mem_singleton] at hz
  rcases hz with rfl | rfl | rfl | rfl
  · exact ha
  · exact P.neg_mem_carrier ha
  · exact hb
  · exact P.neg_mem_carrier hb

theorem exists_distinct_antipodalPairs (P : LatticePolygon basis) (hP : 4 ≤ P.latticePointCount) :
    ∃ a ∈ P.latticePoints, ∃ b ∈ P.latticePoints, a ≠ 0 ∧ b ≠ 0 ∧ b ≠ a ∧ b ≠ -a := by
  classical
  have exists_outside (S : Finset (lattice basis)) (hS : S.card ≤ 3) :
      ∃ z ∈ P.latticePoints, z ∉ S := by
    by_contra! hh
    let f : P.latticePoints → S := fun z => ⟨z.val, hh z.val z.property⟩
    have hCard := Fintype.card_le_of_injective f (fun a b he =>
      Subtype.ext (congrArg (fun z : S => z.val) he))
    rw [Fintype.card_coe] at hCard
    change P.latticePointCount ≤ S.card at hCard
    omega
  obtain ⟨a, ha, ha0⟩ := exists_outside {0} (by simp)
  obtain ⟨b, hb, hba⟩ := exists_outside {0, a, -a} Finset.card_le_three
  simp only [Finset.mem_singleton] at ha0
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hba
  exact ⟨a, ha, b, hb, ha0, hba.1, hba.2.1, hba.2.2⟩

end LatticePolygon

private noncomputable def integerCoords (basis : LatticeBasis) : lattice basis ≃ₗ[ℤ] (Fin 2 →₀ ℤ) :=
  (basis.restrictScalars ℤ).repr

private theorem lattice_coordinate_expansion (basis : LatticeBasis) (z : lattice basis) (i : Fin 2) :
    (z : Plane) i = (integerCoords basis z 0 : ℝ) * basis 0 i +
      (integerCoords basis z 1 : ℝ) * basis 1 i := by
  have hCoord (j : Fin 2) : (integerCoords basis z j : ℝ) = basis.repr (z : Plane) j :=
    basis.restrictScalars_repr_apply ℤ z j
  rw [hCoord 0, hCoord 1]
  simpa only [Fin.sum_univ_two, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
    Module.Basis.equivFun_apply] using
    (congrArg (fun v : Plane => v i) (basis.sum_equivFun (z : Plane))).symm

private theorem norm_eq_reducedLatticeVectorLength {basis : LatticeBasis} {A x : ℝ}
    (hu : basis 0 = WithLp.toLp 2 ![1, 0]) (hv : basis 1 = WithLp.toLp 2 ![x, A])
    (z : lattice basis) :
    ‖(z : Plane)‖ = reducedLatticeVectorLength A x (integerCoords basis z 0) (integerCoords basis z 1) := by
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_two, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs,
    lattice_coordinate_expansion basis z 0, lattice_coordinate_expansion basis z 1, hu, hv]
  simp [reducedLatticeVectorLength, shearLength, mul_comm]

theorem one_le_reducedLatticeVectorLength_of_ne_zero {A x : ℝ} (hA : 0 < A)
    (hx : x ∈ Icc 0 (1 / 2)) (hShortest : 1 ≤ x ^ 2 + A ^ 2) {m n : ℤ}
    (hne : m ≠ 0 ∨ n ≠ 0) : 1 ≤ reducedLatticeVectorLength A x m n := by
  by_cases hZero : n = 0
  · have hm := hne.resolve_right (not_not_intro hZero)
    have hmAbs : (1 : ℤ) ≤ |m| := by
      rcases le_total 0 m with h | h
      · rw [abs_of_nonneg h]; omega
      · rw [abs_of_nonpos h]; omega
    have hmReal : (1 : ℝ) ≤ |(m : ℝ)| := by exact_mod_cast hmAbs
    simpa [hZero, reducedLatticeVectorLength, shearLength, Real.sqrt_sq_eq_abs] using hmReal
  rcases Int.emod_two_eq_zero_or_one n with hn | hn
  · have hnAbs : (2 : ℤ) ≤ |n| := by
      rcases le_total 0 n with h | h
      · rw [abs_of_nonneg h]; omega
      · rw [abs_of_nonpos h]; omega
    have hnReal : (2 : ℝ) ≤ |(n : ℝ)| := by exact_mod_cast hnAbs
    have hxSq : x ^ 2 ≤ (1 / 2 : ℝ) ^ 2 := (sq_le_sq₀ hx.1 (by norm_num)).mpr hx.2
    have hHalf : (1 / 2 : ℝ) ≤ A := (sq_le_sq₀ (by norm_num) hA.le).mp (by linarith)
    calc
      1 ≤ 2 * A := by linarith
      _ ≤ |(n : ℝ)| * A := mul_le_mul_of_nonneg_right hnReal hA.le
      _ ≤ _ := abs_vertical_le_reducedLatticeVectorLength hA.le x m n
  · have hOne : 1 ≤ shearLength A x := by
      unfold shearLength
      exact (Real.le_sqrt (by norm_num) (by positivity)).mpr (by simpa using hShortest)
    exact hOne.trans (shearLength_le_reducedLatticeVectorLength_of_odd_vertical hA hx hShortest hn)

private theorem one_le_norm_of_reduced_basis {basis : LatticeBasis} {A x : ℝ} (hA : 0 < A)
    (hx : x ∈ Icc 0 (1 / 2)) (hShortest : 1 ≤ x ^ 2 + A ^ 2)
    (hu : basis 0 = WithLp.toLp 2 ![1, 0]) (hv : basis 1 = WithLp.toLp 2 ![x, A])
    {z : lattice basis} (hz : z ≠ 0) : 1 ≤ ‖(z : Plane)‖ := by
  rw [norm_eq_reducedLatticeVectorLength hu hv]
  apply one_le_reducedLatticeVectorLength_of_ne_zero hA hx hShortest
  by_contra! h
  apply hz
  apply (integerCoords basis).injective
  rw [map_zero]
  ext i
  fin_cases i <;> simp [h.1, h.2]

private theorem exists_smul_of_latticeFrequency_eq_zero {basis : LatticeBasis}
    {a b : lattice basis} (ha : a ≠ 0) (hDet : latticeFrequency basis a b = 0) :
    ∃ r : ℝ, (b : Plane) = r • (a : Plane) := by
  let m₁ := basis.repr (a : Plane) 0
  let n₁ := basis.repr (a : Plane) 1
  let m₂ := basis.repr (b : Plane) 0
  let n₂ := basis.repr (b : Plane) 1
  have h : m₁ * n₂ - n₁ * m₂ = 0 := by
    rw [← detInBasis_apply, ← latticeFrequency_cast, hDet, Int.cast_zero]
  have hCoord (r : ℝ) (hm : m₂ = r * m₁) (hn : n₂ = r * n₁) :
      (b : Plane) = r • (a : Plane) := by
    apply basis.repr.injective
    rw [map_smul]
    ext i
    fin_cases i
    · exact hm
    · exact hn
  by_cases hm : m₁ = 0
  · have hn : n₁ ≠ 0 := by
      intro hn
      apply ha
      apply Subtype.ext
      apply basis.repr.injective
      rw [Submodule.coe_zero, map_zero]
      ext i
      fin_cases i
      · exact hm
      · exact hn
    have hm₂ : m₂ = 0 := by
      rw [hm, zero_mul, zero_sub, neg_eq_zero, mul_eq_zero] at h
      exact h.resolve_left hn
    exact ⟨n₂ / n₁, hCoord _ (by simp [hm, hm₂]) (div_mul_cancel₀ _ hn).symm⟩
  · refine ⟨m₂ / m₁, hCoord _ (div_mul_cancel₀ _ hm).symm ?_⟩
    rw [div_mul_eq_mul_div, eq_div_iff hm]
    linarith only [h, mul_comm n₂ m₁, mul_comm m₂ n₁]

private theorem two_le_max_norm_of_collinear {basis : LatticeBasis} (shortest :
    ∀ {z : lattice basis}, z ≠ 0 → 1 ≤ ‖(z : Plane)‖) {a b : lattice basis}
    (ha : a ≠ 0) (hb : b ≠ 0) (hba : b ≠ a) (hba' : b ≠ -a)
    (hDet : latticeFrequency basis a b = 0) : 2 ≤ max ‖(a : Plane)‖ ‖(b : Plane)‖ := by
  obtain ⟨r, hr⟩ := exists_smul_of_latticeFrequency_eq_zero ha hDet
  have hMain (c : lattice basis) (hc : c ≠ 0) (hca : c ≠ a) (s : ℝ) (hs : 0 ≤ s)
      (hsc : (c : Plane) = s • (a : Plane)) : 2 ≤ max ‖(a : Plane)‖ ‖(c : Plane)‖ := by
    have hC : ‖(c : Plane)‖ = s * ‖(a : Plane)‖ := by rw [hsc, norm_smul, Real.norm_of_nonneg hs]
    have hDiff : ‖((c - a : lattice basis) : Plane)‖ = |s - 1| * ‖(a : Plane)‖ := by
      rw [Submodule.coe_sub, hsc, show s • (a : Plane) - (a : Plane) = (s - 1) • (a : Plane) by
        rw [sub_smul, one_smul], norm_smul, Real.norm_eq_abs]
    have hGap := shortest (sub_ne_zero.mpr hca)
    rw [hDiff] at hGap
    rcases le_total 1 s with hs' | hs'
    · rw [abs_of_nonneg (sub_nonneg.mpr hs'), sub_mul, one_mul, ← hC] at hGap
      exact (show (2 : ℝ) ≤ ‖(c : Plane)‖ by linarith [shortest ha]).trans (le_max_right _ _)
    · rw [abs_of_nonpos (sub_nonpos.mpr hs'), neg_sub, sub_mul, one_mul, ← hC] at hGap
      exact (show (2 : ℝ) ≤ ‖(a : Plane)‖ by linarith [shortest hc]).trans (le_max_left _ _)
  rcases le_total 0 r with hs | hs
  · exact hMain b hb hba r hs hr
  · have hNeg : (-b : lattice basis) ≠ a := by
      intro he
      exact hba' (neg_eq_iff_eq_neg.mp he)
    simpa only [Submodule.coe_neg, norm_neg] using hMain (-b) (neg_ne_zero.mpr hb) hNeg (-r)
      (neg_nonneg.mpr hs) (by rw [Submodule.coe_neg, hr, neg_smul])

private theorem diagonal_le_sum_norm_add_sub {basis : LatticeBasis} {A x : ℝ} (hA : 0 < A)
    (hx : x ∈ Icc 0 (1 / 2)) (hShortest : 1 ≤ x ^ 2 + A ^ 2)
    (hu : basis 0 = WithLp.toLp 2 ![1, 0]) (hv : basis 1 = WithLp.toLp 2 ![x, A])
    {a b : lattice basis} (hDet : latticeFrequency basis a b ≠ 0) :
    shearDiagonalSum A x ≤ ‖(a : Plane) + b‖ + ‖(a : Plane) - b‖ := by
  have hp (i : Fin 2) : integerCoords basis (a + b) i % 2 = integerCoords basis (a - b) i % 2 := by
    simp only [map_add, map_sub, Finsupp.add_apply, Finsupp.sub_apply]
    omega
  have hd : integerCoords basis (a + b) 0 * integerCoords basis (a - b) 1 -
      integerCoords basis (a - b) 0 * integerCoords basis (a + b) 1 ≠ 0 := by
    have he : integerCoords basis (a + b) 0 * integerCoords basis (a - b) 1 -
        integerCoords basis (a - b) 0 * integerCoords basis (a + b) 1 =
        -2 * latticeFrequency basis a b := by
      change integerCoords basis (a + b) 0 * integerCoords basis (a - b) 1 -
        integerCoords basis (a - b) 0 * integerCoords basis (a + b) 1 =
        -2 * (integerCoords basis a 0 * integerCoords basis b 1 -
          integerCoords basis a 1 * integerCoords basis b 0)
      simp only [map_add, map_sub, Finsupp.add_apply, Finsupp.sub_apply]
      ring
    rw [he]
    exact mul_ne_zero (by norm_num) hDet
  rw [← Submodule.coe_add, ← Submodule.coe_sub, norm_eq_reducedLatticeVectorLength hu hv,
    norm_eq_reducedLatticeVectorLength hu hv]
  exact shearDiagonalSum_le_two_reducedLengths_of_same_parity hA hx hShortest (hp 0) (hp 1) hd

private theorem five_le_latticePointCount_of_two_pairs {basis : LatticeBasis} (P : LatticePolygon basis)
    {a b : lattice basis} (ha : a ∈ P.latticePoints) (hb : b ∈ P.latticePoints)
    (ha0 : a ≠ 0) (hb0 : b ≠ 0) (hne : b ≠ a) (hne' : b ≠ -a) : 5 ≤ P.latticePointCount := by
  classical
  let S : Finset (lattice basis) := {a, -a, b, -b}
  have neg_distinct {z : lattice basis} (hz : z ≠ 0) : z ≠ -z := by
    intro he
    have he' : (z : Plane) = -(z : Plane) := congrArg Subtype.val he
    have hs : (2 : ℝ) • (z : Plane) = 0 := by
      rw [two_smul, ← neg_eq_iff_add_eq_zero]
      exact he'.symm
    exact hz (Subtype.ext ((smul_eq_zero.mp hs).resolve_left two_ne_zero))
  have hab : a ≠ -b := fun h => hne' (neg_eq_iff_eq_neg.mp h.symm)
  have hnab : -a ≠ -b := fun h => hne (neg_injective h).symm
  have hCard : S.card = 4 := by
    dsimp [S]
    rw [Finset.card_insert_of_notMem (by simp [neg_distinct ha0, hne.symm, hab]),
      Finset.card_insert_of_notMem (by simp [hne'.symm, hnab]), Finset.card_pair (neg_distinct hb0)]
  have hz : 0 ∉ S := by simp [S, ha0, hb0, Ne.symm ha0, Ne.symm hb0]
  have hmem : ∀ z ∈ S, z ∈ P.latticePoints := by
    intro z hz'
    simp only [S, Finset.mem_insert, Finset.mem_singleton] at hz'
    rcases hz' with rfl | rfl | rfl | rfl
    · exact ha
    · exact P.neg_mem_carrier ha
    · exact hb
    · exact P.neg_mem_carrier hb
  simpa [hCard] using P.card_add_one_le_latticePointCount S hz hmem

set_option maxHeartbeats 700000 in
/-- A reduced lattice admits the exact five-point polygon formula of the rigidity appendix. -/
theorem polygonWidth_four_eq_min_diagonal {basis : LatticeBasis} {A x : ℝ} (hA : 0 < A)
    (hx : x ∈ Icc 0 (1 / 2)) (hShortest : 1 ≤ x ^ 2 + A ^ 2)
    (hu : basis 0 = WithLp.toLp 2 ![1, 0]) (hv : basis 1 = WithLp.toLp 2 ![x, A]) :
    polygonWidth basis 4 = min 4 (ENNReal.ofReal (shearDiagonalSum A x)) := by
  classical
  let u := latticeBasisVector basis 0
  let v := latticeBasisVector basis 1
  have hCoordinate (i j : Fin 2) : integerCoords basis (latticeBasisVector basis j) i = if j = i then 1 else 0 := by
    have hEq : latticeBasisVector basis j = (basis.restrictScalars ℤ) j := by
      apply Subtype.ext
      exact (basis.restrictScalars_apply ℤ j).symm
    rw [hEq]
    change (basis.restrictScalars ℤ).repr ((basis.restrictScalars ℤ) j) i = _
    rw [Module.Basis.repr_self, Finsupp.single_apply]
  have huNorm : ‖(u : Plane)‖ = 1 := by
    rw [norm_eq_reducedLatticeVectorLength hu hv]
    norm_num [u, hCoordinate, reducedLatticeVectorLength, shearLength]
  have hu0 : u ≠ 0 := by
    intro e
    have he := congrArg (fun z : lattice basis => integerCoords basis z 0) e
    norm_num [u, hCoordinate] at he
  have hv0 : v ≠ 0 := by
    intro e
    have he := congrArg (fun z : lattice basis => integerCoords basis z 1) e
    norm_num [v, hCoordinate] at he
  have hDist : v ≠ u ∧ v ≠ -u := by
    constructor <;> intro e <;>
      have he := congrArg (fun z : lattice basis => integerCoords basis z 1) e <;>
      norm_num [u, v, hCoordinate] at he
  apply le_antisymm
  · apply le_min
    · let S := LatticePolygon.ofSegment (2 • u)
      have hCoe : ((2 • u : lattice basis) : Plane) = (2 : ℕ) • (u : Plane) :=
        map_nsmul (lattice basis).subtype 2 u
      have h2u0 : (2 • u : lattice basis) ≠ 0 := by
        intro e
        have he := congrArg (fun z : lattice basis => integerCoords basis z 0) e
        norm_num [u, hCoordinate] at he
      have huv : (2 • u : lattice basis) ≠ u ∧ (2 • u : lattice basis) ≠ -u := by
        constructor <;> intro e <;>
          have he := congrArg (fun z : lattice basis => integerCoords basis z 0) e <;>
          norm_num [u, hCoordinate] at he
      have hEnd : (2 • u : lattice basis) ∈ S.latticePoints :=
        S.mem_carrier_of_mem_generators (by simp [S, LatticePolygon.ofSegment])
      have hMid : u ∈ S.latticePoints := by
        have hm := S.convex_carrier S.zero_mem_carrier hEnd
          (a := (1 / 2 : ℝ)) (b := (1 / 2 : ℝ)) (by norm_num) (by norm_num) (by norm_num)
        change (u : Plane) ∈ S.carrier
        convert hm using 1
        rw [smul_zero, zero_add, hCoe]
        simp only [← Nat.cast_smul_eq_nsmul ℝ, smul_smul]
        norm_num
      have hCount := five_le_latticePointCount_of_two_pairs S hMid hEnd hu0 h2u0 huv.1 huv.2
      have hPerim : S.halfPerimeter = 4 := by
        rw [LatticePolygon.halfPerimeter_ofSegment, hCoe, ← Nat.cast_smul_eq_nsmul ℝ, norm_smul, huNorm]
        norm_num
      rw [← hPerim]
      exact iInf_le (fun Q : {Q : LatticePolygon basis // 5 ≤ Q.latticePointCount} => Q.val.halfPerimeter)
        ⟨S, hCount⟩
    · let P := LatticePolygon.ofAntipodalPairs u v
      have hCount := five_le_latticePointCount_of_two_pairs P
        (P.mem_carrier_of_mem_generators (by simp [P, LatticePolygon.ofAntipodalPairs]))
        (P.mem_carrier_of_mem_generators (by simp [P, LatticePolygon.ofAntipodalPairs]))
        hu0 hv0 hDist.1 hDist.2
      have hPerim : P.halfPerimeter = ENNReal.ofReal (shearDiagonalSum A x) := by
        rw [LatticePolygon.halfPerimeter_ofAntipodalPairs, ← Submodule.coe_add, ← Submodule.coe_sub,
          norm_eq_reducedLatticeVectorLength hu hv, norm_eq_reducedLatticeVectorLength hu hv]
        simp only [map_add, map_sub, Finsupp.add_apply, Finsupp.sub_apply, u, v, hCoordinate]
        norm_num [reducedLatticeVectorLength, shearDiagonalSum, shearLength]
        ring_nf
      rw [← hPerim]
      exact iInf_le (fun Q : {Q : LatticePolygon basis // 5 ≤ Q.latticePointCount} => Q.val.halfPerimeter)
        ⟨P, hCount⟩
  · apply le_iInf
    intro P
    obtain ⟨a, ha, b, hb, ha0, hb0, hba, hba'⟩ :=
      P.val.exists_distinct_antipodalPairs (by have := P.property; omega)
    by_cases hDet : latticeFrequency basis a b = 0
    · have hNorm := two_le_max_norm_of_collinear (one_le_norm_of_reduced_basis hA hx hShortest hu hv)
        ha0 hb0 hba hba' hDet
      rw [le_max_iff] at hNorm
      refine (min_le_left _ _).trans ?_
      rcases hNorm with h | h
      · exact (show (4 : ℝ≥0∞) ≤ ENNReal.ofReal (2 * ‖(a : Plane)‖) by
          simpa using ENNReal.ofReal_le_ofReal (show (4 : ℝ) ≤ 2 * ‖(a : Plane)‖ by linarith)).trans
          (P.val.ofReal_two_mul_norm_le_halfPerimeter ha)
      · exact (show (4 : ℝ≥0∞) ≤ ENNReal.ofReal (2 * ‖(b : Plane)‖) by
          simpa using ENNReal.ofReal_le_ofReal (show (4 : ℝ) ≤ 2 * ‖(b : Plane)‖ by linarith)).trans
          (P.val.ofReal_two_mul_norm_le_halfPerimeter hb)
    · refine (min_le_right _ _).trans ?_
      have hPerim := LatticePolygon.halfPerimeter_ofAntipodalPairs_le ha hb
      rw [LatticePolygon.halfPerimeter_ofAntipodalPairs] at hPerim
      exact (ENNReal.ofReal_le_ofReal (diagonal_le_sum_norm_add_sub hA hx hShortest hu hv hDet)).trans hPerim

/-- The same formula holds at the paired index three. -/
theorem polygonWidth_three_eq_min_diagonal {basis : LatticeBasis} {A x : ℝ} (hA : 0 < A)
    (hx : x ∈ Icc 0 (1 / 2)) (hShortest : 1 ≤ x ^ 2 + A ^ 2)
    (hu : basis 0 = WithLp.toLp 2 ![1, 0]) (hv : basis 1 = WithLp.toLp 2 ![x, A]) :
    polygonWidth basis 3 = min 4 (ENNReal.ofReal (shearDiagonalSum A x)) := by
  rw [show polygonWidth basis 3 = polygonWidth basis 4 from polygonWidth_pairs basis 1]
  exact polygonWidth_four_eq_min_diagonal hA hx hShortest hu hv

/-- The square lattice and the rectangular lattice of height two lie on
opposite sides of the third-width threshold. -/
theorem shearDiagonalSum_square_and_height_two :
    shearDiagonalSum 1 0 = 2 * Real.sqrt 2 ∧ shearDiagonalSum 1 0 < 4 ∧
      shearDiagonalSum 2 0 = 2 * Real.sqrt 5 ∧ 4 < shearDiagonalSum 2 0 := by
  have hSquare : shearDiagonalSum 1 0 = 2 * Real.sqrt 2 := by
    norm_num [shearDiagonalSum, shearLength]
    ring
  have hHeightTwo : shearDiagonalSum 2 0 = 2 * Real.sqrt 5 := by
    norm_num [shearDiagonalSum, shearLength]
    ring
  have hSquareBound : Real.sqrt 2 < Real.sqrt 4 := Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hHeightTwoBound : Real.sqrt 4 < Real.sqrt 5 := Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hRoot : Real.sqrt 4 = 2 := by
    convert Real.sqrt_sq (show 0 ≤ (2 : ℝ) by norm_num) using 1
    norm_num
  rw [hRoot] at hSquareBound hHeightTwoBound
  exact ⟨hSquare, by linarith, hHeightTwo, by linarith⟩

/-- Below the horizontal segment value, the third polygon width determines the shear
at fixed normalized height. -/
theorem eq_shear_of_polygonWidth_three_eq_of_lt_four {basis₁ basis₂ : LatticeBasis} {A x y : ℝ}
    (hA : 0 < A) (hx : x ∈ Icc 0 (1 / 2)) (hy : y ∈ Icc 0 (1 / 2))
    (hxShortest : 1 ≤ x ^ 2 + A ^ 2) (hyShortest : 1 ≤ y ^ 2 + A ^ 2)
    (hu₁ : basis₁ 0 = WithLp.toLp 2 ![1, 0]) (hv₁ : basis₁ 1 = WithLp.toLp 2 ![x, A])
    (hu₂ : basis₂ 0 = WithLp.toLp 2 ![1, 0]) (hv₂ : basis₂ 1 = WithLp.toLp 2 ![y, A])
    (he : polygonWidth basis₁ 3 = polygonWidth basis₂ 3) (hlt : polygonWidth basis₁ 3 < 4) : x = y := by
  have h₁ := polygonWidth_three_eq_min_diagonal hA hx hxShortest hu₁ hv₁
  have h₂ := polygonWidth_three_eq_min_diagonal hA hy hyShortest hu₂ hv₂
  have min_right {w d : ℝ≥0∞} (e : w = min 4 d) (lt_four : w < 4) : w = d := by
    by_cases h : d ≤ 4
    · simpa only [min_eq_right h] using e
    · rw [e, min_eq_left (le_of_lt (lt_of_not_ge h))] at lt_four
      exact (lt_irrefl _ lt_four).elim
  have hd : ENNReal.ofReal (shearDiagonalSum A x) = ENNReal.ofReal (shearDiagonalSum A y) :=
    (min_right h₁ hlt).symm.trans (he.trans (min_right h₂ (he ▸ hlt)))
  have hNonneg (t : ℝ) : 0 ≤ shearDiagonalSum A t :=
    add_nonneg (shearLength_nonneg _ _) (shearLength_nonneg _ _)
  exact (strictMonoOn_shearDiagonalSum hA).injOn hx hy (by
    simpa only [ENNReal.toReal_ofReal (hNonneg _)] using congrArg ENNReal.toReal hd)

end MinMax.FlatTorus
