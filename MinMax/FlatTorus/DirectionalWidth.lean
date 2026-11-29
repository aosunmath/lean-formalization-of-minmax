import MinMax.FlatTorus.Fourier
import MinMax.FlatTorus.Perimeter
import Mathlib.Topology.DenseEmbedding

/-!
# Sharp frequency bounds along lattice lines

The determinant frequencies in the torus upper bound are projections in a
perpendicular direction divided by the oriented determinant of the lattice
basis. Central symmetry identifies their full range with the directional width
divided by the absolute basis determinant.
-/

namespace MinMax.FlatTorus

open scoped InnerProductSpace

/-- The oriented Euclidean determinant of the two lattice basis vectors. -/
noncomputable def signedLatticeArea (basis : LatticeBasis) : ℝ :=
  (basis 0) 0 * (basis 1) 1 - (basis 0) 1 * (basis 1) 0

theorem signedLatticeArea_ne_zero (basis : LatticeBasis) : signedLatticeArea basis ≠ 0 := by
  let e₀ : Plane := WithLp.toLp 2 ![1, 0]
  let e₁ : Plane := WithLp.toLp 2 ![0, 1]
  have h := euclideanDet_eq_basisDet_mul basis e₀ e₁
  change (1 : ℝ) * 1 - 0 * 0 =
    signedLatticeArea basis * detInBasis basis e₀ e₁ at h
  intro hzero
  rw [hzero] at h
  norm_num at h

/-- The lattice vector represented by a basis vector. -/
noncomputable def latticeBasisVector (basis : LatticeBasis) (i : Fin 2) : lattice basis :=
  ⟨basis i, Submodule.subset_span (Set.mem_range_self i)⟩

/-- Clockwise rotation by a right angle. -/
def clockwiseQuarterTurn (w : Plane) : Plane :=
  WithLp.toLp 2 ![w 1, -w 0]

theorem clockwiseQuarterTurn_smul (r : ℝ) (w : Plane) :
    clockwiseQuarterTurn (r • w) = r • clockwiseQuarterTurn w := by
  ext i
  fin_cases i <;> simp [clockwiseQuarterTurn, PiLp.smul_apply]

theorem continuous_clockwiseQuarterTurn : Continuous clockwiseQuarterTurn := by
  apply (PiLp.continuous_toLp 2 _).comp
  apply continuous_pi
  intro i
  fin_cases i
  · exact PiLp.continuous_apply 2 _ 1
  · exact (PiLp.continuous_apply 2 _ 0).neg

theorem inner_clockwiseQuarterTurn (w z : Plane) :
    ⟪clockwiseQuarterTurn w, z⟫_ℝ = z 0 * w 1 - z 1 * w 0 := by
  rw [PiLp.inner_apply, Fin.sum_univ_two, Real.inner_apply, Real.inner_apply]
  change w 1 * z 0 + (-w 0) * z 1 = _
  ring

namespace LatticePolygon

theorem norm_clockwiseQuarterTurn (v : Plane) :
    ‖clockwiseQuarterTurn v‖ = ‖v‖ := by
  rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq, Fin.sum_univ_two, Fin.sum_univ_two]
  change √(‖v 1‖ ^ 2 + ‖-v 0‖ ^ 2) = √(‖v 0‖ ^ 2 + ‖v 1‖ ^ 2)
  rw [norm_neg, add_comm]

end LatticePolygon

/-- The linear projection giving determinant frequencies in lattice coordinates. -/
noncomputable def frequencyDirection (basis : LatticeBasis) (w : Plane) : Plane :=
  (signedLatticeArea basis)⁻¹ • clockwiseQuarterTurn w

theorem inner_frequencyDirection (basis : LatticeBasis) (w z : Plane) :
    ⟪frequencyDirection basis w, z⟫_ℝ = detInBasis basis z w := by
  rw [frequencyDirection, real_inner_smul_left, inner_clockwiseQuarterTurn,
    euclideanDet_eq_basisDet_mul basis z w]
  change (signedLatticeArea basis)⁻¹ * (signedLatticeArea basis * detInBasis basis z w) = _
  rw [← mul_assoc, inv_mul_cancel₀ (signedLatticeArea_ne_zero basis), one_mul]

namespace LatticePolygon

variable {basis : LatticeBasis} (P : LatticePolygon basis)

/-- The largest integer frequency of the polygon along the lattice direction `w`. -/
noncomputable def maxFrequency (w : lattice basis) : ℤ :=
  P.generators.sup' P.nonempty_generators fun z => latticeFrequency basis z w

theorem support_frequencyDirection (w : lattice basis) :
    P.support (frequencyDirection basis w) = (P.maxFrequency w : ℝ) := by
  have hproj (z : lattice basis) :
      ⟪frequencyDirection basis w, (z : Plane)⟫_ℝ = (latticeFrequency basis z w : ℝ) :=
    (inner_frequencyDirection basis w z).trans (latticeFrequency_cast basis z w).symm
  apply le_antisymm
  · unfold support
    apply Finset.sup'_le
    intro z hz
    rw [hproj]
    exact_mod_cast Finset.le_sup' (fun y => latticeFrequency basis y w) hz
  · obtain ⟨z, hz, hmax⟩ := Finset.exists_mem_eq_sup'
      P.nonempty_generators (fun y => latticeFrequency basis y w)
    change P.maxFrequency w = latticeFrequency basis z w at hmax
    rw [hmax, ← hproj]
    exact P.inner_le_support (P.mem_carrier_of_mem_generators hz) _

theorem abs_latticeFrequency_le (w : lattice basis) {z : lattice basis}
    (hz : z ∈ P.latticePoints) : |latticeFrequency basis z w| ≤ P.maxFrequency w := by
  have h := P.abs_inner_le_support hz (frequencyDirection basis w)
  rw [inner_frequencyDirection, ← latticeFrequency_cast, P.support_frequencyDirection] at h
  exact_mod_cast h

/-- Both endpoints of the symmetric frequency range occur among the polygon generators. -/
theorem exists_latticeFrequency_extrema (w : lattice basis) :
    ∃ z ∈ P.generators, latticeFrequency basis z w = P.maxFrequency w ∧
      -z ∈ P.generators ∧ latticeFrequency basis (-z) w = -P.maxFrequency w := by
  obtain ⟨z, hz, hmax⟩ := Finset.exists_mem_eq_sup'
    P.nonempty_generators (fun y => latticeFrequency basis y w)
  change P.maxFrequency w = latticeFrequency basis z w at hmax
  refine ⟨z, hz, hmax.symm, P.neg_mem_generators hz, ?_⟩
  have hneg : (latticeFrequency basis (-z) w : ℝ) = -(P.maxFrequency w : ℝ) := by
    rw [hmax, latticeFrequency_cast, latticeFrequency_cast, ← inner_frequencyDirection,
      ← inner_frequencyDirection, Submodule.coe_neg, inner_neg_right]
  exact_mod_cast hneg

theorem maxFrequency_nonneg (w : lattice basis) : 0 ≤ P.maxFrequency w := by
  have h := P.support_nonneg (frequencyDirection basis w)
  rw [P.support_frequencyDirection] at h
  exact_mod_cast h

/-- The difference between the maximum and minimum integer frequencies is
the perpendicular directional width divided by the absolute basis determinant. -/
theorem frequencyRange_eq_directionalWidth (w : lattice basis) :
    2 * (P.maxFrequency w : ℝ) =
      P.directionalWidth (clockwiseQuarterTurn w) / |signedLatticeArea basis| := by
  rw [← P.support_frequencyDirection, frequencyDirection, P.support_smul, abs_inv,
    directionalWidth, div_eq_mul_inv]
  ring

/-- A nonzero restriction has at most the full directional frequency range
many distinct zeros on the closed line. -/
theorem latticeLine_zero_bound_directionalWidth {f : Torus basis → ℂ}
    (hf : f ∈ P.fourierSpace) (w : lattice basis) (x : Torus basis)
    (hnonzero : ∃ t, f (x + latticeLine basis w t) ≠ 0) :
    {t | f (x + latticeLine basis w t) = 0}.Finite ∧
      ({t | f (x + latticeLine basis w t) = 0}.ncard : ℝ) ≤
        P.directionalWidth (clockwiseQuarterTurn w) / |signedLatticeArea basis| := by
  have hbounds (z : P.latticePoints) :
      -P.maxFrequency w ≤ latticeFrequency basis z.val w ∧
        latticeFrequency basis z.val w ≤ P.maxFrequency w :=
    abs_le.mp (P.abs_latticeFrequency_le w z.property)
  obtain ⟨hfinite, hbound⟩ := P.latticeLine_zero_bound hf w x hbounds hnonzero
  refine ⟨hfinite, ?_⟩
  rw [← P.frequencyRange_eq_directionalWidth]
  have hnonneg : 0 ≤ P.maxFrequency w - -P.maxFrequency w := by
    have := P.maxFrequency_nonneg w
    omega
  calc
    ({t | f (x + latticeLine basis w t) = 0}.ncard : ℝ) ≤
        ((P.maxFrequency w - -P.maxFrequency w).toNat : ℝ) := by exact_mod_cast hbound
    _ = 2 * (P.maxFrequency w : ℝ) := by
      rw [← Int.cast_natCast, Int.toNat_of_nonneg hnonneg, Int.cast_sub, Int.cast_neg]
      ring

/-- On a primitive closed lattice line, the directional bound counts distinct
points in the torus where the Fourier polynomial is zero. -/
theorem primitiveLatticeLine_zero_bound {f : Torus basis → ℂ}
    (hf : f ∈ P.fourierSpace) (w : lattice basis) (x : Torus basis)
    (hprimitive : IsCoprime ((basis.restrictScalars ℤ).repr w 0)
      ((basis.restrictScalars ℤ).repr w 1))
    (hnonzero : ∃ t, f (x + latticeLine basis w t) ≠ 0) :
    let zeros := {y ∈ Set.range (fun t => x + latticeLine basis w t) | f y = 0}
    zeros.Finite ∧ (zeros.ncard : ℝ) ≤
      P.directionalWidth (clockwiseQuarterTurn w) / |signedLatticeArea basis| := by
  let line : AddCircle (1 : ℝ) → Torus basis := fun t => x + latticeLine basis w t
  have hline : Function.Injective line :=
    (add_right_injective x).comp (latticeLine_injective_of_isCoprime basis w hprimitive)
  have hzeros : {y ∈ Set.range line | f y = 0} = line '' {t | f (line t) = 0} := by
    ext y
    constructor
    · rintro ⟨⟨t, rfl⟩, ht⟩
      exact ⟨t, ht, rfl⟩
    · rintro ⟨t, ht, rfl⟩
      exact ⟨⟨t, rfl⟩, ht⟩
  obtain ⟨hfinite, hbound⟩ := P.latticeLine_zero_bound_directionalWidth hf w x hnonzero
  change {y ∈ Set.range line | f y = 0}.Finite ∧
    ({y ∈ Set.range line | f y = 0}.ncard : ℝ) ≤ _
  rw [hzeros, Set.ncard_image_of_injective _ hline]
  exact ⟨hfinite.image line, hbound⟩

/-- A homogeneous bound on lattice vectors determines the same bound in every
direction, since vectors with rational lattice coordinates are dense. -/
theorem abs_linear_le_directionalWidth_of_lattice (D : Plane →L[ℝ] ℝ) {K : ℝ}
    (hD : ∀ w : lattice basis, |D w| ≤ P.directionalWidth (clockwiseQuarterTurn w) * K)
    (v : Plane) : |D v| ≤ P.directionalWidth (clockwiseQuarterTurn v) * K := by
  let point : ℝ × ℝ → Plane := fun p => p.1 • basis 0 + p.2 • basis 1
  have hpoint : Continuous point :=
    (continuous_fst.smul continuous_const).add (continuous_snd.smul continuous_const)
  have hwidth : Continuous (fun u => P.directionalWidth (clockwiseQuarterTurn u)) :=
    (P.continuous_support.comp continuous_clockwiseQuarterTurn).const_mul 2
  have hclosed : IsClosed {p | |D (point p)| ≤ P.directionalWidth (clockwiseQuarterTurn
      (point p)) * K} :=
    isClosed_le (D.continuous.comp hpoint).abs ((hwidth.comp hpoint).mul continuous_const)
  have hrat (q r : ℚ) :
      |D (point (q, r))| ≤ P.directionalWidth (clockwiseQuarterTurn (point (q, r))) * K := by
    let w : lattice basis :=
      ((r.den : ℤ) * q.num) • latticeBasisVector basis 0 +
        ((q.den : ℤ) * r.num) • latticeBasisVector basis 1
    let c : ℝ := ((q.den : ℝ) * r.den)⁻¹
    have hq : (q.den : ℝ) ≠ 0 := by exact_mod_cast q.den_nz
    have hr : (r.den : ℝ) ≠ 0 := by exact_mod_cast r.den_nz
    have hqscale : c * (↑r.den * ↑q.num) = (q : ℝ) := by
      dsimp [c]
      rw [Rat.cast_def]
      field_simp
    have hrscale : c * (↑q.den * ↑r.num) = (r : ℝ) := by
      dsimp [c]
      rw [Rat.cast_def]
      field_simp
    have heq : point (q, r) = c • (w : Plane) := by
      simp only [point, w, Submodule.coe_add, Submodule.coe_smul, latticeBasisVector,
        ← Int.cast_smul_eq_zsmul ℝ, Int.cast_mul, Int.cast_natCast, smul_add, smul_smul,
        hqscale, hrscale]
    rw [heq, map_smul, smul_eq_mul, abs_mul, clockwiseQuarterTurn_smul, directionalWidth,
      P.support_smul]
    rw [show 2 * (|c| * P.support (clockwiseQuarterTurn (w : Plane))) * K =
        |c| * (P.directionalWidth (clockwiseQuarterTurn (w : Plane)) * K) by
          unfold directionalWidth
          ring]
    exact mul_le_mul_of_nonneg_left (hD w) (abs_nonneg _)
  have hall := isClosed_property2 (Rat.denseRange_cast (𝕜 := ℝ))
    (p := fun a b => |D (point (a, b))| ≤ P.directionalWidth (clockwiseQuarterTurn (point (a, b))) * K)
    hclosed hrat
  have hv : point (basis.repr v 0, basis.repr v 1) = v := by
    simpa only [point, Fin.sum_univ_two, Module.Basis.equivFun_apply] using basis.sum_equivFun v
  simpa only [hv] using hall (basis.repr v 0) (basis.repr v 1)

end LatticePolygon
end MinMax.FlatTorus
